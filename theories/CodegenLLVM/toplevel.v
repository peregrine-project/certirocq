(** * CodegenLLVM.toplevel — pipeline registration for the LambdaANF -> LLVM backend.
    The LLVM analogue of [CodegenWasm/toplevel.v] and [Codegen/toplevel.v]: unpack
    the [LambdaANF_FullTerm], reject the programs [buildable] excludes, run the
    emitter [compile_prog], flatten it ([flatten_prog]), move the allocas of each
    function's entry block first ([hoist_prog]), and lift the result into a
    [CertiRocqTrans].  The emitted module is the program of the correctness
    theorem ([LambdaANF_to_LLVM_Wrapper_emitted]). *)

From Vellvm Require Import Syntax.LLVMAst.

From Stdlib Require Import ZArith List.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import LambdaANF.cps_show LambdaANF.toplevel.
Require Import LambdaANF.term.
Require Import CodegenLLVM.LambdaANF_to_LLVM.   (* compile_prog *)
Require Import CodegenLLVM.Flatten.              (* flatten_prog *)
Require Import CodegenLLVM.Hoist.                (* hoist_prog *)
Require Import CodegenLLVM.LLVM_fragment.        (* the checks on the program *)
Require Export CodegenLLVM.Serialize.            (* serialize_program *)

From MetaRocq.Utils Require Import bytestring.  (* String.to_string for prim names *)
Require Import ExtLib.Structures.Monad.
Import MonadNotation.

Notation LLVMmodule := (list (toplevel_entity typ (block typ * list (block typ)))) (only parsing).

(** Resolve a primitive id to its runtime target name (as a Coq string, for
    Vellvm's [Name]) and whether it allocates.  The [prims] table maps each
    [primitive] record to its [positive] id; [prim_target] is a bytestring
    converted with [String.to_string]. *)
Definition prim_of (prims : list (primitive * positive)) (p : positive) :=
  match List.find (fun pr => Pos.eqb (snd pr) p) prims with
  | Some (pr, _) => Some (bytestring.String.to_string pr.(prim_target), pr.(prim_alloc))
  | None => None
  end.

Definition LambdaANF_to_LLVM_Wrapper
    (prims : list (primitive * positive)) (args : nat)
    (t : toplevel.LambdaANF_FullTerm) : error LLVMmodule * string :=
  let '(_, _, cenv, _, _, _, _, _, prog) := t in
  let allocating p := match prim_of prims p with Some (_, true) => true | _ => false end in
  if llvm_buildable cenv allocating prog then
    let m := hoist_prog (flatten_prog (compile_prog (ord_of cenv) (arity_of cenv) (prim_of prims) prog)) in
    (Ret m, if llvm_fragmentb cenv prog then ""
            else "The program is outside the fragment of the LLVM correctness theorem")
  else
    (Err "The LLVM backend does not support this program: it has a boxed constructor with an ordinal of 251 or more, an allocation chunk larger than the nursery, or an allocating primitive", "").

(** For a buildable program, the emitted module is
    [hoist_prog (flatten_prog (compile_prog ...))], the program of the
    correctness theorem ([LambdaANF_to_LLVM_statement.emitted]); for a program
    in the checked fragment, [llvm_fragmentb_sound] and [llvm_fragment_buildable]
    (in [LLVM_restricted_check.v]) give [llvm_restricted] and the
    [llvm_buildable] premise. *)
Lemma LambdaANF_to_LLVM_Wrapper_emitted prims args t :
  let '(_, _, cenv, _, _, _, _, _, prog) := t in
  let allocating p := match prim_of prims p with Some (_, true) => true | _ => false end in
  llvm_buildable cenv allocating prog = true ->
  fst (LambdaANF_to_LLVM_Wrapper prims args t) =
    Ret (hoist_prog (flatten_prog (compile_prog (ord_of cenv) (arity_of cenv) (prim_of prims) prog))).
Proof.
  destruct t as [[[[[[[[? ?] cenv] ?] ?] ?] ?] ?] prog]. cbv zeta. intros Hb.
  unfold LambdaANF_to_LLVM_Wrapper. rewrite Hb. reflexivity.
Qed.

Definition compile_LambdaANF_to_LLVM (prims : list (primitive * positive))
  : CertiRocqTrans toplevel.LambdaANF_FullTerm LLVMmodule :=
  fun s =>
    debug_msg "Translating from LambdaANF to LLVM" ;;
    opts <- get_options ;;
    let args := c_args opts in
    LiftErrorLogCertiRocqTrans "CodegenLLVM" (LambdaANF_to_LLVM_Wrapper prims args) s.

Import ListNotations.

(** A function whose entry block calls [g] (no live variable: no shadow-stack
    frame) and then calls [g] again with [a] live (a frame: two allocas, after
    the first call).  The emitted entry block has its allocas after a call;
    after [hoist_prog] they come first. *)
Definition hoist_example : LambdaANF.term.exp :=
  Efun (Fcons 10%positive 1%positive [1%positive] (Ehalt 1%positive) Fnil)
    (Econstr 1%positive 1%positive []
       (Eletapp 2%positive 10%positive 1%positive [1%positive]
          (Eletapp 3%positive 10%positive 1%positive [2%positive]
             (Eapp 10%positive 1%positive [2%positive; 3%positive])))).

Definition hoist_example_module :=
  flatten_prog (compile_prog demo_ord demo_arity (fun _ => None) hoist_example).

Example hoist_example_before : entry_allocas_first hoist_example_module = false.
Proof. vm_compute. reflexivity. Qed.

Example hoist_example_after : entry_allocas_first (hoist_prog hoist_example_module) = true.
Proof. vm_compute. reflexivity. Qed.
