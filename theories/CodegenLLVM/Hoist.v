(** * CodegenLLVM.Hoist — the [alloca]s of a function's entry block first.

    The emitter allocates a shadow-stack frame (a root array and a frame
    struct) at each safepoint, in the block of the safepoint
    ([LambdaANF_to_LLVM.translate_cfg], cases [Econstr] and [Eletapp]).  When
    the entry block of a function holds a call before a later safepoint (an
    [Eletapp] with no live variable, then one with live variables), the
    allocas of the later safepoint follow that call.  If LLVM inlines the
    call and the inlined body branches, the entry block is split at the call
    and the allocas land in a later block: they become dynamic allocas, which
    SROA does not promote and which keep LLVM from eliminating the function's
    tail calls.  LLVM front ends put allocas at the top of the entry block,
    where they are static.

    [hoist_prog] moves every [alloca] of each function's entry block without
    an operand (a constant-size [INSTR_Alloca t []], the only form the
    emitter produces) in front of the other instructions of that block,
    keeping the order of the allocas and the order of the other
    instructions.  The other blocks are unchanged.  An [alloca] without
    operand reads no value and the emitter names each one freshly, so the
    moved code is well formed SSA; the allocas run once per activation
    either way, before the instructions that use them.

    The pipeline ([toplevel.LambdaANF_to_LLVM_Wrapper]) applies the pass to
    every program, and the correctness theorem
    ([LLVM_sim_exp.LambdaANF_to_LLVM_correct]) is stated for the hoisted
    module ([LambdaANF_to_LLVM_statement.emitted]).  This file proves the
    syntactic facts of the pass. *)

From Vellvm Require Import Syntax.LLVMAst.
From Stdlib Require Import List Bool Permutation.
Import ListNotations.

Section Hoist.
  Context {T : Set}.

  (** A constant-size [alloca] (no annotation, hence no element count). *)
  Definition is_static_alloca (i : instr_id * instr T * list (metadata T)) : bool :=
    match i with
    | (_, INSTR_Alloca _ [], _) => true
    | _ => false
    end.

  Definition hoist_code (c : code T) : code T :=
    (filter is_static_alloca c ++ filter (fun i => negb (is_static_alloca i)) c)%list.

  Definition hoist_block (b : block T) : block T :=
    mk_block (blk_id b) (blk_phis b) (hoist_code (blk_code b)) (blk_term b) (blk_comments b).

  (** The property the pass establishes: no static alloca after a
      non-alloca instruction. *)
  Fixpoint allocas_first (c : code T) : bool :=
    match c with
    | [] => true
    | i :: r => if is_static_alloca i then allocas_first r
                else forallb (fun j => negb (is_static_alloca j)) r
    end.

  Lemma hoist_code_perm c : Permutation (hoist_code c) c.
  Proof.
    unfold hoist_code. induction c as [|i c IH]; [reflexivity|].
    cbn [filter]. destruct (is_static_alloca i); cbn [negb].
    - cbn [app]. apply perm_skip, IH.
    - symmetry. apply Permutation_cons_app. symmetry. exact IH.
  Qed.

  Lemma forallb_filter_negb (c : code T) :
    forallb (fun j => negb (is_static_alloca j)) (filter (fun i => negb (is_static_alloca i)) c) = true.
  Proof.
    induction c as [|i c IH]; [reflexivity|]. cbn [filter].
    destruct (is_static_alloca i) eqn:E; cbn; [exact IH|rewrite E; exact IH].
  Qed.

  Lemma allocas_first_app_allocas (a r : code T) :
    forallb is_static_alloca a = true ->
    forallb (fun j => negb (is_static_alloca j)) r = true ->
    allocas_first (a ++ r) = true.
  Proof.
    intros Ha Hr. induction a as [|i a IH].
    - destruct r as [|j r]; [reflexivity|]. cbn in *. apply andb_prop in Hr as [Hj Hr].
      apply negb_true_iff in Hj. rewrite Hj. exact Hr.
    - cbn in Ha |- *. apply andb_prop in Ha as [Hi Ha]. rewrite Hi. apply IH, Ha.
  Qed.

  Lemma forallb_filter_id (c : code T) : forallb is_static_alloca (filter is_static_alloca c) = true.
  Proof.
    induction c as [|i c IH]; [reflexivity|]. cbn [filter].
    destruct (is_static_alloca i) eqn:E; cbn; [rewrite E; exact IH|exact IH].
  Qed.

  Lemma hoist_code_allocas_first c : allocas_first (hoist_code c) = true.
  Proof. apply allocas_first_app_allocas; [apply forallb_filter_id|apply forallb_filter_negb]. Qed.

  (** Code that already has its allocas first is left unchanged. *)
  Lemma hoist_code_id c : allocas_first c = true -> hoist_code c = c.
  Proof.
    unfold hoist_code. induction c as [|i c IH]; intros H; [reflexivity|].
    cbn [allocas_first] in H. cbn [filter]. destruct (is_static_alloca i) eqn:E; cbn [negb].
    - cbn [app]. f_equal. apply IH, H.
    - assert (F : filter is_static_alloca c = []).
      { clear IH. induction c as [|j c IHc]; [reflexivity|].
        cbn in H. apply andb_prop in H as [Hj H]. apply negb_true_iff in Hj.
        cbn. rewrite Hj. apply IHc, H. }
      assert (G : filter (fun i0 => negb (is_static_alloca i0)) c = c).
      { clear IH F. induction c as [|j c IHc]; [reflexivity|].
        cbn in H. apply andb_prop in H as [Hj H]. cbn. rewrite Hj. f_equal. apply IHc, H. }
      rewrite F, G. reflexivity.
  Qed.

  Definition hoist_def (d : definition T (block T * list (block T)))
    : definition T (block T * list (block T)) :=
    let '(entry, rest) := df_instrs d in
    @mk_definition T (block T * list (block T)) (df_prototype d) (df_args d) (hoist_block entry, rest).

  Definition hoist_tle (t : toplevel_entity T (block T * list (block T)))
    : toplevel_entity T (block T * list (block T)) :=
    match t with
    | TLE_Definition d => TLE_Definition (hoist_def d)
    | _ => t
    end.

  Definition hoist_prog (ts : list (toplevel_entity T (block T * list (block T))))
    : list (toplevel_entity T (block T * list (block T))) :=
    map hoist_tle ts.

  (** The check on a whole module: in every function, the entry block has its
      static allocas first. *)
  Definition entry_allocas_first_tle (t : toplevel_entity T (block T * list (block T))) : bool :=
    match t with
    | TLE_Definition d => allocas_first (blk_code (fst (df_instrs d)))
    | _ => true
    end.

  Definition entry_allocas_first (ts : list (toplevel_entity T (block T * list (block T)))) : bool :=
    forallb entry_allocas_first_tle ts.

  Lemma hoist_prog_entry_allocas_first ts : entry_allocas_first (hoist_prog ts) = true.
  Proof.
    unfold entry_allocas_first, hoist_prog.
    induction ts as [|t ts IH]; [reflexivity|]. cbn [map forallb]. rewrite IH, andb_true_r.
    destruct t; try reflexivity. cbn [hoist_tle entry_allocas_first_tle]. unfold hoist_def.
    destruct (df_instrs defn) as [e r]. cbn. apply hoist_code_allocas_first.
  Qed.

  (** Only entry blocks change, and only by a permutation of their code. *)
  Lemma hoist_def_shape d :
    df_prototype (hoist_def d) = df_prototype d /\ df_args (hoist_def d) = df_args d /\
    snd (df_instrs (hoist_def d)) = snd (df_instrs d) /\
    let e := fst (df_instrs d) in let e' := fst (df_instrs (hoist_def d)) in
    blk_id e' = blk_id e /\ blk_phis e' = blk_phis e /\ blk_term e' = blk_term e /\
    Permutation (blk_code e') (blk_code e).
  Proof.
    destruct d as [p a [e r]]. cbn.
    repeat split; try reflexivity. apply hoist_code_perm.
  Qed.

End Hoist.
