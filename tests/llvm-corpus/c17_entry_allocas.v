(* Allocas of an entry block after a call: the body of [loop] starts with a
   PrimInt63 addition, a call of the C runtime ([Eprim], which is how
   remapped constants are compiled), then a non-tail call of [step] with [k]
   and [c] live: a shadow-stack frame whose two allocas the emitter places
   after the first call.  The pipeline moves the allocas of each entry
   block to its top (CodegenLLVM/Hoist.v), and check_entry_allocas.py
   checks the emitted module.  The program is outside the fragment of the
   correctness theorem (it has a primitive); c18 is the same situation in
   the fragment.  [step] allocates a
   list of [k mod 64] cells, so the program collects.
   Targets: entry-block alloca placement; Eletapp safepoints after a
   primitive call.
   Expected (Rocq): true
   EXPECTED: 1 *)
From Stdlib Require Import PrimInt63 Uint63 List.
Import ListNotations.

Fixpoint mk (k : nat) (x : int) (acc : list int) : list int :=
  match k with 0 => acc | S k' => mk k' x (x :: acc) end.

Definition step (k : nat) (c : int) : int :=
  List.fold_left PrimInt63.add (mk (Nat.modulo k 64) c []) 0%uint63.

Fixpoint loop (k : nat) (n : int) : int :=
  let c := PrimInt63.add n 1%uint63 in
  let r := step k c in
  match k with 0 => PrimInt63.add r c | S k' => loop k' (PrimInt63.add r c) end.

Definition prog : bool := PrimInt63.eqb (loop (Nat.mul 200 100) 0) 1005876315485501977%uint63.

Example prog_expected : prog = true := ltac:(vm_compute; reflexivity).
