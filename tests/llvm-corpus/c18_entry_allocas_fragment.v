(* Allocas of an entry block after a call, in the fragment of the
   correctness theorem: the body of [loop] makes two non-tail calls of
   [dbl], each a safepoint with [k] and [n] live; the emitter places the
   allocas of the second safepoint after the first call.  Each iteration
   allocates 6000 cells, so the program collects.  The pipeline moves the
   allocas of each entry block to its top (CodegenLLVM/Hoist.v; the
   correctness theorem is stated for the hoisted module), and
   check_entry_allocas.py checks the emitted module.
   Targets: entry-block alloca placement in the fragment; Eletapp
   safepoints after a non-tail call.
   Expected (Rocq): true
   EXPECTED: 1 *)

Fixpoint dbl (n : nat) : nat := match n with 0 => 0 | S m => S (S (dbl m)) end.

Fixpoint loop (k n : nat) : nat :=
  let a := dbl n in let b := dbl a in
  match k with 0 => Nat.add a b | S k' => loop k' n end.

Definition prog : bool := Nat.eqb (loop 100 1000) 6000.

Example prog_expected : prog = true := ltac:(vm_compute; reflexivity).
