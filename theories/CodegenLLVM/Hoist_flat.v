(** * CodegenLLVM.Hoist_flat — hoisting the entry-block allocas commutes with flattening.

    [Flatten.flatten_prog] leaves an [alloca] without operand as it is and
    gives it no fresh name, and the instructions it introduces are
    [INSTR_Op]s.  Moving the static allocas of an entry block to its front
    before or after flattening therefore gives the same program:
    [flatten_prog (hoist_prog p) = hoist_prog (flatten_prog p)].  The
    pipeline hoists the flattened program; the semantic argument may work on
    the hoisted program before flattening. *)

From Stdlib Require Import List Bool BinPos.
From Vellvm Require Import Syntax.LLVMAst Syntax.
From CertiRocq.CodegenLLVM Require Import Flatten Hoist LLVM_convert.
From CertiRocq.CodegenLLVM Require Flatten_sem.
Import ListNotations.

Section HoistFlat.
  Context {T : Set}.

  Definition no_alloca (l : code T) : Prop := Forall (fun i => is_static_alloca i = false) l.

  Lemma no_alloca_app (l1 l2 : code T) : no_alloca l1 -> no_alloca l2 -> no_alloca (l1 ++ l2).
  Proof. intros H1 H2. apply Forall_app. split; assumption. Qed.

  Lemma no_alloca_op id (e : exp T) md : no_alloca [(id, INSTR_Op e, md)].
  Proof. repeat constructor. Qed.

  Lemma no_alloca_filter_static (l : code T) : no_alloca l -> filter is_static_alloca l = [].
  Proof. induction 1 as [|i l Hi _ IH]; cbn; [reflexivity|]. rewrite Hi. exact IH. Qed.

  Lemma no_alloca_filter_other (l : code T) :
    no_alloca l -> filter (fun i => negb (is_static_alloca i)) l = l.
  Proof. induction 1 as [|i l Hi _ IH]; cbn; [reflexivity|]. rewrite Hi. cbn. f_equal. exact IH. Qed.

  Lemma atomizeP_no_alloca (e : exp T) : forall c, no_alloca (fst (fst (Flatten_sem.atomizeP e c))).
  Proof.
    induction e using Flatten_sem.exp_indP; intros c.
    - rewrite Flatten_sem.atomizeP_atomic by assumption. constructor.
    - cbn [Flatten_sem.atomizeP]. specialize (IHe1 c).
      destruct (Flatten_sem.atomizeP e1 c) as [[c1 a1] n1]. specialize (IHe2 n1).
      destruct (Flatten_sem.atomizeP e2 n1) as [[c2 a2] n2]. cbn in *.
      repeat apply no_alloca_app; auto using no_alloca_op.
    - cbn [Flatten_sem.atomizeP]. specialize (IHe1 c).
      destruct (Flatten_sem.atomizeP e1 c) as [[c1 a1] n1]. specialize (IHe2 n1).
      destruct (Flatten_sem.atomizeP e2 n1) as [[c2 a2] n2]. cbn in *.
      repeat apply no_alloca_app; auto using no_alloca_op.
    - cbn [Flatten_sem.atomizeP]. specialize (IHe c).
      destruct (Flatten_sem.atomizeP e c) as [[c1 a1] n1]. cbn in *.
      apply no_alloca_app; auto using no_alloca_op.
    - rewrite Flatten_sem.atomizeP_GEP. specialize (IHe c).
      destruct (Flatten_sem.atomizeP e c) as [[cp ape] np].
      assert (Hi : forall k, no_alloca (fst (fst (Flatten_sem.atomize_idxsP idxs k)))).
      { match goal with Hf : Forall _ idxs |- _ => clear -Hf; induction Hf as [|[it ie] r Hie Hr IH] end;
        intros k; cbn; [constructor|].
        specialize (Hie k). cbn [snd] in Hie. destruct (Flatten_sem.atomizeP ie k) as [[ci ai] k1].
        specialize (IH k1). destruct (Flatten_sem.atomize_idxsP r k1) as [[cr ar] k2].
        cbn [fst] in *. apply no_alloca_app; [exact Hie|exact IH]. }
      specialize (Hi np). destruct (Flatten_sem.atomize_idxsP idxs np) as [[cidx aidxs] ni].
      cbn in *. repeat apply no_alloca_app; auto using no_alloca_op.
  Qed.

  Lemma atomize_idxsP_no_alloca (l : list (T * exp T)) :
    forall k, no_alloca (fst (fst (Flatten_sem.atomize_idxsP l k))).
  Proof.
    induction l as [|[it ie] r IH]; intros k; cbn; [constructor|].
    pose proof (atomizeP_no_alloca ie k) as Hie.
    destruct (Flatten_sem.atomizeP ie k) as [[ci ai] k1].
    specialize (IH k1). destruct (Flatten_sem.atomize_idxsP r k1) as [[cr ar] k2].
    cbn in *. apply no_alloca_app; assumption.
  Qed.

  Lemma atomize_texpP_no_alloca (te : T * exp T) c :
    no_alloca (fst (fst (Flatten_sem.atomize_texpP te c))).
  Proof.
    destruct te as [t e]. cbn. pose proof (atomizeP_no_alloca e c) as H.
    destruct (Flatten_sem.atomizeP e c) as [[cc ae] n]. exact H.
  Qed.

  Lemma atomize_opP_no_alloca (e : exp T) c :
    no_alloca (fst (fst (Flatten_sem.atomize_opP e c))).
  Proof.
    destruct e; cbn; try constructor.
    - pose proof (atomizeP_no_alloca e1 c) as H1.
      destruct (Flatten_sem.atomizeP e1 c) as [[c1 a1] n1].
      pose proof (atomizeP_no_alloca e2 n1) as H2.
      destruct (Flatten_sem.atomizeP e2 n1) as [[c2 a2] n2]. cbn in *. apply no_alloca_app; assumption.
    - pose proof (atomizeP_no_alloca e1 c) as H1.
      destruct (Flatten_sem.atomizeP e1 c) as [[c1 a1] n1].
      pose proof (atomizeP_no_alloca e2 n1) as H2.
      destruct (Flatten_sem.atomizeP e2 n1) as [[c2 a2] n2]. cbn in *. apply no_alloca_app; assumption.
    - pose proof (atomizeP_no_alloca e c) as H1.
      destruct (Flatten_sem.atomizeP e c) as [[c1 a1] n1]. exact H1.
    - destruct ptrval as [pt pe].
      pose proof (atomizeP_no_alloca pe c) as H1.
      destruct (Flatten_sem.atomizeP pe c) as [[cp ape] np].
      pose proof (atomize_idxsP_no_alloca idxs np) as H2.
      destruct (Flatten_sem.atomize_idxsP idxs np) as [[cidx aidxs] ni]. cbn in *.
      apply no_alloca_app; assumption.
  Qed.

  Lemma atomize_argsP_no_alloca (l : list (texp T * list param_attr)) :
    forall k, no_alloca (fst (fst (Flatten_sem.atomize_argsP l k))).
  Proof.
    induction l as [|[te pa] r IH]; intros k; cbn; [constructor|].
    pose proof (atomize_texpP_no_alloca te k) as Ht.
    destruct (Flatten_sem.atomize_texpP te k) as [[cc te'] k1].
    specialize (IH k1). destruct (Flatten_sem.atomize_argsP r k1) as [[cr ar] k2].
    cbn in *. apply no_alloca_app; assumption.
  Qed.

  Lemma flat_termP_no_alloca (tm : terminator T) c :
    no_alloca (fst (fst (Flatten_sem.flat_termP tm c))).
  Proof.
    destruct tm; cbn; try constructor;
      match goal with |- context [Flatten_sem.atomize_texpP ?v ?c0] =>
        pose proof (atomize_texpP_no_alloca v c0) as H;
        destruct (Flatten_sem.atomize_texpP v c0) as [[cc v'] n]; exact H end.
  Qed.

  Lemma flat_instrP_alloca (x : instr_id * instr T * list (metadata T)) c :
    is_static_alloca x = true -> Flatten_sem.flat_instrP x c = ([x], c).
  Proof.
    destruct x as [[id i] md]. destruct i; cbn; try discriminate.
    destruct anns; [reflexivity|discriminate].
  Qed.

  Lemma flat_instrP_other (x : instr_id * instr T * list (metadata T)) c :
    is_static_alloca x = false -> no_alloca (fst (Flatten_sem.flat_instrP x c)).
  Proof.
    destruct x as [[id i] md]. intros Hx. destruct i; cbn;
      repeat match goal with
      | |- context [Flatten_sem.atomize_texpP ?v ?c0] =>
          let H := fresh "H" in pose proof (atomize_texpP_no_alloca v c0) as H;
          destruct (Flatten_sem.atomize_texpP v c0) as [[? ?] ?]
      | |- context [Flatten_sem.atomize_opP ?v ?c0] =>
          let H := fresh "H" in pose proof (atomize_opP_no_alloca v c0) as H;
          destruct (Flatten_sem.atomize_opP v c0) as [[? ?] ?]
      | |- context [Flatten_sem.atomize_argsP ?v ?c0] =>
          let H := fresh "H" in pose proof (atomize_argsP_no_alloca v c0) as H;
          destruct (Flatten_sem.atomize_argsP v c0) as [[? ?] ?]
      end; cbn [fst] in *;
      repeat apply no_alloca_app; try assumption; repeat constructor; exact Hx.
  Qed.

  Local Notation other := (fun i : instr_id * instr T * list (metadata T) => negb (is_static_alloca i)).

  (** Flattening keeps the static allocas, in order. *)
  Lemma flat_codeP_static (l : code T) : forall c,
    filter is_static_alloca (fst (Flatten_sem.flat_codeP l c)) = filter is_static_alloca l.
  Proof.
    induction l as [|x l IH]; intros c; [reflexivity|].
    rewrite Flatten_sem.flat_codeP_cons. cbn [fst]. rewrite filter_app, IH.
    destruct (is_static_alloca x) eqn:E.
    - rewrite flat_instrP_alloca by exact E. cbn. rewrite E. reflexivity.
    - rewrite no_alloca_filter_static by (apply flat_instrP_other, E). cbn. rewrite E. reflexivity.
  Qed.

  (** Flattening the other instructions alone gives the other instructions of
      the flattened code, with the same final counter. *)
  Lemma flat_codeP_other (l : code T) : forall c,
    Flatten_sem.flat_codeP (filter other l) c =
    (filter other (fst (Flatten_sem.flat_codeP l c)), snd (Flatten_sem.flat_codeP l c)).
  Proof.
    induction l as [|x l IH]; intros c; [reflexivity|].
    rewrite (Flatten_sem.flat_codeP_cons x l c). cbn [fst snd]. rewrite filter_app.
    destruct (is_static_alloca x) eqn:E.
    - assert (Ho : other x = false) by (cbn beta; rewrite E; reflexivity).
      cbn [filter]. rewrite Ho. rewrite flat_instrP_alloca by exact E. cbn [fst snd filter].
      rewrite Ho. cbn [app]. apply IH.
    - assert (Ho : other x = true) by (cbn beta; rewrite E; reflexivity).
      cbn [filter]. rewrite Ho. rewrite Flatten_sem.flat_codeP_cons. cbn [fst snd]. rewrite IH.
      cbn [fst snd].
      rewrite (no_alloca_filter_other _ (flat_instrP_other x c E)). reflexivity.
  Qed.

  Lemma flat_codeP_allocas (a : code T) c :
    forallb is_static_alloca a = true -> Flatten_sem.flat_codeP a c = (a, c).
  Proof.
    revert c. induction a as [|x a IH]; intros c H; [reflexivity|].
    cbn in H. apply andb_prop in H as [Hx H].
    rewrite Flatten_sem.flat_codeP_cons, flat_instrP_alloca by exact Hx. cbn [fst snd].
    rewrite IH by exact H. reflexivity.
  Qed.

  Lemma forallb_static_filter (l : code T) : forallb is_static_alloca (filter is_static_alloca l) = true.
  Proof.
    induction l as [|i l IH]; [reflexivity|]. cbn [filter].
    destruct (is_static_alloca i) eqn:E; cbn; [rewrite E; exact IH|exact IH].
  Qed.

  Lemma flat_blockP_hoist (b : block T) c :
    Flatten_sem.flat_blockP (hoist_block b) c =
    (hoist_block (fst (Flatten_sem.flat_blockP b c)), snd (Flatten_sem.flat_blockP b c)).
  Proof.
    unfold Flatten_sem.flat_blockP. cbn [hoist_block blk_code blk_term blk_id blk_phis blk_comments].
    unfold hoist_code at 1. rewrite Flatten_sem.flat_codeP_app.
    rewrite (flat_codeP_allocas _ c (forallb_static_filter _)). cbn [fst snd].
    rewrite flat_codeP_other. rewrite <- (flat_codeP_static (blk_code b) c).
    destruct (Flatten_sem.flat_codeP (blk_code b) c) as [cc n1]. cbn [fst snd].
    destruct (blk_term b) as [[tid tm] tmd].
    destruct (Flatten_sem.flat_termP tm n1) as [[tc tm'] n2] eqn:Et. cbn [fst snd].
    assert (Htc : no_alloca tc)
      by (pose proof (flat_termP_no_alloca tm n1) as H; rewrite Et in H; exact H).
    unfold hoist_block, hoist_code. cbn [blk_id blk_phis blk_code blk_term blk_comments].
    rewrite !filter_app, (no_alloca_filter_static _ Htc), (no_alloca_filter_other _ Htc).
    rewrite app_nil_r, app_assoc. reflexivity.
  Qed.

End HoistFlat.

(** On [typ], the flattener of [Flatten]. *)
Lemma flat_def_hoist (d : definition typ (block typ * list (block typ))) :
  flat_def (hoist_def d) = hoist_def (flat_def d).
Proof.
  destruct d as [p a [e r]]. unfold flat_def, hoist_def. cbn [df_instrs df_prototype df_args].
  rewrite !Flatten_sem.flat_block_eq, flat_blockP_hoist.
  destruct (Flatten_sem.flat_blockP e 1%positive) as [e' n1]. cbn [fst snd].
  destruct (flat_blocks r n1) as [r' n2]. reflexivity.
Qed.

Theorem flatten_hoist_prog (ts : list (toplevel_entity typ (block typ * list (block typ)))) :
  flatten_prog (hoist_prog ts) = hoist_prog (flatten_prog ts).
Proof.
  unfold flatten_prog, hoist_prog. rewrite !map_map. apply map_ext.
  intros t; destruct t; cbn; try reflexivity. rewrite flat_def_hoist. reflexivity.
Qed.

(** Hoisting commutes with the type conversion. *)
Lemma filter_map_comm {A B} (f : A -> B) (P : A -> bool) (Q : B -> bool) l :
  (forall x, Q (f x) = P x) -> filter Q (map f l) = map f (filter P l).
Proof.
  intros H. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite H. destruct (P x); cbn; rewrite IH; reflexivity.
Qed.

Lemma ccode_static (i : instr_id * instr typ * list (metadata typ)) :
  is_static_alloca ((fun '(id, i, md) => (id, cinstr i, tfmap cty md)) i) = is_static_alloca i.
Proof. destruct i as [[id ins] md]. destruct ins; try reflexivity. destruct anns; reflexivity. Qed.

Lemma ccode_filter_static (l : code typ) :
  filter is_static_alloca (ccode l) = ccode (filter is_static_alloca l).
Proof. rewrite !ccode_eq. apply filter_map_comm. apply ccode_static. Qed.

Lemma ccode_filter_other (l : code typ) :
  filter (fun i => negb (is_static_alloca i)) (ccode l) = ccode (filter (fun i => negb (is_static_alloca i)) l).
Proof.
  rewrite !ccode_eq. apply filter_map_comm. intros x. rewrite ccode_static. reflexivity.
Qed.

Lemma cblock_hoist (b : LLVMAst.block typ) : cblock (hoist_block b) = hoist_block (cblock b).
Proof.
  rewrite !cblock_eq. unfold hoist_block, hoist_code. cbn [blk_id blk_phis blk_code blk_term blk_comments].
  rewrite ccode_app, ccode_filter_static. f_equal. f_equal. rewrite <- ccode_filter_other. reflexivity.
Qed.

