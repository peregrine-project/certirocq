(** * CodegenLLVM.Hoist_emit — the static allocas of the emitter's entry blocks.

    The static allocas of the first block of [translate_cfg env chunk e fresh]
    are the root arrays and frame structs of the safepoints of the straight
    line code at the head of [e] (an [Eletapp] with live variables, and a
    chunk head [Econstr]); each is named [ssname k 1] or [ssname k 2] with
    [fresh <= k], and their names are pairwise distinct. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require String.
From CertiRocq.LambdaANF Require Import term identifiers.
From CertiRocq.CodegenLLVM Require Import LambdaANF_to_LLVM LLVM_emit_syntax Hoist.
From Vellvm Require Import Syntax.LLVMAst.
Import ListNotations.
Local Notation exp := term.exp.

Definition alloca_shape (fresh : positive) (i : instr_id * instr typ * list (metadata typ)) : Prop :=
  exists k j t, i = (IId (ssname k j), INSTR_Alloca t [], []) /\ (fresh <= k)%positive /\
    ((j = 1 /\ exists n, t = TYPE_Array n val_ty) \/ (j = 2 /\ t = frame_ty))%nat.

Definition allocas_ok (fresh : positive) (l : code typ) : Prop :=
  Forall (alloca_shape fresh) (List.filter is_static_alloca l) /\
  NoDup (map (fun i => fst (fst i)) (List.filter is_static_alloca l)).

Definition hd_code (blks : list (block typ)) : code typ :=
  match blks with b :: _ => blk_code b | [] => [] end.

Lemma allocas_ok_mono f f' l : (f <= f')%positive -> allocas_ok f' l -> allocas_ok f l.
Proof.
  intros Hle [H1 H2]. split; [|exact H2]. eapply Forall_impl; [|exact H1].
  intros i (k & j & t & E & Hk & Ht). exists k, j, t. split; [exact E|]. split; [lia|exact Ht].
Qed.

Lemma allocas_ok_nil f : allocas_ok f [].
Proof. split; constructor. Qed.

Lemma hd_code_prepend x blks : hd_code (prepend_code x blks) = match blks with [] => [] | _ => x ++ hd_code blks end.
Proof. destruct blks; reflexivity. Qed.

Lemma filter_static_noalloca (x l : code typ) :
  List.filter is_static_alloca x = [] -> List.filter is_static_alloca (x ++ l) = List.filter is_static_alloca l.
Proof. intros H. rewrite List.filter_app, H. reflexivity. Qed.

Lemma allocas_ok_prepend f x blks :
  List.filter is_static_alloca x = [] -> allocas_ok f (hd_code blks) -> allocas_ok f (hd_code (prepend_code x blks)).
Proof.
  intros Hx H. rewrite hd_code_prepend. destruct blks as [|b r]; [apply allocas_ok_nil|].
  unfold allocas_ok. rewrite filter_static_noalloca by exact Hx. exact H.
Qed.

Lemma spill_code_static env r t i rs : List.filter is_static_alloca (spill_code env r t i rs) = [].
Proof. revert i. induction rs as [|y rs IH]; intros i; [reflexivity|]. cbn. apply IH. Qed.

Lemma reload_code_static seed r t i rs : List.filter is_static_alloca (reload_code seed r t i rs) = [].
Proof. revert i. induction rs as [|y rs IH]; intros i; [reflexivity|]. cbn. apply IH. Qed.

Lemma store_fields_static fs env vp i ys : List.filter is_static_alloca (store_fields fs env vp i ys) = [].
Proof. revert i. induction ys as [|y ys IH]; intros i; [reflexivity|]. cbn. apply IH. Qed.

Section Main.
Variables (go ga : ctor_tag -> N) (po : positive -> option (String.string * bool))
          (fs : list positive).
Notation tr := (translate_cfg go ga po fs).

Lemma alloc_code_static env fresh x t ys : List.filter is_static_alloca (alloc_code go ga fs env fresh x t ys) = [].
Proof.
  unfold alloc_code. cbn [List.filter is_static_alloca]. rewrite List.filter_app, store_fields_static. reflexivity.
Qed.

Lemma la_frame_code_static env fresh x f ys e' :
  List.filter is_static_alloca (la_frame_code fs env fresh x f ys e') =
  [ (IId (ssname fresh 1), INSTR_Alloca (TYPE_Array (N.of_nat (length (la_roots fs x e'))) val_ty) [], []);
    (IId (ssname fresh 2), INSTR_Alloca frame_ty [], []) ].
Proof.
  unfold la_frame_code. cbn zeta. cbn [List.filter is_static_alloca].
  rewrite !List.filter_app, spill_code_static, reload_code_static. reflexivity.
Qed.

Lemma ssname_neq_12 s : ssname s 1 <> ssname s 2.
Proof. intros E. apply ssname_inj in E. lia. Qed.

Theorem tr_allocas_ok : forall e env chunk fresh blks f',
  tr env chunk e fresh = (blks, f') -> allocas_ok fresh (hd_code blks).
Proof.
  apply (exp_ind_nested (fun e => forall env chunk fresh blks f',
            tr env chunk e fresh = (blks, f') -> allocas_ok fresh (hd_code blks))).
  - (* Econstr *)
    intros x t ys e' IH env chunk fresh blks f' H.
    destruct ys as [|y ys0] eqn:Hys.
    + destruct (tr env chunk e' fresh) as [b0 f0] eqn:Ht.
      rewrite (tr_constr_nil _ _ _ _ _ _ _ _ _ _ _ _ Ht) in H. injection H as <- <-.
      apply allocas_ok_prepend; [reflexivity|eapply IH; exact Ht].
    + assert (Hne : y :: ys0 <> []) by discriminate.
      destruct (N.leb (hd_nwords ys) chunk) eqn:Hl; subst ys.
      * destruct (tr env (chunk - hd_nwords (y :: ys0))%N e' (Pos.succ fresh)) as [b0 f0] eqn:Ht.
        rewrite (tr_constr_member _ _ _ _ _ _ _ _ _ _ _ _ _ Hne Hl Ht) in H.
        injection H as <- <-.
        apply allocas_ok_prepend; [apply alloc_code_static|].
        eapply allocas_ok_mono; [|eapply IH; exact Ht]. lia.
      * destruct (tr (hd_env fs env fresh x (y :: ys0) e') (chunk_words e') e' (Pos.succ fresh)) as [b0 f0] eqn:Ht.
        rewrite (tr_constr_head _ _ _ _ _ _ _ _ _ _ _ _ _ Hne Hl Ht) in H.
        injection H as <- <-. cbn [hd_code hd_check_blk blk_code]. unfold allocas_ok. cbn [List.filter is_static_alloca map fst].
        split.
        -- repeat constructor.
           ++ eexists _, 1%nat, _. split; [reflexivity|]. split; [lia|]. left. split; [reflexivity|eexists; reflexivity].
           ++ eexists _, 2%nat, _. split; [reflexivity|]. split; [lia|]. right. split; reflexivity.
        -- constructor; [|constructor; [intros []|constructor]].
           intros [E|[]]. assert (E' : ssname fresh 2 = ssname fresh 1) by congruence. apply ssname_inj in E'. lia.
  - (* Ecase *)
    intros y arms _ env chunk fresh blks f' H.
    destruct (arm_loop_d (fun ae fr => tr env 0%N ae fr) go ga arms fresh) as [[ab ae] f1] eqn:Ha.
    rewrite (tr_case _ _ _ _ _ _ _ _ _ _ _ _ Ha) in H. injection H as <- <-. apply allocas_ok_nil.
  - (* Eproj *)
    intros x t n y e' IH env chunk fresh blks f' H.
    destruct (tr env chunk e' fresh) as [b0 f0] eqn:Ht.
    rewrite (tr_proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht) in H. injection H as <- <-.
    apply allocas_ok_prepend; [reflexivity|eapply IH; exact Ht].
  - (* Eletapp *)
    intros x f ft ys e' IH env chunk fresh blks f' H.
    destruct (tr (la_env fs env fresh x e') 0%N e' (Pos.succ fresh)) as [b0 f0] eqn:Ht.
    rewrite (tr_letapp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht) in H. injection H as <- <-.
    pose proof (IH _ _ _ _ _ Ht) as Hk.
    destruct (la_code_cases fs env fresh x f ys e') as [[_ E]|E]; rewrite E.
    + apply allocas_ok_prepend; [reflexivity|]. eapply allocas_ok_mono; [|exact Hk]. lia.
    + rewrite hd_code_prepend. destruct b0 as [|b r]; [apply allocas_ok_nil|].
      unfold allocas_ok. rewrite List.filter_app, la_frame_code_static. cbn [app map fst].
      destruct Hk as [Hk1 Hk2]. split.
      * constructor; [|constructor].
        -- eexists _, 1%nat, _. split; [reflexivity|]. split; [lia|]. left. split; [reflexivity|eexists; reflexivity].
        -- eexists _, 2%nat, _. split; [reflexivity|]. split; [lia|]. right. split; reflexivity.
        -- eapply Forall_impl; [|exact Hk1]. intros i (k & j & t & Ei & Hki & Ht').
           exists k, j, t. split; [exact Ei|]. split; [lia|exact Ht'].
      * assert (Hnin : forall j, ~ In (IId (ssname fresh j)) (map (fun i => fst (fst i)) (List.filter is_static_alloca (hd_code (b :: r))))).
        { intros j Hin. apply in_map_iff in Hin. destruct Hin as (i & Ei & Hi).
          rewrite Forall_forall in Hk1. destruct (Hk1 i Hi) as (k & j' & t & -> & Hk' & _).
          cbn in Ei. assert (E' : ssname k j' = ssname fresh j) by congruence. apply ssname_inj in E'. lia. }
        constructor.
        -- intros [E1|Hin]; [assert (E' : ssname fresh 2 = ssname fresh 1) by congruence; apply ssname_inj in E'; lia|exact (Hnin 1%nat Hin)].
        -- constructor; [exact (Hnin 2%nat)|exact Hk2].
  - (* Efun *)
    intros fds e' IH env chunk fresh blks f' H. rewrite tr_fun in H. eapply IH; exact H.
  - (* Eapp *)
    intros f ft ys env chunk fresh blks f' H. rewrite tr_app in H. injection H as <- <-.
    split; constructor.
  - (* Eprim_val *)
    intros x pv e' IH env chunk fresh blks f' H.
    destruct (tr env chunk e' fresh) as [b0 f0] eqn:Ht.
    rewrite (tr_prim_val _ _ _ _ _ _ _ _ _ _ _ _ Ht) in H. injection H as <- <-.
    apply allocas_ok_prepend; [reflexivity|eapply IH; exact Ht].
  - (* Eprim *)
    intros x p ys e' IH env chunk fresh blks f' H.
    destruct (tr env 0%N e' fresh) as [b0 f0] eqn:Ht.
    rewrite (tr_prim _ _ _ _ _ _ _ _ _ _ _ _ _ Ht) in H. injection H as <- <-.
    apply allocas_ok_prepend; [unfold prim_call; destruct (po p) as [[? []]|]; reflexivity|eapply IH; exact Ht].
  - (* Ehalt *)
    intros x env chunk fresh blks f' H. rewrite tr_halt in H. injection H as <- <-. apply allocas_ok_nil.
Qed.

End Main.
