From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.EG
  CTree.Events.Writer
  Logic.Core.

Generalizable All Variables.

Import CTreeNotations TiclNotations CoindNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.

(** Shallow kernels expose one real transition, with predicates evaluated on
    the continuing normal form.  A live guard is necessary at next steps. *)
Lemma quntil_unfold {E B X} q
    (P Q : ctree E B X -> World E -> Prop) t w :
  quntil q P Q t w <-> Q t w \/ qnext q P (quntil q P Q) t w.
Proof.
  destruct q; cbn [quntil qnext]; split; intro H.
  - inversion H; subst; [now left|now right].
  - destruct H; [now apply MatchA|now apply StepA].
  - inversion H; subst; [now left|now right].
  - destruct H; [now apply MatchE|now apply StepE].
Qed.

Lemma qnext_vis_ask_iff {E B X Y} q (e : E Y)
    (k : Y -> ctree E B X)
    (P Q : ctree E B X -> World E -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) w :
  is_active w ->
  qnext q P Q (Vis e k) w <-> P (Vis e k) w /\ Q (Vis e k) (Pas e).
Proof.
  intros Ha; destruct q; cbn [qnext]; unfold anc, enc; split.
  - intros (Hp & Hs & Hnext); split; [exact Hp|].
    apply Hnext; apply ktrans_vis_ask; auto.
  - intros (Hp & Hnext); split; [exact Hp|]; split.
    + now apply can_step_vis_ask.
    + intros t' w' TR; apply ktrans_vis_ask in TR as (-> & Heq); auto.
      now rewrite Heq.
  - intros (Hp & t' & w' & TR & Hnext); split; [exact Hp|].
    apply ktrans_vis_ask in TR as (-> & Heq); auto.
    now rewrite Heq in Hnext.
  - intros (Hp & Hnext); split; [exact Hp|].
    exists (Vis e k), (Pas e); split; [|exact Hnext].
    apply ktrans_vis_ask; auto.
Qed.

Lemma qnext_vis_rcv_iff {E B X Y} q (e : E Y)
    (k : Y -> ctree E B X) (y0 : Y)
    (P Q : ctree E B X -> World E -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) :
  qnext q P Q (Vis e k) (Pas e) <->
  P (Vis e k) (Pas e) /\
    match q with
    | Q_A => forall y, Q (k y) (Act e y)
    | Q_E => exists y, Q (k y) (Act e y)
    end.
Proof.
  destruct q; cbn [qnext]; unfold anc, enc; split.
  - intros (Hp & Hs & Hnext); split; [exact Hp|].
    intro y; apply Hnext; apply ktrans_vis_rcv; exists y; auto.
  - intros (Hp & Hnext); split; [exact Hp|]; split.
    + apply (can_step_vis_rcv e k y0).
    + intros t' w' TR; apply ktrans_vis_rcv in TR as (y & -> & Heq).
      rewrite Heq; apply Hnext.
  - intros (Hp & t' & w' & TR & Hnext); split; [exact Hp|].
    apply ktrans_vis_rcv in TR as (y & -> & Heq).
    exists y; now rewrite Heq in Hnext.
  - intros (Hp & y & Hnext); split; [exact Hp|].
    exists (k y), (Act e y); split; [|exact Hnext].
    apply ktrans_vis_rcv; exists y; auto.
Qed.

Lemma qnext_brS_iff {E B X Y} q (c : B Y)
    (k : Y -> ctree E B X) (y0 : Y)
    (P Q : ctree E B X -> World E -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) w :
  qnext q P Q (BrS c k) w <->
  P (BrS c k) w /\
    match q with
    | Q_A => forall y, Q (k y) w
    | Q_E => exists y, Q (k y) w
    end.
Proof.
  destruct q; cbn [qnext]; unfold anc, enc; split.
  - intros (Hp & Hs & Hnext); split; [exact Hp|].
    intro y; apply Hnext, ktrans_brS; exists y; split2;
      eauto using HP_live with ticl.
  - intros (Hp & Hnext); split; [exact Hp|]; split.
    + apply (can_step_brS c k y0); now apply HP_live in Hp.
    + intros t' w' TR; apply ktrans_brS in TR as (y & Heq & -> & Hd).
      rewrite Heq; apply Hnext.
  - intros (Hp & t' & w' & TR & Hnext); split; [exact Hp|].
    apply ktrans_brS in TR as (y & Heq & -> & Hd).
    exists y; now rewrite Heq in Hnext.
  - intros (Hp & y & Hnext); split; [exact Hp|].
    exists (k y), w; split; [|exact Hnext].
    apply ktrans_brS; exists y; split2; eauto using HP_live with ticl.
Qed.

Lemma qnext_log_ask_iff {W B X} q (o : W) (t : ctreeW W B X)
    (P Q : ctreeW W B X -> World (writerE W) -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) w :
  is_active w ->
  qnext q P Q (log o;; t) w <->
  P (log o;; t) w /\ Q (log o;; t) (Wait o).
Proof.
  intros Ha.
  unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
  exact (qnext_vis_ask_iff q (Log o) (fun _ => t) P Q HP HP_live HQ w Ha).
Qed.

Lemma qnext_log_rcv_iff {W B X} q (o : W) (t : ctreeW W B X)
    (P Q : ctreeW W B X -> World (writerE W) -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) :
  qnext q P Q (log o;; t) (Wait o) <->
  P (log o;; t) (Wait o) /\ Q t (Observed o).
Proof.
  unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
  rewrite (qnext_vis_rcv_iff q (Log o) (fun _ => t) tt P Q HP HP_live HQ).
  destruct q; cbn.
  - split.
    + intros (Hp & Hnext); split; [exact Hp|apply Hnext].
    + intros (Hp & Hnext); split; [exact Hp|intros []; exact Hnext].
  - split.
    + intros (Hp & Hnext); split; [exact Hp|].
      destruct Hnext as ([] & Hnext); exact Hnext.
    + intros (Hp & Hnext); split; [exact Hp|exists tt; exact Hnext].
Qed.

Lemma qnext_step_iff {E B X} q (t : ctree E B X)
    (P Q : ctree E B X -> World E -> Prop)
    (HP : Proper (sbisimT Leq ==> eq ==> iff) P)
    (HP_live : forall t w, P t w -> is_live w)
    (HQ : Proper (sbisimT Leq ==> eq ==> iff) Q) w :
  qnext q P Q (Step t) w <-> P (Step t) w /\ Q t w.
Proof.
  destruct q; cbn [qnext]; unfold anc, enc; split.
  - intros (Hp & Hs & Hnext); split; [exact Hp|].
    apply Hnext, ktrans_step; split2; eauto using HP_live with ticl.
  - intros (Hp & Hnext); split; [exact Hp|]; split.
    + apply can_step_step; now apply HP_live in Hp.
    + intros t' w' TR; apply ktrans_step in TR as (Heq & -> & Hd).
      now rewrite Heq.
  - intros (Hp & t' & w' & TR & Hnext); split; [exact Hp|].
    apply ktrans_step in TR as (Heq & -> & Hd); now rewrite Heq in Hnext.
  - intros (Hp & Hnext); split; [exact Hp|].
    exists t, w; split; [|exact Hnext].
    apply ktrans_step; split2; eauto using HP_live with ticl.
Qed.

Lemma qnext_dead_iff {E B X} q (t : ctree E B X)
    (P Q : ctree E B X -> World E -> Prop) w :
  (forall u z, ~ ktrans t w u z) -> (qnext q P Q t w <-> False).
Proof.
  intro Dead; destruct q; cbn [qnext]; unfold anc, enc;
    split; [intros (_ & (u & z & TR) & _)|contradiction|
            intros (_ & u & z & TR & _)|contradiction];
    exact (Dead u z TR).
Qed.

Lemma quntil_dead_iff {E B X} q (t : ctree E B X)
    (P Q : ctree E B X -> World E -> Prop) w :
  (forall u z, ~ ktrans t w u z) -> (quntil q P Q t w <-> Q t w).
Proof. intro Dead; rewrite quntil_unfold, qnext_dead_iff by exact Dead; tauto. Qed.

Lemma spin_no_ktrans {E B X} w :
  forall (u : ctree E B X) z, ~ ktrans CTree.spin w u z.
Proof.
  intros u z TR.
  apply ktrans_inv in TR as
      [(_ & _ & TR) | [(? & ? & ? & _ & _ & TR & _)
                     | [(? & ? & ? & ? & _ & _ & TR & _) | (? & _ & TR & _)]]];
    eapply spin_is_stuck; exact TR.
Qed.

(** * TICL sequential composition ([bind]) lemmas for ctrees. *)
(** Immediate-return premises use [ret]; until premises reach [ret] leaves,
    where the continuation takes over the complete temporal obligation. *)
Section BindLemmas.
  Context {E B: Type -> Type}.

  (** Prove by induction on formulas [φ]; if [t] satisfies prefix formula [φ] then so do all its extensions ([x <- t ;; k x]) *)
  Theorem ticll_bind_l{X Y}: forall (t: ctree E B Y) (k: Y -> ctree E B X) (φ : ticll E) w,
      <( t, w |=L φ )> ->
      <( {x <- t ;; k x}, w |=L φ )>.
  Proof.
    intros.
    generalize dependent t.
    revert X Y w k.
    induction φ as [p | q φ1 IHφ1 φ2 IHφ2 | q φ1 IHφ1 φ2 IHφ2 | q φ IHφ | φ1 IHφ1 φ2 IHφ2 | φ1 IHφ1 φ2 IHφ2] using ticll_ind; intros; try destruct q; intros.
    - (* NOW *) cdestruct H; now csplit.
    - (* AU *)
      cinduction H; intros; subst.
      + (* MatchA *) cleft; auto with ticl.
      + (* StepA *)
        cright; csplit; auto with ticl. 
        * (* can_step *)          
          destruct Hs as (t' & w' & TR').
          eapply can_step_bind_l with t' w'; auto.
          specialize (Hau _ _ TR').
          change (auc (entails Y false φ1) (entails Y false φ2) ?t ?w)
            with <( t, w |=L φ1 AU φ2 )> in Hau.
          now eapply ticl_is_live in Hau. 
        * (* AN AF *)
          intros t_ w' TR_.
          apply ktrans_bind_inv in TR_ as
              [(t' & TR' & Hd & ->) |
                (x & ? & TR' & Hr & TRk)].
          -- specialize (Hau _ _ TR').
             apply HInd; auto with ticl.
          -- specialize (HInd _ _ TR').
             apply ticl_is_live in HInd; inv Hr; inv HInd.
    - (* EU *)      
      cinduction H; intros; subst.
      + (* MatchE *) cleft; auto with ticl.
      + (* StepE *)
        cright; csplit; auto with ticl.
        exists (x <- t0 ;; k x), w0; split.
        * apply ktrans_bind_l; auto with ticl.
          now apply ticl_is_live in HInd. 
        * apply HInd.
    - (* AN *)
      cdestruct H; csplit; auto with ticl.
      + (* can_step *) destruct Hs as (t' & w' & TR).
        apply can_step_bind_l with t' w'; auto with ticl.
        eapply ticl_is_live, (H _ _ TR).
      + (* forall *) intros t' w' TR.
        apply ktrans_bind_inv in TR as
            [(t_ & TR' & Hd & ->) |
              (x & w_ & TR' & Hr & TRk)].
        * apply IHφ2, H; auto with ticl.
        * specialize (H _ _ TR').
          inv Hr; apply ticl_is_live in H; inv H.
    - (* EN *)
      cdestruct H; csplit; auto with ticl.
      exists (x <- t0;; k x), w0; split; auto with ticl.
      apply ktrans_bind_l; auto with ticl.
      now apply ticl_is_live in H.
    - (* AG *)
      generalize dependent t.
      revert w.
      coinduction_g R CIH; intros w t H; split2.
      + apply IHφ.
        now cdestruct H.
      + cdestruct H.
        destruct Hs as (t' & w' & TR).
        apply can_step_bind_l with t' w'; auto with ticl.
        eapply ticl_is_live, (H _ _ TR).
      + intros t' w' TR.
        cdestruct H.
        apply ktrans_bind_inv in TR as
            [(t_ & TR' & Hd & ->) |
              (x & w_ & TR' & Hr & TRk)].
        * apply CIH; auto with ticl.
        * specialize (H _ _ TR').
          inv Hr; apply ticl_is_live in H; inv H.
    - (* EG *)
      generalize dependent t.
      revert w.
      coinduction_g R CIH; intros w t H; split.
      + apply IHφ.
        now cdestruct H.
      + cdestruct H.
        exists (x <- t0;; k x), w0.
        split; auto with ticl.
        apply ktrans_bind_l; auto with ticl.
        eapply ticl_is_live, H.
    - (* AND *)
      cdestruct H; csplit; auto with ticl.
    - (* OR *)
      cdestruct H; [cleft | cright]; auto with ticl.
  Qed.

  (** Native return hands the complete indexed obligation to the continuation. *)
  Theorem ticl_bind_ret {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w (p : ticl E (opt X b)) R,
      <( t, w |=R ret R )> ->
      (forall y w', R y w' -> <( {k y}, w' |= p )>) ->
      <( {CTree.bind t k}, w |= p )>.
  Proof.
    intros * Hret Hk; apply ret_same_step in Hret as (x & HR & Hss).
    eapply entails_same_step; [apply same_step_sym, Hss | now apply Hk].
  Qed.

  Theorem ticl_bind_ret_eq {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w (p : ticl E (opt X b)) r wr,
      <( t, w |=R ret= r wr )> ->
      <( {k r}, wr |= p )> -> <( {CTree.bind t k}, w |= p )>.
  Proof.
    intros * Hret Hk; eapply ticl_bind_ret; [exact Hret |].
    now intros y z [<- <-].
  Qed.

  Theorem an_bind_l {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) R,
      <( t, w |=R phi AN ret R )> ->
      (forall y w', R y w' -> <( {k y}, w' |= psi )>) ->
      <( {CTree.bind t k}, w |= phi AN psi )>.
  Proof.
    intros * H Hk; apply ticl_an in H as (Hp & Hs & Hnext); apply ticl_an.
    split; [now apply ticll_bind_l | split].
    - destruct Hs as (u & z & TR); eapply can_step_bind_l; [exact TR |].
      eapply ticl_is_live; apply Hnext; exact TR.
    - intros u z TR; apply ktrans_bind_inv in TR as
        [(v & TR & Hd & ->) | (x & wr & TR & Hd & TRk)].
      + specialize (Hnext _ _ TR); apply ret_same_step in Hnext as (x & HR & Hss).
        eapply entails_same_step; [apply same_step_sym, Hss | now apply Hk].
      + specialize (Hnext _ _ TR); apply ticl_is_live in Hnext; inv Hd; inv Hnext.
  Qed.

  Theorem u_bind_r {X Y} {b : bool} (q : ticlq) :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) R,
      <( t, w |=R {Cu q phi <( ret R )>} )> ->
      (forall y w', R y w' -> <( {k y}, w' |= {Cu q phi psi} )>) ->
      <( {CTree.bind t k}, w |= {Cu q phi psi} )>.
  Proof.
    intros * H Hk; destruct q.
    - assert (ND : forall (u : ctree E B Y) z,
        auc (entails Y false phi) (entails Y true (CRet R)) u z -> is_live z).
      { intros u z Hu; eapply (ticl_is_live Y true u z (Cu Q_A phi (CRet R))).
        now apply ticl_au. }
      apply ticl_au in H; apply ticl_au; induction H.
      + apply ret_same_step in H as (x & HR & Hss).
        apply ticl_au; eapply entails_same_step; [apply same_step_sym, Hss | now apply Hk].
      + destruct H as (Hp & Hs & Hnext); destruct H0 as (_ & _ & IH).
        apply StepA; split; [now apply ticll_bind_l | split].
        * destruct Hs as (u & z & TR); eapply can_step_bind_l; [exact TR |].
          eapply ND; now apply (Hnext _ _ TR).
        * intros u z TR; apply ktrans_bind_inv in TR as
            [(v & TR & Hd & ->) | (x & wr & TR & Hd & TRk)].
          -- apply IH; exact TR.
          -- pose proof (ND _ _ (Hnext _ _ TR)) as Hnd; inv Hd; inv Hnd.
    - assert (ND : forall (u : ctree E B Y) z,
        euc (entails Y false phi) (entails Y true (CRet R)) u z -> is_live z).
      { intros u z Hu; eapply (ticl_is_live Y true u z (Cu Q_E phi (CRet R))).
        now apply ticl_eu. }
      apply ticl_eu in H; apply ticl_eu; induction H.
      + apply ret_same_step in H as (x & HR & Hss).
        apply ticl_eu; eapply entails_same_step; [apply same_step_sym, Hss | now apply Hk].
      + destruct H as (Hp & u & z & TR & Hsource & IH).
        apply StepE; split; [now apply ticll_bind_l |].
        exists (CTree.bind u k), z; split; [|exact IH].
        apply ktrans_bind_l; [exact TR | now apply ND in Hsource].
  Qed.

  (** [u_bind_r] at [AU]. *)
  Theorem au_bind_r {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) R,
      <( t, w |=R phi AU ret R )> ->
      (forall y w', R y w' -> <( {k y}, w' |= phi AU psi )>) ->
      <( {CTree.bind t k}, w |= phi AU psi )>.
  Proof. apply (u_bind_r (b:=b) Q_A). Qed.

  (** [u_bind_r] at [EU]. *)
  Theorem eu_bind_r {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) R,
      <( t, w |=R phi EU ret R )> ->
      (forall y w', R y w' -> <( {k y}, w' |= phi EU psi )>) ->
      <( {CTree.bind t k}, w |= phi EU psi )>.
  Proof. apply (u_bind_r (b:=b) Q_E). Qed.

  Theorem u_bind_r_eq {X Y} {b : bool} (q : ticlq) :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) r wr,
      <( t, w |=R {Cu q phi <( ret= r wr )>} )> ->
      <( {k r}, wr |= {Cu q phi psi} )> ->
      <( {CTree.bind t k}, w |= {Cu q phi psi} )>.
  Proof.
    intros * H Hk; eapply (u_bind_r q); [exact H |]; now intros y z [<- <-].
  Qed.

  (** [u_bind_r_eq] at [AU]. *)
  Theorem au_bind_r_eq {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) r wr,
      <( t, w |=R phi AU ret= r wr )> ->
      <( {k r}, wr |= phi AU psi )> ->
      <( {CTree.bind t k}, w |= phi AU psi )>.
  Proof. apply (u_bind_r_eq (b:=b) Q_A). Qed.

  (** [u_bind_r_eq] at [EU]. *)
  Theorem eu_bind_r_eq {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) r wr,
      <( t, w |=R phi EU ret= r wr )> ->
      <( {k r}, wr |= phi EU psi )> ->
      <( {CTree.bind t k}, w |= phi EU psi )>.
  Proof. apply (u_bind_r_eq (b:=b) Q_E). Qed.

  Theorem ax_au_bind_r {X Y} {b : bool} :
    forall (t : ctree E B Y) (k : Y -> ctree E B X) w
      (phi : ticll E) (psi : ticl E (opt X b)) R,
      <( t, w |=R AX (phi AU ret R) )> ->
      (forall y w', R y w' -> <( {k y}, w' |= phi AU psi )>) ->
      <( {CTree.bind t k}, w |= AX (phi AU psi) )>.
  Proof.
    intros * H Hk; apply ticl_an in H as (Hp & Hs & Hnext); apply ticl_an.
    split; [now apply ticll_bind_l | split].
    - destruct Hs as (u & z & TR); eapply can_step_bind_l; [exact TR |].
      eapply ticl_is_live; apply Hnext; exact TR.
    - intros u z TR; apply ktrans_bind_inv in TR as
        [(v & TR & Hd & ->) | (x & wr & TR & Hd & TRk)].
      + eapply au_bind_r; [apply Hnext; exact TR | exact Hk].
      + specialize (Hnext _ _ TR); apply ticl_is_live in Hnext; inv Hd; inv Hnext.
  Qed.

  (** A fixed terminal result on every successor is exactly native return. *)
  Lemma ret_done_eq_iff {X} (t : ctree E B X) w r wr :
    anc ⟦⊤⟧L
      (fun _ wd => done_with (fun x z => r = x /\ wr = z) wd) t w <->
    <( t, w |=R ret= r wr )>.
  Proof.
    split.
    - intros (Htop & Hs & Htr).
      assert (Hw : wr = w).
      { destruct Hs as (t' & wd & TR).
        specialize (Htr _ _ TR).
        destruct Htr as [o x Hpost].
        destruct Hpost as (_ & ->).
        now apply ktrans_to_done_inv in TR as (_ & ->). }
      subst wr.
      apply ticl_ret; exists r; split; [split; reflexivity |].
      split; [now apply ticl_is_live in Htop |].
      split; [exact Hs |].
      intros t' wd TR; apply done_of_eq; now apply (Htr t' wd).
    - apply ret_done_next.
  Qed.


  (** ** Structural rule for sequencing under [AG]. *)
  (** [t] satisfies [φ] until it returns with post-condition [R], and [k x]
      satisfies [AG ψ] for every [R x w]. The states of the prefix are states
      of [x <- t ;; k x], so they satisfy [φ AU ψ]; the first premise turns that
      into [ψ]. Take [φ := ψ] for a state formula ([impll_au_self]) and
      [φ := ⊤] for [ψ := AF χ] ([equiv_au_idem]). *)
  Lemma ag_bind_r{X Y}: forall (t: ctree E B X)
                          w (k: X -> ctree E B Y) (φ ψ : ticll E) R,
      (forall (u: ctree E B Y) z, <( u, z |=L φ AU ψ )> -> <( u, z |=L ψ )>) ->
      <( t, w |=R φ AU ret R )> ->
      (forall (x: X) (w: World E), R x w -> <( {k x}, w |=L AG ψ )>) ->
      <( {x <- t ;; k x} , w |=L AG ψ )>.
  Proof.
    intros * Habs Hau Hk.
    assert (Hkψ: forall x z, R x z -> <( {k x}, z |=L φ AU ψ )>).
    { intros x z HR; apply ticl_au, MatchA; now apply impll_ag_refl, Hk. }
    rewrite unfold_entails_ag.
    apply ticl_au in Hau; induction Hau as [t w Hr | t w Hstep IH].
    - (* [ret R]: same successors as [k x] *)
      apply ret_same_step in Hr as (x & HR & Hss).
      eapply (agc_chain_same_step _ (entails_same_step false ψ) (chain_gfp _));
        [apply same_step_sym, Hss | now apply Hk].
    - (* a prefix state *)
      pose proof Hstep as (Hp & Hs & Hnext); destruct IH as (_ & _ & IH).
      apply (gfp_fp (agcF _)); split3.
      + apply Habs; apply (au_bind_r (b:=false)) with (R:=R);
          [apply ticl_au; now apply StepA | exact Hkψ].
      + destruct Hs as (t' & w' & TR); apply can_step_bind_l with t' w'; [exact TR |].
        eapply ticl_is_live, ticl_au, Hnext, TR.
      + intros u z TR; apply ktrans_bind_inv in TR as
            [(t' & TR & Hd & Heq) | (x & wr & TR & Hd & TRk)].
        * rewrite Heq; apply IH, TR.
        * specialize (Hnext _ _ TR); apply ticl_au, ticl_is_live in Hnext; inv Hd; inv Hnext.
  Qed.

  (** ** Structural rule for sequencing under [EG]. *)
  Lemma eg_bind_r{X Y}: forall (t: ctree E B X) w (k: X -> ctree E B Y) R (φ : ticll E),
      <( t, w |=R φ EU ret R )> ->
      (forall r w', R r w' -> <( {k r}, w' |=L EG φ )>) ->
      <( {x <- t ;; k x} , w |=L EG φ )>.
  Proof.
    intros * Heu Hk.
    rewrite unfold_entails_eg.
    apply ticl_eu in Heu; induction Heu as [t w Hr | t w (Hp & t' & w' & TR & Heu & IH)].
    - (* [ret R]: same successors as [k x] *)
      apply ret_same_step in Hr as (x & HR & Hss).
      eapply (egc_chain_same_step _ (entails_same_step false φ) (chain_gfp _));
        [apply same_step_sym, Hss | now apply Hk].
    - (* a prefix state on the witness path *)
      apply (gfp_fp (egcF _)); split; [now apply ticll_bind_l |].
      exists (x <- t' ;; k x), w'; split; [| exact IH].
      apply ktrans_bind_l; [exact TR |].
      eapply ticl_is_live, ticl_eu, Heu.
  Qed.
  
  (** Helper version of [eg_bind_r] for deterministic [t] ([ret= r wr]). *)
  Lemma eg_bind_r_eq{X Y}: forall (t: ctree E B X) r
                          w wr (k: X -> ctree E B Y) (φ : ticll E),
      <( t, w |=R φ EU ret= r wr )> ->
      <( {k r}, wr |=L EG φ )> ->
      <( {x <- t ;; k x} , w |=L EG φ )>.
  Proof.
    intros.
    apply eg_bind_r with (R:=fun r_ w_ => r = r_ /\ wr = w_); auto.
    now intros * (-> & ->).
  Qed.

End BindLemmas.

(** ** Convenience lemmas for [bind] and instrumentation events [log s]. *)
Section LogLemmas.
  Context {B: Type -> Type}.

  (** A log is two steps: it asks [Log s] from an active world, then receives [tt]. *)
  Lemma an_log_ask_iff {X W} {b : bool} (s : W) (k : ctreeW W B X) w
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    is_active w ->
    <( {log s;; k}, w |= phi AN psi )> <->
    <( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |= psi )>.
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    now rewrite an_vis_ask by exact Ha.
  Qed.
  Lemma an_log_rcv_iff {X W} {b : bool} (s : W) (k : ctreeW W B X)
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    <( {log s;; k}, {Wait s} |= phi AN psi )> <->
    <( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |= psi )>.
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    rewrite (an_vis_rcv (b:=b) (Log s) _ tt); split.
    - intros [Hp Hnext]; split; [exact Hp | exact (Hnext tt)].
    - intros [Hp Hnext]; split; [exact Hp | intros []; exact Hnext].
  Qed.
  Lemma au_log_ask_iff {X W} {b : bool} (s : W) (k : ctreeW W B X) w
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    is_active w ->
    <( {log s;; k}, w |= phi AU psi )> <->
    <( {log s;; k}, w |= psi )> \/
    (<( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |= phi AU psi )>).
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    now rewrite <- au_vis_ask by exact Ha.
  Qed.
  Lemma au_log_rcv_iff {X W} {b : bool} (s : W) (k : ctreeW W B X)
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    <( {log s;; k}, {Wait s} |= phi AU psi )> <->
    <( {log s;; k}, {Wait s} |= psi )> \/
    (<( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |= phi AU psi )>).
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    rewrite <- (au_vis_rcv (b:=b) (Log s) _ tt); split.
    - intros [Hp | [Hg Hnext]]; [now left | right; split; [exact Hg | exact (Hnext tt)]].
    - intros [Hp | [Hg Hnext]]; [now left | right; split; [exact Hg | intros []; exact Hnext]].
  Qed.
  Lemma ag_log_ask_iff {X W} (s : W) (k : ctreeW W B X) w (phi : ticll (writerE W)) :
    is_active w ->
    <( {log s;; k}, w |=L AG phi )> <->
    <( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |=L AG phi )>.
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    pose proof (ag_vis_ask (Log s) (fun _ : unit => k) w phi Ha) as Hag.
    now rewrite <- Hag.
  Qed.
  Lemma ag_log_rcv_iff {X W} (s : W) (k : ctreeW W B X) (phi : ticll (writerE W)) :
    <( {log s;; k}, {Wait s} |=L AG phi )> <->
    <( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |=L AG phi )>.
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    pose proof (ag_vis_rcv (Log s) (fun _ : unit => k) tt phi) as Hag.
    rewrite <- Hag; split.
    - intros [Hp Hnext]; split; [exact Hp | exact (Hnext tt)].
    - intros [Hp Hnext]; split; [exact Hp | intros []; exact Hnext].
  Qed.
  Lemma en_log_ask_iff {X W} {b : bool} (s : W) (k : ctreeW W B X) w
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    is_active w ->
    <( {log s;; k}, w |= phi EN psi )> <->
    <( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |= psi )>.
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    now rewrite en_vis_ask by exact Ha.
  Qed.
  Lemma en_log_rcv_iff {X W} {b : bool} (s : W) (k : ctreeW W B X)
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    <( {log s;; k}, {Wait s} |= phi EN psi )> <->
    <( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |= psi )>.
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    rewrite (en_vis_rcv (b:=b) (Log s) _); split.
    - intros [Hp [[] Hnext]]; now split.
    - intros [Hp Hnext]; split; [exact Hp | exists tt; exact Hnext].
  Qed.
  Lemma eu_log_ask_iff {X W} {b : bool} (s : W) (k : ctreeW W B X) w
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    is_active w ->
    <( {log s;; k}, w |= phi EU psi )> <->
    <( {log s;; k}, w |= psi )> \/
    (<( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |= phi EU psi )>).
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    now rewrite <- eu_vis_ask by exact Ha.
  Qed.
  Lemma eu_log_rcv_iff {X W} {b : bool} (s : W) (k : ctreeW W B X)
      (phi : ticll (writerE W)) (psi : ticl (writerE W) (opt X b)) :
    <( {log s;; k}, {Wait s} |= phi EU psi )> <->
    <( {log s;; k}, {Wait s} |= psi )> \/
    (<( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |= phi EU psi )>).
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    rewrite <- (eu_vis_rcv (b:=b) (Log s) _); split.
    - intros [Hp | [Hg [[] Hnext]]]; [now left | right; now split].
    - intros [Hp | [Hg Hnext]]; [now left | right; split; [exact Hg | exists tt; exact Hnext]].
  Qed.
  Lemma eg_log_ask_iff {X W} (s : W) (k : ctreeW W B X) w (phi : ticll (writerE W)) :
    is_active w ->
    <( {log s;; k}, w |=L EG phi )> <->
    <( {log s;; k}, w |=L phi )> /\ <( {log s;; k}, {Wait s} |=L EG phi )>.
  Proof.
    intros Ha; unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    pose proof (eg_vis_ask (Log s) (fun _ : unit => k) w phi Ha) as Heg.
    now rewrite <- Heg.
  Qed.
  Lemma eg_log_rcv_iff {X W} (s : W) (k : ctreeW W B X) (phi : ticll (writerE W)) :
    <( {log s;; k}, {Wait s} |=L EG phi )> <->
    <( {log s;; k}, {Wait s} |=L phi )> /\ <( k, {Observed s} |=L EG phi )>.
  Proof.
    unfold log, CTree.trigger; rewrite bind_vis; setoid_rewrite bind_ret_l.
    pose proof (eg_vis_rcv (Log s) (fun _ : unit => k) phi) as Heg.
    rewrite <- Heg; split.
    - intros [Hp [[] Hnext]]; now split.
    - intros [Hp Hnext]; split; [exact Hp | exists tt; exact Hnext].
  Qed.

  (** A log takes two next steps: [phi] holds before asking, [phi'] while waiting. *)
  Lemma an_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (phi phi' : ticll (writerE S)) (psi : ticl (writerE S) (opt X b)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi' )> ->
    <( k, {Observed s} |= psi )> ->
    <( {log s;; k}, w |= phi AN (phi' AN psi) )>.
  Proof.
    intros * Ha Hphi Hphi' Hpsi.
    apply an_log_ask_iff; auto; split; auto.
    apply an_log_rcv_iff; auto.
  Qed.
  Lemma ax_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (psi : ticl (writerE S) (opt X b)),
    is_active w -> <( k, {Observed s} |= psi )> ->
    <( {log s;; k}, w |= AX (AX psi) )>.
  Proof. intros; apply an_log; auto; apply ticl_now; auto with ticl. Qed.
  Lemma au_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (phi : ticll (writerE S)) (psi : ticl (writerE S) (opt X b)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi )> ->
    <( k, {Observed s} |= phi AU psi )> ->
    <( {log s;; k}, w |= phi AU psi )>.
  Proof.
    intros * Ha Hphi Hphi' Hk.
    apply au_log_ask_iff; auto; right; split; auto.
    apply au_log_rcv_iff; right; auto.
  Qed.
  Lemma af_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (psi : ticl (writerE S) (opt X b)),
    is_active w -> <( k, {Observed s} |= AF psi )> ->
    <( {log s;; k}, w |= AF psi )>.
  Proof. intros; apply au_log; auto; apply ticl_now; auto with ticl. Qed.
  Lemma en_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (phi phi' : ticll (writerE S)) (psi : ticl (writerE S) (opt X b)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi' )> ->
    <( k, {Observed s} |= psi )> ->
    <( {log s;; k}, w |= phi EN (phi' EN psi) )>.
  Proof.
    intros * Ha Hphi Hphi' Hpsi.
    apply en_log_ask_iff; auto; split; auto.
    apply en_log_rcv_iff; auto.
  Qed.
  Lemma eu_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (phi : ticll (writerE S)) (psi : ticl (writerE S) (opt X b)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi )> ->
    <( k, {Observed s} |= phi EU psi )> ->
    <( {log s;; k}, w |= phi EU psi )>.
  Proof.
    intros * Ha Hphi Hphi' Hk.
    apply eu_log_ask_iff; auto; right; split; auto.
    apply eu_log_rcv_iff; right; auto.
  Qed.
  Lemma ef_log {X S} {b : bool} : forall (s : S) (k : ctreeW S B X) w
      (psi : ticl (writerE S) (opt X b)),
    is_active w -> <( k, {Observed s} |= EF psi )> ->
    <( {log s;; k}, w |= EF psi )>.
  Proof. intros; apply eu_log; auto; apply ticl_now; auto with ticl. Qed.

  Lemma ag_log {X S} : forall (s : S) (k : ctreeW S B X) w (phi : ticll (writerE S)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi )> ->
    <( k, {Observed s} |=L AG phi )> ->
    <( {log s;; k}, w |=L AG phi )>.
  Proof.
    intros * Hw Hp Hp' Hk.
    apply ag_log_ask_iff; auto; split; auto.
    apply ag_log_rcv_iff; split; auto.
  Qed.

  Lemma eg_log {X S} : forall (s : S) (k : ctreeW S B X) w (phi : ticll (writerE S)),
    is_active w ->
    <( {log s;; k}, w |=L phi )> ->
    <( {log s;; k}, {Wait s} |=L phi )> ->
    <( k, {Observed s} |=L EG phi )> ->
    <( {log s;; k}, w |=L EG phi )>.
  Proof.
    intros * Hw Hp Hp' Hk.
    apply eg_log_ask_iff; auto; split; auto.
    apply eg_log_rcv_iff; split; auto.
  Qed.
End LogLemmas.
