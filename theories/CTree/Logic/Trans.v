From Stdlib Require Import
  Basics
  Classes.SetoidClass
  Classes.RelationPairs.

From TICL Require Import
  CTree.Core
  CTree.Events.Writer
  Logic.Kripke
  Logic.Setoid.

Generalizable All Variables.

Import CTree CTreeNotations.
Local Open Scope ctree_scope.

(** * Kripke transition system *)
(** This section defines the Kripke transition system for ctrees, on top of the
    labelled transition system [trans] of the [ctrees] library, whose labels are
    [τ], [ask e] (question [e] asked), [rcv e v] (answer [v] received) and [val x].

    A labelled transition becomes a world transition ([wstep]):
    - [τ] keeps the world (visible step, [Step]/[BrS]);
    - [ask e] moves an active world to the passive world [Pas e];
    - [rcv e v] moves [Pas e] to the active world [Act e v];
    - [val x] finishes the computation: [Live o] becomes [Done o x].
    Delayed branches [Br c k] and [Guard] are crawled through by [trans], so they are not steps.

    Kripke states stay [ctree]s: while passive, the tree is the [Vis] node that asked.

    Intuitively, [ktrans] is the small-step semantics of ctrees, independent of the event type [E].
    We then use [ktrans] in [Semantics.v] to define the typed semantic entailment relations [|=L] and [|=R] for Ticl formulas.
*)
Section CTreeTrans.
  Context {E B: Type -> Type}.

  (** How a label moves the world. The only place worlds are stepped. *)
  Variant wstep {X}: label E X -> World E -> World E -> Prop :=
  | WstepTau w: not_done w -> wstep τ w w
  | WstepAsk {Y} (e: E Y) w: is_active w -> wstep (ask e) w (Pas e)
  | WstepRcv {Y} (e: E Y) (v: Y): wstep (rcv e v) (Pas e) (Act e v)
  | WstepVal (x: X) w wd: done_of x w wd -> wstep (val x) w wd.
  Hint Constructors wstep: ticl.

  (** Library states a configuration [(t, w)] stands for: the tree itself, and in a
      passive world also the passive state it reaches by asking the pending event. *)
  Variant kstate {X} (t: ctree E B X): World E -> CTree.Eq.Main.Trans.S E B X -> Prop :=
  | KstateActive w: kstate t w (Active t)
  | KstatePassive {Y} (e: E Y) k:
    trans (ask e) t (Passive e k) -> kstate t (Pas e) (Passive e k).
  Hint Constructors kstate: ticl.

  (** The tree that represents a library state. *)
  Variant ktree {X}: CTree.Eq.Main.Trans.S E B X -> ctree E B X -> Prop :=
  | KtreeActive t t': t' ≅ t -> ktree (Active t) t'
  | KtreePassive {Y} (e: E Y) k t': t' ≅ Vis e k -> ktree (Passive e k) t'.
  Hint Constructors ktree: ticl.

  (*| Kripke transition system |*)
  Definition ktrans_ {X} (t: ctree E B X) (w: World E) (t': ctree E B X) (w': World E): Prop :=
    exists (l: label E X) (s s': CTree.Eq.Main.Trans.S E B X),
      kstate t w s /\ trans l s s' /\ ktree s' t' /\ wstep l w w'.

  Lemma wstep_not_done {X}: forall (l: label E X) w w',
      wstep l w w' -> not_done w.
  Proof.
    intros * H; destruct H as [? Hd | ? ? ? Ha | | ? ? ? Hd]; auto with ticl;
      try destruct Hd; constructor.
  Qed.

  (** [ktrans] is a Kripke transition system for ctrees. *)
  Global Program Instance ctree_kripke: Kripke ctree E B | 1 := {
      ktrans X := @ktrans_ X
    }.
  Next Obligation.
    destruct H as (l & s & s' & _ & _ & _ & Hw); eapply wstep_not_done, Hw.
  Defined.
  Hint Unfold ktrans: ticl.
  Arguments ktrans /.

  (* This hint tells Rocq that when trying to resolve an instance of
  Kripke ?A ?B ?C, it should first try to unify the first parameter with
  ctree. The priority 0 ensures this hint is tried before other
  resolution strategies. *)
  Hint Extern 0 (Kripke ?A ?B ?C) =>
         first [ is_evar A; exact ctree
               | fail ] : typeclass_instances.

  Local Open Scope ticl_scope.

  (** Introduction rules, one per label. *)
  Lemma ktrans_tau {X}: forall (t t': ctree E B X) w,
      not_done w -> trans τ t t' -> |t, w| ↦ |t', w|.
  Proof.
    intros * Hd TR; exists τ, (Active t), (Active t'); split4; auto with ticl.
  Qed.

  Lemma ktrans_ask {X Y}: forall (e: E Y) (k: Y -> ctree E B X) (t t': ctree E B X) w,
      is_active w -> trans (ask e) t (Passive e k) -> t' ≅ Vis e k -> |t, w| ↦ |t', Pas e|.
  Proof.
    intros * Ha TR Heq; exists (ask e), (Active t), (Passive e k); split4; auto with ticl.
  Qed.

  Lemma ktrans_rcv {X Y}: forall (e: E Y) (k: Y -> ctree E B X) (v: Y) (t t': ctree E B X),
      trans (ask e) t (Passive e k) -> t' ≅ k v -> |t, Pas e| ↦ |t', Act e v|.
  Proof.
    intros * TR Heq; exists (rcv e v), (Passive e k), (Active (k v)); split4; auto with ticl.
  Qed.

  Lemma ktrans_val {X}: forall (x: X) (t t': ctree E B X) w wd,
      done_of x w wd -> trans (val x) t t' -> |t, w| ↦ |t', wd|.
  Proof.
    intros * Hd TR; exists (val x), (Active t), (Active t'); split4; auto with ticl.
  Qed.
  Hint Resolve ktrans_tau ktrans_ask ktrans_rcv ktrans_val: ticl.

  (** Inversion: one case per label. *)
  Lemma ktrans_inv {X}: forall (t t': ctree E B X) w w',
      |t, w| ↦ |t', w'| ->
        (not_done w /\ w' = w /\ trans τ t t')
        \/ (exists Y (e: E Y) k, is_active w /\ w' = Pas e
                           /\ trans (ask e) t (Passive e k) /\ t' ≅ Vis e k)
        \/ (exists Y (e: E Y) k (v: Y), w = Pas e /\ w' = Act e v
                                   /\ trans (ask e) t (Passive e k) /\ t' ≅ k v)
        \/ (exists (x: X), done_of x w w' /\ trans (val x) t t' /\ t' ≅ Stuck).
  Proof.
    cbn; intros * (l & s & s' & Hs & TR & Ht & Hw).
    destruct Hs as [w | Y0 e0 k0 TRa].
    - destruct l as [| Y e | Y e v | x].
      + dependent destruction Hw.
        pose proof (trans_τ_inv TR) as (u & Hu).
        destruct Ht as [u' t' Heq | Y e k t' Heq]; [|inv Hu].
        left; split3; auto.
        dependent destruction Hu; rewrite Heq; exact TR.
      + dependent destruction Hw.
        pose proof (trans_ask_inv TR) as (g & Hg).
        destruct Ht as [u' t' Heq | Y' e' k t' Heq]; [inv Hg|].
        dependent destruction Hg.
        right; left; exists Y, e, k; split4; auto.
      + exfalso; eapply trans_rcv_active_inv, TR.
      + dependent destruction Hw.
        pose proof (trans_val_inv' TR) as Hu.
        destruct Ht as [u' t' Heq | Y e k t' Heq]; [|inv Hu].
        dependent destruction Hu.
        right; right; right; exists x; split3; auto.
        * rewrite Heq; exact TR.
        * now rewrite Heq, EQ.
    - apply trans_passive_inv' in TR as (v & Hu & ->).
      dependent destruction Hw.
      destruct Ht as [u' t' Heq | Y e k t' Heq]; [|inv Hu].
      dependent destruction Hu.
      right; right; left; exists Y0, e0, k0, v; split4; auto.
      now rewrite Heq, EQ.
  Qed.

  (** Any relation of [trans] steps transports [ktrans] steps. *)
  Lemma ktrans_trans_impl {X}: forall (t u: ctree E B X),
      (forall l s', trans l t s' -> trans l u s') ->
      forall t' w w', |t, w| ↦ |t', w'| -> |u, w| ↦ |t', w'|.
  Proof.
    intros * Htr * TR.
    apply ktrans_inv in TR as
        [(Hd & -> & TR) | [(Y & e & k & Ha & -> & TR & Heq)
                         | [(Y & e & k & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]];
      eauto with ticl.
  Qed.

  (** [ktrans] preserves equality [equ eq]*)
  Global Instance ktrans_equ_proper{X}:
    Proper (equ eq ==> eq ==> equ eq ==> eq ==> iff) (ktrans (X:=X)).
  Proof.
    assert (H: forall (t u t' u': ctree E B X) w w',
               t ≅ u -> t' ≅ u' -> |t, w| ↦ |t', w'| -> |u, w| ↦ |u', w'|).
    { intros * Ht Ht' TR.
      apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Y & e & k & Ha & -> & TR & Heq)
                           | [(Y & e & k & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]].
      - apply ktrans_tau; auto; now rewrite <- Ht, <- Ht'.
      - apply ktrans_ask with k; [auto | now rewrite <- Ht | now rewrite <- Ht'].
      - apply ktrans_rcv with k; [now rewrite <- Ht | now rewrite <- Ht'].
      - eapply ktrans_val; eauto; now rewrite <- Ht, <- Ht'. }
    unfold Proper, respectful; intros t t' Ht w ? <- u u' Hu w' ? <-.
    split; apply H; auto; now symmetry.
  Qed.

  (** [equ eq] is a Kripke setoid for [ktrans]. *)
  Global Instance KripkeSetoidEqu {X}:
    @KripkeSetoid ctree E B ctree_kripke X (equ eq) _.
  Proof.
    repeat red; intros.
    exists s'; split; auto.
    now rewrite <- H.
  Qed.

  (** A strongly bisimilar tree answers every [trans] step with the same label. *)
  Lemma sbisim_trans {X}: forall (s t: ctree E B X) l s',
      s ≃ t -> trans l s s' ->
      exists u', trans l t u' /\ sbisim Leq s' u'.
  Proof.
    intros * Hsb TR.
    unfold sbisimT in Hsb; step in Hsb; destruct Hsb as [Hf _]; cbn in Hf.
    destruct (Hf _ _ TR) as (l' & u' & TR' & Hs & HL).
    apply Leq_eq in HL; subst l'; eauto.
  Qed.

  (** A strongly bisimilar tree asks the same question, with bisimilar continuations. *)
  Lemma sbisim_trans_ask {X Y}: forall (s t: ctree E B X) (e: E Y) k,
      s ≃ t -> trans (ask e) s (Passive e k) ->
      exists g, trans (ask e) t (Passive e g) /\ forall v, k v ≃ g v.
  Proof.
    intros * Hsb TR.
    apply (sbisim_trans _ _ _ _ Hsb) in TR as (u' & TR & Hs).
    pose proof (trans_ask_inv TR) as (g & Hg).
    exists g; split.
    - now rewrite Hg in TR.
    - rewrite Hg in Hs; exact (sbisim_passive_inv_eq Hs).
  Qed.

  (** [sbisim] is a Kripke setoid for [ktrans]: a strongly bisimilar tree
      can match every world transition up to [sbisim]. *)
  Global Instance KripkeSetoidSBisim {X}:
    @KripkeSetoid ctree E B ctree_kripke X (sbisimT Leq) _.
  Proof.
    repeat red; intros t s s' w w' Hsb TR.
    apply ktrans_inv in TR as
        [(Hd & -> & TR) | [(Y & e & k & Ha & -> & TR & Heq)
                         | [(Y & e & k & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]].
    - apply (sbisim_trans _ _ _ _ Hsb) in TR as (u' & TR & Hs).
      pose proof (trans_τ_inv TR) as (u & Hu).
      exists u; split.
      + apply ktrans_tau; auto; now rewrite <- Hu.
      + unfold sbisimT; now rewrite <- Hu.
    - apply (sbisim_trans_ask _ _ _ _ Hsb) in TR as (g & TR & Hk).
      exists (Vis e g); split.
      + eapply ktrans_ask; eauto; reflexivity.
      + rewrite Heq; now apply sbisim_vis_eq.
    - apply (sbisim_trans_ask _ _ _ _ Hsb) in TR as (g & TR & Hk).
      exists (g v); split.
      + eapply ktrans_rcv; eauto; reflexivity.
      + rewrite Heq; apply Hk.
    - apply (sbisim_trans _ _ _ _ Hsb) in TR as (u' & TR & Hs).
      pose proof (trans_val_inv' TR) as Hu.
      exists Stuck; split.
      + eapply ktrans_val; eauto; now rewrite <- Hu.
      + now rewrite Heq.
  Qed.

  Hint Extern 0 (KripkeSetoid ?A ?B ?C) =>
         first [ is_evar A; exact ctree
               | fail ] : typeclass_instances.

  (** [ktrans] can ignore any finite number of [Guard] nodes on the left-hand side. *)
  Lemma ktrans_guard{X}: forall (t t': ctree E B X) w w',
      |Guard t, w| ↦ |t', w'| <-> |t, w| ↦ |t', w'|.
  Proof.
    split; apply ktrans_trans_impl; intros.
    - now apply trans_guard_inv.
    - now apply trans_guard.
  Qed.
  Hint Resolve ktrans_guard: ticl.

  (** Delayed branches [Br c k] are crawled through: [Br c k] steps iff one of
      its branches steps. This matches the [ctrees] LTS, where only [Step]
      (and hence [BrS]) is a visible [τ] step. *)
  Lemma ktrans_br {X Y}: forall (c: B Y) (t: ctree E B X) (k: Y -> ctree E B X) w w',
      |Br c k, w| ↦ |t, w'| <-> (exists (i: Y), |k i, w| ↦ |t, w'|).
  Proof.
    split; intro TR.
    - apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Z & e & g & Ha & -> & TR & Heq)
                           | [(Z & e & g & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]];
        apply trans_br_inv in TR as (i & TR); exists i; eauto with ticl.
    - destruct TR as (i & TR); revert TR; apply ktrans_trans_impl; intros.
      eapply trans_br; eauto.
  Qed.
  Hint Resolve ktrans_br: ticl.

  (** [Step t] is a single [τ] step. *)
  Lemma ktrans_step {X}: forall (t t': ctree E B X) w w',
      |Step t, w| ↦ |t', w'| <-> (t' ≅ t /\ w = w' /\ not_done w).
  Proof.
    split; intro TR.
    - apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Y & e & k & Ha & -> & TR & Heq)
                           | [(Y & e & k & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]];
        apply trans_step_inv' in TR as (Hs & Hl); try discriminate.
      split3; auto; dependent destruction Hs; now symmetry.
    - destruct TR as (Heq & <- & Hd).
      apply ktrans_tau; auto.
      rewrite Heq; apply trans_step.
  Qed.
  Hint Resolve ktrans_step: ticl.

  (** [BrS c k] is a single [τ] step choosing a branch. *)
  Lemma ktrans_brS {X Y}: forall (c: B Y) (t: ctree E B X) (k: Y -> ctree E B X) w w',
      |BrS c k, w| ↦ |t, w'| <-> (exists (i: Y), t ≅ k i /\ w = w' /\ not_done w).
  Proof.
    split; intro TR.
    - apply ktrans_br in TR as (i & TR).
      apply ktrans_step in TR as (Heq & <- & Hd); eauto.
    - destruct TR as (i & Heq & <- & Hd).
      apply ktrans_br; exists i.
      apply ktrans_step; auto.
  Qed.
  Hint Resolve ktrans_brS: ticl.

  (** [ktrans] considers [Ret x] as a single step. *)
  Lemma ktrans_done {X}: forall (t: ctree E B X) (o: Obs E) (w': World E) x,
      |Ret x, Live o| ↦ |t, w'| <-> (w' = Done o x /\ t ≅ Stuck).
  Proof.
    split; intro TR.
    - apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Y & e & k & Ha & -> & TR & Heq)
                           | [(Y & e & k & v & Hw & -> & TR & Heq) | (y & Hd & TR & Heq)]]];
        apply trans_ret_inv' in TR as (Hs & Hl); try discriminate.
      apply val_eq_inv in Hl; subst.
      dependent destruction Hd; auto.
    - destruct TR as (-> & Heq).
      eapply ktrans_val; [constructor|].
      rewrite Heq; apply trans_ret.
  Qed.
  Hint Resolve ktrans_done: ticl.

  (** [Vis e k] asks [e] from an active world: the tree stays put, the world turns passive. *)
  Lemma ktrans_vis_ask {X Y}: forall (t: ctree E B X) (w w': World E) (e: E Y) (k: Y -> ctree E B X),
      is_active w -> (|Vis e k, w| ↦ |t, w'| <-> (w' = Pas e /\ t ≅ Vis e k)).
  Proof.
    intros * Ha; split; intro TR.
    - apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Z & e' & k' & Ha' & -> & TR & Heq)
                           | [(Z & e' & k' & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]];
        try (inv Ha; fail);
        apply trans_vis_inv' in TR as (Hs & Hl); try discriminate.
      dependent destruction Hs; split; auto.
      rewrite Heq; now apply vis_equ_node.
    - destruct TR as (-> & Heq).
      eapply ktrans_ask; eauto; apply trans_ask.
  Qed.
  Hint Resolve ktrans_vis_ask: ticl.

  (** In the passive world [Pas e], [Vis e k] receives an answer [v] and continues as [k v]. *)
  Lemma ktrans_vis_rcv {X Y}: forall (t: ctree E B X) (w': World E) (e: E Y) (k: Y -> ctree E B X),
      |Vis e k, Pas e| ↦ |t, w'| <-> (exists (v: Y), w' = Act e v /\ t ≅ k v).
  Proof.
    split; intro TR.
    - apply ktrans_inv in TR as
          [(Hd & -> & TR) | [(Z & e' & k' & Ha & -> & TR & Heq)
                           | [(Z & e' & k' & v & Hw & -> & TR & Heq) | (x & Hd & TR & Heq)]]];
        try (inv Ha; fail);
        apply trans_vis_inv' in TR as (Hs & Hl); try discriminate.
      dependent destruction Hs; exists v; split; auto.
      now rewrite Heq.
    - destruct TR as (v & -> & Heq).
      eapply ktrans_rcv; eauto; apply trans_ask.
  Qed.
  Hint Resolve ktrans_vis_rcv: ticl.

  (** [ktrans] cannot step from an observation to a pure state. *)
  Lemma ktrans_pure_pred{X}: forall (t t': ctree E B X) w,
      |t, w| ↦ |t', Pure| -> w = Pure.
  Proof.
    intros * TR.
    apply ktrans_inv in TR as
        [(Hd & Hw & TR) | [(Y & e & k & Ha & Hw & TR & Heq)
                         | [(Y & e & k & v & -> & Hw & TR & Heq) | (x & Hd & TR & Heq)]]];
      try discriminate; auto; inv Hd.
  Qed.
  Hint Resolve ktrans_pure_pred: ticl.

  (** [ktrans] cannot step from a stuck state. *)
  Lemma ktrans_stuck{X}: forall (t: ctree E B X) w w',
      ~ |Stuck, w| ↦ |t, w'|.
  Proof.
    intros * TR.
    apply ktrans_inv in TR as
        [(Hd & Hw & TR) | [(Y & e & k & Ha & Hw & TR & Heq)
                         | [(Y & e & k & v & Hw & Hw' & TR & Heq) | (x & Hd & TR & Heq)]]];
      eapply trans_stuck_inv; eauto.
  Qed.
  Hint Resolve ktrans_stuck: ticl.

  (** [ktrans] cannot step from a done world [w]. *)
  Lemma done_not_ktrans{X}: forall (t: ctree E B X) w,
      is_done X w ->
      ~ (exists t' w', |t, w| ↦ |t', w'|).
  Proof.
    intros * Hret (t' & w' & TR).
    apply ktrans_not_done in TR; inv Hret; inv TR.
  Qed.
  Hint Resolve done_not_ktrans: ticl.

  (** [ktrans] cannot step from a done state. *)
  Lemma ktrans_done_inv{X}: forall (t t': ctree E B X) (o: Obs E) (x: X) w,
      ~ |t, Done o x| ↦ |t', w|.
  Proof.
    intros * TR; apply ktrans_not_done in TR; inv TR.
  Qed.
  Hint Resolve ktrans_done_inv: ticl.

  Lemma ktrans_to_done_inv{X}: forall (t t': ctree E B X) w (o: Obs E) (x: X),
      |t, w| ↦ |t', Done o x| ->
      t' ≅ Stuck /\ w = Live o.
  Proof.
    intros * TR.
    apply ktrans_inv in TR as
        [(Hd & Hw & TR) | [(Y & e & k & Ha & Hw & TR & Heq)
                         | [(Y & e & k & v & Hw & Hw' & TR & Heq) | (y & Hd & TR & Heq)]]];
      try discriminate.
    - subst; inv Hd.
    - dependent destruction Hd; auto.
  Qed.
  Hint Resolve ktrans_to_done_inv: ticl.

  (** Any [ktrans] to a [done] world returns the value through [val]. *)
  Lemma ktrans_done_eq_inv{X}: forall (t t': ctree E B X) w (x: X) w',
      |t, w| ↦ |t', w'| ->
      done_eq x w' ->
      trans (val x) t Stuck /\ not_done w /\ done_of x w w'.
  Proof.
    intros * TR Hd; destruct Hd as [o x' <-].
    apply ktrans_inv in TR as
        [(Hd & Hw & TR) | [(Y & e & k & Ha & Hw & TR & Heq)
                         | [(Y & e & k & v & Hw & Hw' & TR & Heq) | (y & Hd & TR & Heq)]]];
      try discriminate.
    - subst; inv Hd.
    - dependent destruction Hd; split3; auto with ticl.
      now rewrite <- Heq.
  Qed.

  (** Left [ktrans] and [bind] lemma, if [t] steps to [t'], then [x <- t ;; k x] steps to [x <- t' ;; k x]. *)
  Lemma ktrans_bind_l{X Y}: forall (t t': ctree E B Y) (k: Y -> ctree E B X) w w',
      |t, w| ↦ |t', w'| ->
      not_done w' ->
      |x <- t ;; k x, w| ↦ |x <- t' ;; k x, w'|.
  Proof.
    intros * TR Hd'.
    apply ktrans_inv in TR as
        [(Hd & -> & TR) | [(Z & e & g & Ha & -> & TR & Heq)
                         | [(Z & e & g & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]].
    - apply ktrans_tau; auto; now apply trans_bind_l_τ.
    - eapply ktrans_ask; eauto.
      + exact (trans_bind_l_ask k TR).
      + rewrite Heq, bind_vis; reflexivity.
    - eapply ktrans_rcv.
      + exact (trans_bind_l_ask k TR).
      + now rewrite Heq.
    - inv Hd; inv Hd'.
  Qed.

  (** Right [ktrans] and [bind] lemma, if [t] returns [y] and [k y] steps, then [x <- t ;; k x] steps. *)
  Lemma ktrans_bind_r{X Y}: forall (t: ctree E B Y) (k: Y -> ctree E B X) (u: ctree E B X) (y: Y) w w_ w',
      |t, w| ↦ |Stuck, w_| ->
      done_eq y w_ ->
      |k y, w| ↦ |u, w'| ->
      |x <- t ;; k x, w| ↦ |u, w'|.
  Proof.
    intros * TRt Hd TRk.
    apply (ktrans_done_eq_inv _ _ _ y) in TRt as (TRv & _ & _); auto.
    revert TRk; apply ktrans_trans_impl; intros.
    eapply trans_bind_r; eauto.
  Qed.

  Lemma ktrans_bind_inv: forall {X Y} (w w': World E)
                           (t: ctree E B X) (u: ctree E B Y) (k: X -> ctree E B Y),
      |x <- t ;; k x, w| ↦ |u, w'| ->
      (exists t', |t, w| ↦ |t', w'|
             /\ not_done w'
             /\ u ≅ x <- t' ;; k x) \/
        (* [t] returns [x], [t>>=k] steps if [k x] steps *)
        (exists y w_, |t, w| ↦ |Stuck, w_|
                 /\ done_eq y w_
                 /\ |k y, w| ↦ |u, w'|).
  Proof.
    intros X Y w w' t u k TR.
    (* every live world has a return transition *)
    assert (Hret: forall (x: X), not_done w -> trans (val x) t Stuck ->
                            |t, w| ↦ |Stuck, Done (match w with Live o => o | Done o _ => o end) x|
                            /\ done_eq x (Done (match w with Live o => o | Done o _ => o end) x)).
    { intros x Hd TRv; destruct Hd as [o]; split; [eapply ktrans_val; eauto with ticl | constructor; reflexivity]. }
    apply ktrans_inv in TR as
        [(Hd & -> & TR) | [(Z & e & g & Ha & -> & TR & Heq)
                         | [(Z & e & g & v & -> & -> & TR & Heq) | (x & Hd & TR & Heq)]]].
    - apply trans_bind_inv in TR as
          [(_ & t' & TR & Hu) | [(Z & e & Hl & _) | (x & TRv & TRk)]]; try discriminate.
      + left; exists t'; split3; auto with ticl.
        dependent destruction Hu; now symmetry.
      + right; destruct (Hret x Hd TRv); do 2 eexists; split3; eauto with ticl.
    - apply trans_bind_inv in TR as
          [(Hl & _) | [(Z' & e' & Hl & g' & TR & Hu) | (x & TRv & TRk)]]; try discriminate.
      + dependent destruction Hl; dependent destruction Hu.
        left; exists (Vis e' g'); split3; auto with ticl.
        * eapply ktrans_ask; eauto; reflexivity.
        * rewrite Heq, bind_vis; apply vis_equ_node; intro; now symmetry.
      + right; destruct (Hret x (is_active_not_done _ Ha) TRv); do 2 eexists; split3; eauto with ticl.
    - apply trans_bind_inv in TR as
          [(Hl & _) | [(Z' & e' & Hl & g' & TR & Hu) | (x & TRv & TRk)]]; try discriminate.
      + dependent destruction Hl; dependent destruction Hu.
        left; exists (g' v); split3; auto with ticl.
        * eapply ktrans_rcv; eauto; reflexivity.
        * rewrite Heq; now symmetry.
      + right; destruct (Hret x ltac:(constructor) TRv); do 2 eexists; split3; eauto with ticl.
    - apply trans_bind_inv in TR as
          [(Hl & _) | [(Z & e & Hl & _) | (y & TRv & TRk)]]; try discriminate.
      right; destruct Hd as [o]; exists y, (Done o y); split3; eauto with ticl.
  Qed.
  Hint Resolve ktrans_bind_inv: ticl.

End CTreeTrans.

#[global] Hint Constructors
  wstep kstate ktree not_done done_with act_with pas_with is_active: ticl.

#[global] Hint Resolve
  ktrans_tau ktrans_ask ktrans_rcv ktrans_val
  ktrans_stuck ktrans_br ktrans_brS ktrans_step ktrans_vis_ask ktrans_vis_rcv ktrans_done
  ktrans_done_inv can_step_not_done
  ktrans_not_done ktrans_bind_inv
  ktrans_to_done_inv
  ktrans_guard ktrans_pure_pred: ticl.

(** * Inversion lemmas for [ktrans] and [bind] *)
(** Inversion lemma for [ktrans] and [bind] with [Ret x].
    Any tree strongly bisimilar to [Ret x], for example [Guard ... Guard (Ret x)],
    behaves like a return in the context of [ktrans] and [bind].
  *)
Local Open Scope ticl_scope.
Local Typeclasses Opaque sbisim.
Local Typeclasses Opaque equ.
Lemma ktrans_sbisim_ret {E B X Y}:
  forall (t : ctree E B X) (k: X -> ctree E B Y) t' x w w',
  t ≃ (Ret x : ctree E B X) ->
  |x <- t;; k x, w| ↦ |t', w'| ->
  |k x, w| ↦ |t', w'|.
Proof.
  intros * Hsb TR.
  (* [t] only ever steps by returning [x] *)
  assert (Hl: forall l s, trans l t s -> l = val x).
  { intros * TRt; apply (sbisim_trans _ _ _ _ Hsb) in TRt as (u & TRt & _).
    now apply trans_ret_inv' in TRt as (_ & ->). }
  apply ktrans_bind_inv in TR as [(t2 & TR2 & Hd & Eq2) | (y & w_ & TRr & Hd & TRk)].
  - exfalso.
    apply ktrans_inv in TR2 as
        [(_ & _ & TR) | [(Z & e & g & _ & _ & TR & _)
                       | [(Z & e & g & v & _ & _ & TR & _) | (y & Hdo & _ & _)]]].
    + apply Hl in TR; discriminate.
    + apply Hl in TR; discriminate.
    + apply Hl in TR; discriminate.
    + inv Hdo; inv Hd.
  - apply (ktrans_done_eq_inv _ _ _ y) in TRr as (TRv & _ & _); auto.
    apply Hl, val_eq_inv in TRv; now subst.
Qed.
