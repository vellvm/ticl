From Stdlib Require Import
  Basics
  Init.Wf.
From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  CTree.Logic.Trans
  CTree.Interp.State.Mod
  CTree.Events.Writer
  Logic.Core
  Logic.Kripke.

Generalizable All Variables.

Import CTreeNotations TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.

(** * The [can_step] relation lemmas *)
(** Relation [can_step] ensures that an always [AG, AU, AN] formula is not trivially satisfied by a stuck ctree. 
    It ensures at least one step is possible from any state to take a universally quantified step. *)
Section CanStepCtrees.
  Context {E B: Type -> Type}.

  Global Add Parametric Morphism{X}: (can_step (M:=ctree) (E:=E) (B:=B) (X:=X))
         with signature (@equ E B X X eq ==> eq ==> iff)
           as proper_ctree_can_step.
  Proof.
    intros t w Ht w'. 
    unfold can_step.
    setoid_rewrite Ht.
    reflexivity.
  Qed.

  (** A delayed (hidden) branch can step iff one of its branches can. *)
  Lemma can_step_br{X Y}: forall (c: B Y) (k: Y -> ctree E B X) w,
      can_step (Br c k) w <-> exists y, can_step (k y) w.
  Proof.
    split; intros.
    - destruct H as (t' & w' & TR).
      apply ktrans_br in TR as (y & TR).
      exists y, t', w'; auto.
    - destruct H as (y & t' & w' & TR).
      exists t', w'.
      apply ktrans_br; exists y; auto.
  Qed.
  Hint Resolve can_step_br: ticl.

  (** A visible branch can always step, if world [w] is not done. *)
  Lemma can_step_brS{X Y}: forall (c: B Y) (k: Y -> ctree E B X) (y: Y) w,
      can_step (BrS c k) w <-> not_done w.
  Proof.
    split; intros.
    - destruct H as (t' & w' & TR).
      eapply ktrans_not_done; eauto.
    - exists (k y), w.
      apply ktrans_brS; exists y; auto.
  Qed.
  Hint Resolve can_step_brS: ticl.

  (** A visible step can always step, if world [w] is not done. *)
  Lemma can_step_step{X}: forall (t: ctree E B X) w,
      can_step (Step t) w <-> not_done w.
  Proof.
    split; intros.
    - destruct H as (t' & w' & TR).
      eapply ktrans_not_done; eauto.
    - exists t, w.
      apply ktrans_step; auto.
  Qed.
  Hint Resolve can_step_step: ticl.
  
  (** A guard can always step, if the guarded tree can step. *)
  Lemma can_step_guard{X}: forall (t: ctree E B X) w,
      can_step (Guard t) w <-> can_step t w.
  Proof.
    split; intros.
    - destruct H as (t' & w' & TR).
      rewrite ktrans_guard in TR.
      now (exists t', w').
    - destruct H as (t' & w' & TR).
      apply ktrans_guard in TR.
      now (exists t', w').
  Qed.
  Hint Resolve can_step_guard: ticl.
  
  (** A visible event can always ask its question, if world [w] is active. *)
  Lemma can_step_vis_ask{X Y}: forall (e: E Y) (k: Y -> ctree E B X) w,
      is_active w ->
      can_step (Vis e k) w.
  Proof.
    intros; exists (Vis e k), (Pas e).
    apply ktrans_vis_ask; auto.
  Qed.
  Hint Resolve can_step_vis_ask: ticl.

  (** A visible event that asked can always receive an answer. *)
  Lemma can_step_vis_rcv{X Y}: forall (e: E Y) (k: Y -> ctree E B X) (v: Y),
      can_step (Vis e k) (Pas e).
  Proof.
    intros; exists (k v), (Act e v).
    apply ktrans_vis_rcv; exists v; auto.
  Qed.
  Hint Resolve can_step_vis_rcv: ticl.

  (** A return can always step, if world [w] is not done. *)
  Lemma can_step_ret{X}: forall w (x: X),
    not_done w ->
    can_step (Ret x: ctree E B X) w.
  Proof.
    intros; destruct H as [o].
    exists Stuck, (Done o x); apply ktrans_done; auto.
  Qed.
  Hint Resolve can_step_ret: ticl.

  (** A stuck tree cannot step. *)
  Lemma can_step_stuck{X}: forall w,
      ~ (can_step (Stuck: ctree E B X) w).
  Proof.
    intros * (t' & w' & TRcontra).
    now apply ktrans_stuck in TRcontra.
  Qed.
  Hint Resolve can_step_stuck: ticl.

  (** A bind can always step, if the left-hand side can step or the right-hand side can step. *)
  Lemma can_step_bind{X Y}: forall (t: ctree E B Y) (k: Y -> ctree E B X) w,
      can_step (x <- t ;; k x) w <->        
        (exists t' w', |t, w| ↦ |t', w'| /\ not_done w')
        \/ (exists y w', |t, w| ↦ |Stuck, w'|
                   /\ done_eq y w'
                   /\ can_step (k y) w).
  Proof.
    unfold can_step; split.
    - intros (k' & w' & TR).
      apply ktrans_bind_inv in TR
          as [(t' & TR' & Hd & ?) |
               (x & w_ & TRr & ? & TRk)].
      + left; exists t', w'; eauto with ticl.
      + right; exists x, w_; eauto with ticl.
    - intros * [(t' & w' & TR & Hd) |
                 (y & w' & TR & Hd & k_ & w_ & TR_)].
      + exists (x <- t' ;; k x), w'.
        apply ktrans_bind_l; eauto with ticl.
      + exists k_, w_.
        eapply ktrans_bind_r; eauto.
  Qed.
  Hint Resolve can_step_bind: ticl.

  (** A bind can always step, if the left-hand side can step. *)
  Lemma can_step_bind_l{X Y}: forall (t t': ctree E B Y) (k: Y -> ctree E B X) w w',
      |t, w| ↦ |t', w'| ->
      not_done w' ->
      can_step (x <- t ;; k x) w.
  Proof.
    intros.
    eapply can_step_bind.
    left.
    exists t', w'; auto.
  Qed.
  Hint Resolve can_step_bind_l: ticl.

  (** A bind can always step, if the right-hand side can step. *)
  Lemma can_step_bind_r{X Y}: forall (t: ctree E B Y) (k: Y -> ctree E B X) w R,      
      <( t, w |=R AF ret R )> ->
      (forall y w, R y w -> can_step (k y) w) ->
      can_step (x <- t ;; k x) w.
  Proof. 
    intros * Hau Hk.
    apply can_step_bind.
    apply ticl_au in Hau.
    induction Hau.
    - apply ticl_ret in H as (x & HR & Hd & (t' & w' & TR') & Hdone).
      specialize (Hdone _ _ TR') as Hdo; destruct Hdo as [o].
      apply ktrans_to_done_inv in TR' as Hinv; destruct Hinv as (Heq & _).
      right; exists x, (Done o x); split3; auto.
      + now rewrite <- Heq.
      + constructor; reflexivity.
    - (* StepA *)
      destruct H as (Hp & (t' & w' & TR') & Htr); clear H0.
      pose proof TR' as TR_.
      apply ktrans_inv in TR_ as
          [(Hd & -> & _) | [(? & ? & ? & _ & -> & _)
                           | [(? & ? & ? & ? & _ & -> & _) | (x & Hdo & _)]]];
        [left; do 2 eexists; split; [exact TR' | auto with ticl] ..|].
      exfalso; destruct Hdo as [o].
      specialize (Htr _ _ TR') as Hs.
      assert (Hnd: not_done (Done o x)) by (eapply (ticl_not_done Y true t' _ (Cu Q_A _ (CRet R))); apply ticl_au; exact Hs); inv Hnd.
  Qed.
  Hint Resolve can_step_bind_r: ticl.

  (** An iteration can always step, if its continuation can step. *)
  Lemma can_step_iter{I X}: forall (k: I -> ctree E B (I+X))
                              (i: I) t' w w',
      |k i, w| ↦ |t', w'| ->
      not_done w' ->
      can_step (CTree.iter k i) w.
  Proof.
    intros k i t' w w' TR Hd.
    rewrite unfold_iter.
    apply can_step_bind_l with t' w'; auto.   
  Qed.
  
End CanStepCtrees.

(** ** The [can_step] relation lemmas for [ctree] interpretations *)
Section CanStepInterp.
  Context {E F B: Type -> Type} {S: Type} (h: E ~> stateT S (ctree F B)) (s: S).

  (** A stateful bind can always step, if the left-hand side can step. *)
  Lemma can_step_state_bind_l{X Y}: forall (k: X -> ctree E B Y) (s: S) (t: ctree E B X) t' w w',
      |interp_state h t s, w| ↦ |t', w'| ->
      not_done w' ->
      can_step (interp_state h (x <- t ;; k x) s) w.
  Proof.
    intros k i t t' w w' TR Hd. 
    rewrite interp_state_bind.
    apply can_step_bind_l with t' w'; auto.   
  Qed.

  (** A stateful bind can always step, if the right-hand side can step. *)
  Lemma can_step_state_bind_r{X Y}: forall (k: X -> ctree E B Y) (s s': S) (t: ctree E B X) x w w',
      <( {interp_state h t s}, w |=R AF ret= {(s', x)} w' )> ->
      can_step (interp_state h (k x) s') w' ->
      can_step (interp_state h (x <- t ;; k x) s) w.
  Proof.
    intros.
    rewrite interp_state_bind.
    apply can_step_bind_r with (R:= fun p w => (s', x) = p /\ w' = w); auto.
    intros [] ? (Hp & <-); inv Hp; auto.
  Qed.
  
  (** A stateful iteration can always step, if its continuation can step. *)
  Lemma can_step_state_iter{I X}: forall (k: I -> ctree E B (I+X)) (i: I) t' w w',
      |interp_state h (k i) s, w| ↦ |t', w'| ->
      not_done w' ->
      can_step (interp_state h (CTree.iter k i) s) w.
  Proof.
    intros k i t' w w' TR Hd.
    rewrite interp_state_unfold_iter.
    apply can_step_bind_l with t' w'; auto.   
  Qed.
End CanStepInterp.

(** ** Instrumentation events [log s] can always step, if world [w] is not done. *)
Section CanStepLog.
  Context {S X: Type} {B: Type -> Type}.
  Lemma can_step_log: forall (s: S) (w: World (writerE S)),
      is_active w ->
      can_step (M:=ctree) (B:=B) (log s) w.
  Proof.
    intros.
    unfold log, CTree.trigger.
    apply can_step_vis_ask; auto.
  Qed.
  Lemma can_step_log_bind: forall (s: S) (w: World (writerE S)) (t: ctreeW S B X),
      is_active w ->
      can_step (M:=ctree) (log s ;; t) w.
  Proof.
    intros.
    apply can_step_bind_l with (log s) (Pas (Log s)); auto with ticl.
    unfold log, CTree.trigger.
    apply ktrans_vis_ask; auto.
  Qed.
End CanStepLog.

(** A bind cannot step when its prefix cannot: the residual continuation is
    never reached.  Arbitrary effect, arbitrary result types. *)
Lemma nostep_bind {E B} {X Y}:
  forall (t : ctree E B Y) (k : Y -> ctree E B X) w,
    ~ can_step t w -> ~ can_step (x <- t ;; k x) w.
Proof.
  intros t k w Hns Hs.
  apply can_step_bind in Hs as [(t' & w' & TR & _) | (y & w' & TR & _)].
  - apply Hns; exists t', w'; exact TR.
  - apply Hns; exists Stuck, w'; exact TR.
Qed.

(** * The [ret] atom on ctrees *)
(** [<( t, w |=R ret R )>] says every transition of [t] returns the same value
    [x] with [R x w]. On ctrees this is exactly strong bisimilarity to [Ret x]:
    hidden branches that return different values can satisfy a universal
    terminal postcondition after one step, but not [ret R]. *)
Section CTreeRet.
  Context {E B: Type -> Type} {X: Type}.

  (** In an active world every transition is a Kripke step, so a configuration
      whose steps all return [x] only has [val x] transitions. *)
  Local Lemma trans_done_eq_inv: forall (t: ctree E B X) w (x: X) l s,
      is_active w ->
      (forall t' w', |t, w| ↦ |t', w'| -> done_eq x w') ->
      trans l t s ->
      l = val x /\ Seq s (α Stuck).
  Proof.
    intros * Ha Htr TR.
    destruct (is_active_not_done _ Ha) as [o].
    destruct l as [| Y e | Y e v | y].
    - exfalso; pose proof (trans_τ_inv TR) as (u & Hu); rewrite Hu in TR.
      specialize (Htr u _ (ktrans_tau _ _ _ (NotDone o) TR)); inv Htr.
    - exfalso; pose proof (trans_ask_inv TR) as (g & Hg); rewrite Hg in TR.
      specialize (Htr (Vis e g) (Pas e) ltac:(eapply ktrans_ask; eauto; reflexivity)); inv Htr.
    - exfalso; eapply trans_rcv_active_inv, TR.
    - pose proof (trans_val_inv' TR) as Hs; rewrite Hs in TR.
      specialize (Htr Stuck (Done o y) ltac:(eapply ktrans_val; [constructor | exact TR])).
      dependent destruction Htr; auto.
  Qed.

  (** In an active world, [ret R] is strong bisimilarity to [Ret x]. *)
  Lemma ret_sbisim: forall (t: ctree E B X) w (R: X -> World E -> Prop),
      is_active w ->
      <( t, w |=R ret R )> ->
      exists x, R x w /\ t ≃ (Ret x : ctree E B X).
  Proof.
    intros * Ha H.
    apply ticl_ret in H as (x & HR & Hd & Hs & Htr).
    exists x; split; auto.
    assert (Htr': forall t' w', |t, w| ↦ |t', w'| -> done_eq (E:=E) x w').
    { intros t' w' TR; specialize (Htr t' w' TR).
      unfold done_eq; inversion Htr; now constructor. }
    clear Htr HR R.
    unfold sbisimT; step; split; cbn.
    - (* t simulates Ret x *)
      intros l s TR.
      destruct (trans_done_eq_inv _ _ _ _ _ Ha Htr' TR) as (-> & Heq).
      exists (val x), (α Stuck); split3.
      + apply trans_ret.
      + now rewrite Heq.
      + now constructor.
    - (* Ret x simulates t *)
      intros l u' TR.
      apply trans_ret_inv' in TR as (Hequ & ->).
      destruct Hs as (t' & w' & l & s & s' & Hk & TR & _).
      destruct Hk as [| ? e ? _]; [|inv Ha].
      destruct (trans_done_eq_inv _ _ _ _ _ Ha Htr' TR) as (-> & Heq).
      exists (val x), s'; split3; auto.
      now rewrite Heq, Hequ.
  Qed.

  (** [ret R] in any world: binding a tree that returns [x] steps like the continuation at [x]. *)
  Lemma ret_same_step: forall (t: ctree E B X) w (R: X -> World E -> Prop),
      <( t, w |=R ret R )> ->
      exists x, R x w /\ forall Y (k: X -> ctree E B Y), same_step (x <- t ;; k x) (k x) w.
  Proof.
    intros * H.
    apply ticl_ret in H as (x & HR & Hd & (t0 & w0 & TR0) & Htr).
    exists x; split; auto; intros Y k t' w'; split; intro TR.
    - apply ktrans_bind_inv in TR as [(t1 & TR1 & Hd1 & _) | (y & w_ & TR1 & Hy & TRk)].
      + apply Htr in TR1; destruct TR1; inv Hd1.
      + apply Htr in TR1; destruct TR1; dependent destruction Hy; exact TRk.
    - pose proof (Htr _ _ TR0) as Hdo; destruct Hdo as [o].
      apply ktrans_to_done_inv in TR0 as Hinv; destruct Hinv as (Heq & _).
      rewrite Heq in TR0.
      eapply ktrans_bind_r; [exact TR0 | constructor; reflexivity | exact TR].
  Qed.

  (** [Ret x] itself satisfies [ret R] in every not-done world. *)
  Lemma ret_ret: forall (x: X) w (R: X -> World E -> Prop),
      not_done w ->
      R x w ->
      <( {Ret x : ctree E B X}, w |=R ret R )>.
  Proof.
    intros * Hd HR.
    apply ticl_ret; exists x; split; [exact HR|]; split; [exact Hd|]; split.
    - now apply can_step_ret.
    - intros t' w' TR.
      destruct Hd as [o].
      apply ktrans_done in TR as (-> & _); now constructor.
  Qed.

  (** [ret] is invariant under strong bisimulation; in particular under [Guard]. *)
  Lemma ret_guard: forall (t: ctree E B X) w (R: X -> World E -> Prop),
      <( {Guard t}, w |=R ret R )> <-> <( t, w |=R ret R )>.
  Proof.
    intros; ticl_normalize; now rewrite sbisim_guard.
  Qed.

  (** A hidden branch whose every branch returns exactly [x] returns [x]. *)
  Lemma ret_br: forall {Y} (c: B Y) (k: Y -> ctree E B X) (y: Y) w (x: X) (R: X -> World E -> Prop),
      not_done w ->
      R x w ->
      (forall y, <( {k y}, w |=R ret= x w )>) ->
      <( {Br c k}, w |=R ret R )>.
  Proof.
    intros Y c k y w x R Hd HR Hk.
    apply ticl_ret; exists x; split; [exact HR|]; split; [exact Hd|]; split.
    - apply can_step_br; exists y.
      specialize (Hk y); apply ticl_ret in Hk as (x' & _ & _ & Hs & _).
      exact Hs.
    - intros t' w' TR.
      apply ktrans_br in TR as (y' & TR).
      specialize (Hk y'); apply ticl_ret in Hk as (x' & (-> & _) & _ & _ & Htr).
      exact (Htr t' w' TR).
  Qed.
End CTreeRet.

#[global] Hint Resolve
  can_step_br can_step_brS can_step_step can_step_guard can_step_vis_ask can_step_vis_rcv can_step_ret
  can_step_stuck can_step_bind_l can_step_bind_r can_step_iter
  can_step_state_bind_l can_step_state_bind_r can_step_state_iter
  can_step_log can_step_log_bind: ticl.
