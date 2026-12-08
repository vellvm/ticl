(** * Runner transport and fork-level splitting for CoCSL owned components. *)
From TICL Require Import Lang.CoCSL.Owned CTree.Interp.CSL.Asep.
From Stdlib Require Import FunctionalExtensionality.
From Coinduction Require Import all.
From TICL Require Import Logic.Semantics Logic.Simulation Logic.World Logic.Setoid
  CTree.Logic.Sim CTree.Logic.Trans Utils.Pcm.

Import CTreeNotations TiclNotations Kripke.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope nat_scope.
Local Open Scope pcm_scope.

(** Extensional heap equivalence determines the concrete target return. *)
Lemma owned_result_rel_right_unique :
  forall (r r1 r2 : SSig * unit),
    owned_result_rel r r1 -> owned_result_rel r r2 -> r1 = r2.
Proof.
  intros [[[h al] aux] x] [[[h1 al1] aux1] x1] [[[h2 al2] aux2] x2].
  unfold owned_result_rel, csl_memory; cbn.
  intros (Hx1 & HA1 & [Hh1 Hal1]) (Hx2 & HA2 & [Hh2 Hal2]).
  assert (Hh : h1 = h2).
  { apply functional_extensionality; intro a.
    now rewrite <- (Hh1 a), <- (Hh2 a). }
  assert (Hal : al1 = al2).
  { apply functional_extensionality; intro a.
    now rewrite <- (Hal1 a), <- (Hal2 a). }
  subst; reflexivity.
Qed.

(** Canonical execution transports arbitrary formulas between related worlds;
    native return predicates retain the full [owned_result_rel] contract. *)
Theorem owned_ticl_transport c {b : bool}
    (p : ticl_at (writerE (CSLObs (nat * nat))) (SSig * unit) b) w w' :
  erasable c -> simW event_eq owned_result_rel w w' ->
  entails (SSig * unit) b p (owned_interp c) w ->
  entails (SSig * unit) b (framer (SSig * unit) b event_eq owned_result_rel p)
    (interp_schedule_nd sh (tp_size (oc_pool c))
      (tp_threads (oc_pool c)) (tp_focus (oc_pool c)) (joined_state c)) w'.
Proof.
  intros He HW Hp; eapply (ticl_csim b event_eq owned_result_rel p).
  - destruct b; [split; [apply event_eq_right_unique | apply owned_result_rel_right_unique] | exact I].
  - assert (HR : forall t : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit),
        csim event_eq owned_result_rel t t).
    { unfold csim; coinduction R IH; intro t; split.
      - intros l u HT; exists l, u; split; [exact HT|split; [|apply IH]].
        destruct l as [|Y e v|Y v].
        + apply SimLTau.
        + apply SimLObs; reflexivity.
        + pose proof (trans_val_invT HT) as HY; subst Y.
          apply SimLVal; destruct v as [s x]; unfold owned_result_rel;
            repeat split; reflexivity.
      - intros _ l u HT; exists l, u; split; [exact HT|split; [|apply IH]].
        destruct l as [|Y e v|Y v].
        + apply SimLTau.
        + apply SimLObs; reflexivity.
        + pose proof (trans_val_invT HT) as HY; subst Y.
          apply SimLVal; destruct v as [s x]; unfold owned_result_rel;
            repeat split; reflexivity. }
    apply HR.
  - exact HW.
  - exact Hp.
Qed.

Section ForkTiclBridges.
  Context (child : CProg unit) (k : unit -> CProg unit)
    (h h' : ManagedHeap) (ctx : Ctx.Ctx) (base : nat).
  Let c0 := init_owned child (k tt) h h' ctx base.
  Let rawFork := run_nd (CBind (CFork child) k) (h ⊎ h', (ctx, base)).
  Let rawChild := owned_interp (init_local Child child h ctx base false).
  Let rawParent := owned_interp (init_local Parent (k tt) h' ctx base true).

  Theorem fork_ticl {b : bool}
      (p : ticl_at (writerE (CSLObs (nat * nat))) (SSig * unit) b) w :
    entails (SSig * unit) b p (owned_interp c0) w <->
    entails (SSig * unit) b p rawFork w.
  Proof.
    unfold c0, rawFork; rewrite owned_fork_runner; reflexivity.
  Qed.

  (** The configuration right after the outer fork, with fresh worlds. *)
  Definition fork_state : AsepState :=
    {| as_cfg := c0; as_global := Pure; as_local := fun _ => Pure |}.

  Lemma fork_state_ok : admissible child (k tt) h h' ctx base -> asep_state_ok fork_state.
  Proof.
    intro Ha; split; [exact (admissible_erasable _ _ _ _ _ _ Ha)|].
    split; [constructor|intro; constructor].
  Qed.

  Local Lemma fork_child_equ : owned_interp (project Child c0) ~ rawChild.
  Proof. apply owned_interp_equ, project_init_child. Qed.

  Local Lemma fork_parent_equ : owned_interp (project Parent c0) ~ rawParent.
  Proof. apply owned_interp_equ, project_init_parent. Qed.

  Local Lemma fork_split_of (G LC LP : AsepPred) :
    asep_pred_ok G -> asep_pred_ok LC -> asep_pred_ok LP ->
    (G (owned_interp c0) Pure ->
       LC (owned_interp (project Child c0)) Pure /\ LP (owned_interp (project Parent c0)) Pure) ->
    G rawFork Pure -> LC rawChild Pure /\ LP rawParent Pure.
  Proof.
    intros HG HC HP Hsplit H.
    destruct Hsplit as [HC' HP'].
    - apply (asep_pred_transport _ HG rawFork); [symmetry; apply owned_fork_runner|exact H].
    - split; [exact (asep_pred_transport _ HC _ _ _ fork_child_equ HC')
             |exact (asep_pred_transport _ HP _ _ _ fork_parent_equ HP')].
  Qed.

  Local Lemma fork_live_of (i : side) (raw : AsepTree) :
    owned_interp (project i c0) ~ raw ->
    (exists u v, ktrans raw Pure u v /\ not_done v) ->
    exists u v, ktrans (owned_interp (project i (as_cfg fork_state))) (as_local fork_state i) u v /\
      not_done v.
  Proof.
    intros E (u & v & Hu & Hv).
    destruct (ktrans_semiproper _ _ _ _ _ (symmetry E) Hu) as (u' & Hu' & _).
    exists u', v; split; [exact Hu'|exact Hv].
  Qed.

  Theorem fork_auc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP :
    admissible child (k tt) h h' ctx base -> asep_closed I -> I fork_state ->
    asep_pred_ok G1 -> asep_pred_ok G2 ->
    asep_pred_ok PC -> asep_pred_ok QC -> asep_pred_ok PP -> asep_pred_ok QP ->
    asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
    asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
    auc G1 G2 rawFork Pure -> auc PC QC rawChild Pure /\ auc PP QP rawParent Pure.
  Proof.
    intros Ha HI HI0 HG1 HG2 HPC HQC HPP HQP E1C E2C E1P E2P.
    apply fork_split_of;
      [apply asep_pred_ok_auc; assumption|apply asep_pred_ok_auc; assumption
      |apply asep_pred_ok_auc; assumption|].
    exact (asep_auc_split I G1 G2 PC QC PP QP fork_state HI HG1 HG2 HPC HQC HPP HQP
      E1C E2C E1P E2P (fork_state_ok Ha) HI0).
  Qed.

  Theorem fork_euc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP :
    admissible child (k tt) h h' ctx base -> asep_closed I -> I fork_state ->
    asep_pred_ok G1 -> asep_pred_ok G2 ->
    asep_pred_ok PC -> asep_pred_ok QC -> asep_pred_ok PP -> asep_pred_ok QP ->
    asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
    asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
    euc G1 G2 rawFork Pure -> euc PC QC rawChild Pure /\ euc PP QP rawParent Pure.
  Proof.
    intros Ha HI HI0 HG1 HG2 HPC HQC HPP HQP E1C E2C E1P E2P.
    apply fork_split_of;
      [apply asep_pred_ok_euc; assumption|apply asep_pred_ok_euc; assumption
      |apply asep_pred_ok_euc; assumption|].
    exact (asep_euc_split I G1 G2 PC QC PP QP fork_state HI HG1 HG2 HPC HQC HPP HQP
      E1C E2C E1P E2P (fork_state_ok Ha) HI0).
  Qed.

  Theorem fork_anc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP :
    admissible child (k tt) h h' ctx base -> asep_closed I -> I fork_state ->
    asep_pred_ok G1 -> asep_pred_ok G2 ->
    asep_pred_ok PC -> asep_pred_ok QC -> asep_pred_ok PP -> asep_pred_ok QP ->
    asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
    asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
    (forall t u w, QC t w -> QC u w) -> (forall t u w, QP t w -> QP u w) ->
    (exists u v, ktrans rawChild Pure u v /\ not_done v) ->
    (exists u v, ktrans rawParent Pure u v /\ not_done v) ->
    anc G1 G2 rawFork Pure -> anc PC QC rawChild Pure /\ anc PP QP rawParent Pure.
  Proof.
    intros Ha HI HI0 HG1 HG2 HPC HQC HPP HQP E1C E2C E1P E2P SC SP LC LP.
    apply fork_split_of;
      [apply asep_pred_ok_anc; assumption|apply asep_pred_ok_anc; assumption
      |apply asep_pred_ok_anc; assumption|].
    exact (asep_anc_split I G1 G2 PC QC PP QP fork_state HI HG2 HQC HQP
      E1C E2C E1P E2P SC SP (fork_state_ok Ha) HI0
      (fork_live_of Child _ fork_child_equ LC) (fork_live_of Parent _ fork_parent_equ LP)).
  Qed.

  Theorem fork_agc_split (I : AsepState -> Prop) (rankC rankP : AsepState -> nat) G0 PC PP :
    admissible child (k tt) h h' ctx base -> asep_closed I -> I fork_state ->
    asep_pred_ok G0 -> asep_pred_ok PC -> asep_pred_ok PP ->
    asep_entails I Child G0 PC -> asep_entails I Parent G0 PP ->
    asep_release Child I rankC -> asep_release Parent I rankP ->
    agc G0 rawFork Pure -> agc PC rawChild Pure /\ agc PP rawParent Pure.
  Proof.
    intros Ha HI HI0 HG0 HPC HPP EC EP RC RP.
    apply fork_split_of;
      [apply asep_pred_ok_agc; assumption|apply asep_pred_ok_agc; assumption
      |apply asep_pred_ok_agc; assumption|].
    exact (asep_agc_split I rankC rankP G0 PC PP fork_state HI HG0 HPC HPP EC EP RC RP
      (fork_state_ok Ha) HI0).
  Qed.

  Theorem fork_ret_split (I : AsepState -> Prop) (R RC RP : AsepRet) :
    admissible child (k tt) h h' ctx base -> asep_closed I -> I fork_state ->
    (forall s', asep_state_ok s' -> I s' -> tp_size (oc_pool (as_cfg s')) = 0 ->
       R (joined_state (as_cfg s'), tt) (as_global s') ->
       RC (local_state Child (as_cfg s'), tt) (as_local s' Child) /\
       RP (local_state Parent (as_cfg s'), tt) (as_local s' Parent)) ->
    entails (SSig * unit) true (CRet R) rawFork Pure ->
    entails (SSig * unit) true (CRet RC) rawChild Pure /\
    entails (SSig * unit) true (CRet RP) rawParent Pure.
  Proof.
    intros Ha HI HI0 Hfin.
    apply fork_split_of; [apply asep_pred_ok_entails|apply asep_pred_ok_entails
      |apply asep_pred_ok_entails|].
    exact (asep_ret_split I R RC RP fork_state HI Hfin (fork_state_ok Ha) HI0).
  Qed.

End ForkTiclBridges.
