(** * Regression proofs for CoCSL owned configurations on the canonical runner.

    Concrete forked [CProg] programs over [init_owned]/[project]:
    - [HeapRegression]: nested-fork lineage, CAS/free responses, moves and
      faults, and non-confined foreign reads;
    - [AlwaysRegression]: two looping lineages, their fair schedule, and the
      guard-only boundary;
    - [FiniteRegression]: the finite run as stutters and moves, its canonical
      raw trace through [owned_fork_runner], local versus global emission
      indices, read-only context, and rejected allocation/assignment;
    - [FiniteTiclRegression]: eventual returns of the original runner and the
      terminal boundary;
    - [SilentReadTiclRegression]: a silent read loop leaves the runner stuck. *)

From Stdlib Require Import List Lia Fin Vector Relations Program.Equality.
From CTree Require Import CTree Eq.
From TICL Require Import Lang.CoCSL.Owned CTree.Interp.CSL.Owned CTree.Interp.CSL.Asep Logic.Tactics Logic.World Logic.Simulation.
From TICL Require Import CTree.Interp.Yield.SBisim Utils.Vectors Utils.Pcm Events.HeapModel.
From TICL Require Import CTree.Trace CTree.Interp.Yield.Nondeterministic.
From TICL Require Import CTree.Logic.CanStep.
From TICL Require Import Logic.Semantics Logic.Setoid
  CTree.Logic.Trans Utils.Relations Utils.Execution.

From Stdlib Require Import List Lia Arith.PeanoNat Fin Vector Relations Program.Equality.
From Coinduction Require Import all.
From TICL Require Import Lang.CoCSL.Owned CTree.Interp.CSL.Owned CTree.Interp.CSL.Asep.
From TICL Require Import CTree.Core Utils.Pcm Utils.Vectors
  CTree.Interp.Yield.SBisim CTree.Interp.Yield.Nondeterministic CTree.Logic.Sim.

Module HeapRegression.

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

(** ** Source heads *)

Lemma denote_write_head a v :
  denote (CWrite a v) ≅ Vis (inr1 (inr1 (inl1 (HWrite a v))) : CEff unit) (fun _ => Ret tt).
Proof. exact (source_raw_write_head a v (fun _ => Ret tt)). Qed.

Lemma denote_read_bind_head a (next : nat -> CProg unit) :
  denote (CBind (CRead a) next) ≅
    Vis (inr1 (inr1 (inl1 (HRead a))) : CEff nat) (fun v => denote (next v)).
Proof. unfold denote at 1; rewrite source_raw_bind; exact (source_raw_read_head a _). Qed.

Lemma denote_free_head b :
  denote (CFree b) ≅ Vis (inr1 (inr1 (inl1 (HFree b))) : CEff unit) (fun _ => Ret tt).
Proof. exact (source_raw_free_head b (fun _ => Ret tt)). Qed.

Lemma denote_cas_bind_head a old desired (next : bool -> CProg unit) :
  denote (CBind (CCAS (CLit a) (CLit old) (CLit desired)) next) ≅
    Vis (inr1 (inr1 (inl1 (HCAS a old desired))) : CEff bool) (fun b => denote (next b)).
Proof. unfold denote at 1; rewrite source_raw_bind; exact (source_raw_cas_head a old desired _). Qed.

Lemma denote_yield_head : denote CYield ≅ Vis (inl1 Yield : CEff unit) (fun _ => Ret tt).
Proof. exact (source_raw_yield_head (fun _ => Ret tt)). Qed.

Lemma denote_yield_bind_head (next : unit -> CProg unit) :
  denote (CBind CYield next) ≅ Vis (inl1 Yield : CEff unit) (fun _ => denote (next tt)).
Proof. unfold denote at 1; rewrite source_raw_bind; exact (source_raw_yield_head _). Qed.

Lemma denote_free_bind_head b (next : unit -> CProg unit) :
  denote (CBind (CFree b) next) ≅
    Vis (inr1 (inr1 (inl1 (HFree b))) : CEff unit) (fun _ => denote (next tt)).
Proof. unfold denote at 1; rewrite source_raw_bind; exact (source_raw_free_head b _). Qed.

(** [owned_equ] of two projections with computable (empty or equal) pools. *)
Ltac owned_equ_proj :=
  split; [split; [cbn; constructor|reflexivity]|];
  split; [intros [|]; apply peq_refl|];
  split; [intros [|]; apply peq_refl|];
  split; [reflexivity|]; split; [reflexivity|];
  split; intros [|]; reflexivity.

Lemma hsingle_disj a b v w : a <> b -> hdisj (hsingle a v) (hsingle b w).
Proof.
  intros Hab x; unfold hsingle.
  destruct (Nat.eq_dec a x); [right|left; reflexivity].
  destruct (Nat.eq_dec b x); [congruence|reflexivity].
Qed.

(** Component and address admission of small concrete programs. *)
Local Ltac prog_ok :=
  cbn; repeat split; intros;
  first [exact I|discriminate|left; reflexivity|right; discriminate|tauto|idtac].

(** ** Nested fork: lineage under insertion *)

(** The child forks a writer of cell [1], yields, and writes cell [1] again;
    the parent writes its own cell [2]. *)
Definition nchild : CProg unit :=
  CBind (CFork (CWrite 1 1)) (fun _ => CBind CYield (fun _ => CWrite 1 2)).
Definition nparent : CProg unit := CWrite 2 8.
Definition nh : ManagedHeap := (hsingle 1 0, hemp).
Definition nh' : ManagedHeap := (hsingle 2 7, hemp).
Definition n0 : OwnedCfg := init_owned nchild nparent nh nh' List.nil 0.

Lemma nested_admissible : admissible nchild nparent nh nh' List.nil 0.
Proof.
  apply admissible_intro.
  - apply managed_wf_preallocated.
  - apply managed_wf_preallocated.
  - split; [apply hsingle_disj; discriminate|apply hdisj_hemp].
  - cbn; tauto.
  - cbn; tauto.
  - cbn; repeat split; discriminate.
  - cbn; discriminate.
Qed.

Lemma n0_wf : owned_wf n0.
Proof.
  apply init_owned_wf; try apply managed_wf_preallocated.
  split; [apply hsingle_disj; discriminate|apply hdisj_hemp].
Qed.

(** The parent wrote and returned; the child is selected before its fork. *)
Definition n_fork : OwnedCfg :=
  set_pool (set_heap n0 Parent (upd (hsingle 2 7) 2 8, hemp))
    (mk_pool 1 [denote nchild] [Child] (Some Fin.F1)).

Lemma n_fork_erasable : erasable n_fork.
Proof.
  apply erasable_denote_pool.
  - apply set_heap_wf; [exact n0_wf|apply managed_wf_preallocated|split; cbn].
    + intros a H; unfold upd in H; destruct (Nat.eqb a 2) eqn:E; [|exact H].
      apply Nat.eqb_eq in E; subst; unfold hsingle; destruct (Nat.eq_dec 2 2); congruence.
    + intros b H; contradiction H; reflexivity.
  - intro j; dependent destruction j; [|inversion j].
    exists nchild; split; [reflexivity|split; [cbn; tauto|cbn; repeat split; discriminate]].
Qed.

(** After the nested fork: the spawned writer in front, the forker focused
    behind it, both tagged [Child]. *)
Definition n_forked : OwnedCfg :=
  set_pool n_fork (mk_pool 2 [denote (CWrite 1 1); denote (CBind CYield (fun _ => CWrite 1 2))]
    [Child; Child] (Some (Fin.FS Fin.F1))).

(** The nested fork is a stutter that inserts the spawned writer into the
    forker's lineage and leaves the Parent projection unchanged. *)
Lemma nested_fork_lineage : exists d,
  owned_stutter n_fork d /\ owned_equ d n_forked /\
  tp_size (oc_pool (project Child d)) = 2 /\
  owned_equ (project Parent d) (project Parent n_fork).
Proof.
  eexists; split; [exact (owned_stutter_fork n_fork 0 [denote nchild] [Child] Fin.F1 _
    n_fork_erasable eq_refl (ex_intro _ 0 (denote_fork_bind _ _)))|].
  split; [reflexivity|split; [reflexivity|owned_equ_proj]].
Qed.

(** ** Free, CAS and faults on allocated blocks *)

Definition bC : ManagedHeap := (hsingle 1 0, hsingle 1 1).
Definition bP : ManagedHeap := (hsingle 2 7, hsingle 2 1).

Lemma managed_wf_block a v : 0 < a -> managed_wf (hsingle a v, hsingle a 1).
Proof.
  intros Ha; split; cbn; unfold hsingle.
  - intros b n Hb; destruct (Nat.eq_dec a b) as [<-|]; [|discriminate].
    injection Hb as <-; split; [exact Ha|split; [lia|]].
    intros x Hx; assert (x = a) as -> by lia.
    destruct (Nat.eq_dec a a); [discriminate|congruence].
  - intros b1 n1 b2 n2 H1 H2 Hne.
    destruct (Nat.eq_dec a b1), (Nat.eq_dec a b2); try discriminate; congruence.
Qed.

Lemma blocks_disj : bC # bP.
Proof. split; apply hsingle_disj; discriminate. Qed.

(** The parent yields at once; the child is then selected while the parent
    block stays live. *)
Definition b0 (p : CProg unit) : OwnedCfg := init_owned p CYield bC bP List.nil 0.
Definition bfocus (p : CProg unit) : OwnedCfg :=
  set_pool (b0 p) (mk_pool 2 [denote p; Ret tt] [Child; Parent] (Some Fin.F1)).

Lemma bfocus_erasable p : component_ok p -> addr_ok bC p -> erasable (bfocus p).
Proof.
  intros Hok Haddr; apply erasable_denote_pool.
  - change (owned_wf (b0 p)); apply init_owned_wf;
      [apply managed_wf_block; lia|apply managed_wf_block; lia|apply blocks_disj].
  - intro j; dependent destruction j.
    + exists p; split; [reflexivity|split; assumption].
    + dependent destruction j; [|inversion j].
      exists (CoCSLSyntax.CRet tt); split; [|split; [|exact I]].
      * change ((Ret tt : thread sE Bn) ≅ denote (CoCSLSyntax.CRet tt)).
        unfold denote; cbn [denote_flow]; rewrite bind_ret_l; reflexivity.
      * cbn [component_ok prog_ok]; exact I.
Qed.

Lemma prim_read_none c a : fst (oc_heap c Child) a = None -> prim_resp Child c (inl1 (HRead a)) = None.
Proof. intros H; cbn; rewrite H; reflexivity. Qed.

Lemma prim_free_none c b : managed_free (oc_heap c Child) b = None -> prim_resp Child c (inl1 (HFree b)) = None.
Proof. intros H; cbn; rewrite H; reflexivity. Qed.

(** *** CAS *)

Definition pcas_ok : CProg unit := CBind (CCAS (CLit 1) (CLit 0) (CLit 5)) (fun _ => CRet tt).
Definition pcas_fail : CProg unit := CBind (CCAS (CLit 1) (CLit 3) (CLit 5)) (fun _ => CRet tt).

Lemma cas_success_response :
  prim_resp Child (bfocus pcas_ok) (inl1 (HCAS 1 0 5)) =
    let d := set_heap (bfocus pcas_ok) Child (upd (hsingle 1 0) 1 5, hsingle 1 1) in
    Some (Some (CSLHeap (joined_heap d)), true, d).
Proof. reflexivity. Qed.

(** A successful CAS is a logged move that changes only cell [1] of the child. *)
Lemma cas_success_move : exists c',
  owned_move Child (bfocus pcas_ok) (Some (CSLHeap (joined_heap c')))
    (Some (CSLHeap (joined_heap (project Child c')))) c' /\
  fst (oc_heap c' Child) 1 = Some 5 /\
  (forall x, x <> 1 -> fst (oc_heap c' Child) x = fst bC x) /\
  snd (oc_heap c' Child) = snd bC /\ oc_heap c' Parent = bP.
Proof.
  exists (set_pool (set_heap (bfocus pcas_ok) Child (upd (hsingle 1 0) 1 5, hsingle 1 1))
    (mk_pool 2 [denote (CRet tt); Ret tt] [Child; Parent] (Some Fin.F1))).
  split.
  - exact (owned_move_heap (bfocus pcas_ok) 1 [denote pcas_ok; Ret tt] [Child; Parent] Fin.F1
      (inl1 (HCAS 1 0 5)) _ true _ (bfocus_erasable pcas_ok ltac:(prog_ok) ltac:(prog_ok)) eq_refl
      (ex_intro _ 0 (denote_cas_bind_head 1 0 5 _)) cas_success_response).
  - split; [reflexivity|split; [intros x Hx; exact (upd_neq _ _ _ _ Hx)|split; reflexivity]].
Qed.

Lemma cas_failure_response :
  prim_resp Child (bfocus pcas_fail) (inl1 (HCAS 1 3 5)) = Some (None, false, bfocus pcas_fail).
Proof. reflexivity. Qed.

(** A failed CAS answers [false], is silent, and leaves both heaps unchanged. *)
Lemma cas_failure_stutter : exists c',
  owned_stutter (bfocus pcas_fail) c' /\ oc_heap c' Child = bC /\ oc_heap c' Parent = bP.
Proof.
  eexists; split; [exact (owned_stutter_prim (bfocus pcas_fail) 1 [denote pcas_fail; Ret tt] [Child; Parent] Fin.F1
    (inl1 (HCAS 1 3 5)) _ false _ (bfocus_erasable pcas_fail ltac:(prog_ok) ltac:(prog_ok)) eq_refl
    (ex_intro _ 0 (denote_cas_bind_head 1 3 5 _)) cas_failure_response)|split; reflexivity].
Qed.

(** *** Free and faults after free *)

Definition pfree_read : CProg unit := CBind (CFree 1) (fun _ => CBind (CRead 1) (fun _ => CRet tt)).
Definition pfree_twice : CProg unit := CBind (CFree 1) (fun _ => CFree 1).
Definition pfree0 : CProg unit := CFree 0.

(** The child's block after [CFree 1]. *)
Definition freed : ManagedHeap := (hfree_block 1 1 (hsingle 1 0), hfree 1 (hsingle 1 1)).

Lemma freed_empty : (forall x, fst freed x = None) /\ (forall b, snd freed b = None).
Proof.
  split; intro x; cbn; unfold hfree_block, hfree, hsingle;
    destruct (Nat.eq_dec 1 x) as [<-|]; try reflexivity.
  destruct (andb _ _); reflexivity.
Qed.

Lemma free_response p :
  prim_resp Child (bfocus p) (inl1 (HFree 1)) =
    let d := set_heap (bfocus p) Child freed in Some (Some (CSLHeap (joined_heap d)), tt, d).
Proof. reflexivity. Qed.

(** The configuration after the child's [CFree 1]. *)
Definition after_free (next : unit -> CProg unit) : OwnedCfg :=
  set_pool (set_heap (bfocus (CBind (CFree 1) next)) Child freed)
    (mk_pool 2 [denote (next tt); Ret tt] [Child; Parent] (Some Fin.F1)).

(** [CFree 1] removes the child's data and extent, keeps the parent block,
    and continues with the rest of the child. *)
Lemma free_move (next : unit -> CProg unit) :
  component_ok (CBind (CFree 1) next) -> addr_ok bC (CBind (CFree 1) next) ->
  exists d, owned_equ d (after_free next) /\
    owned_move Child (bfocus (CBind (CFree 1) next)) (Some (CSLHeap (joined_heap d)))
      (Some (CSLHeap (joined_heap (project Child d)))) d.
Proof.
  intros Hok Ha; exists (after_free next); split; [reflexivity|].
  exact (owned_move_heap (bfocus (CBind (CFree 1) next)) 1
    [denote (CBind (CFree 1) next); Ret tt] [Child; Parent] Fin.F1
    (inl1 (HFree 1)) _ tt _ (bfocus_erasable _ Hok Ha) eq_refl
    (ex_intro _ 0 (denote_free_bind_head 1 next)) (free_response _)).
Qed.

Lemma after_free_erasable next :
  component_ok (CBind (CFree 1) next) -> addr_ok bC (CBind (CFree 1) next) ->
  erasable (after_free next).
Proof.
  intros Hok Ha; destruct (free_move next Hok Ha) as (d & E & M).
  exact (erasable_equ d _ E (proj1 (proj2 M))).
Qed.

(** After [CFree 1], reading cell [1] faults: the canonical runner on the
    joined heap and the child's projection are both stuck rather than
    reading the parent's memory. *)
Lemma free_read_faults :
  owned_interp (after_free (fun _ => CBind (CRead 1) (fun _ => CRet tt))) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) /\
  owned_interp (project Child (after_free (fun _ => CBind (CRead 1) (fun _ => CRet tt)))) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  assert (He : erasable (after_free (fun _ => CBind (CRead 1) (fun _ => CRet tt))))
    by (apply after_free_erasable; prog_ok).
  split.
  - exact (owned_interp_fault _ 1 [denote (CBind (CRead 1) (fun _ => CRet tt)); Ret tt]
      [Child; Parent] Fin.F1 (inl1 (HRead 1)) _ He eq_refl
      (ex_intro _ 0 (denote_read_bind_head 1 _)) eq_refl).
  - exact (owned_interp_fault _ 0 [denote (CBind (CRead 1) (fun _ => CRet tt))]
      [Child] Fin.F1 (inl1 (HRead 1)) _ (erasable_project Child _ He) eq_refl
      (ex_intro _ 0 (denote_read_bind_head 1 _)) eq_refl).
Qed.

(** A second [CFree 1] faults the same way: it does not free the parent's
    block. *)
Lemma free_twice_faults :
  owned_interp (after_free (fun _ => CFree 1)) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) /\
  owned_interp (project Child (after_free (fun _ => CFree 1))) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  assert (He : erasable (after_free (fun _ => CFree 1))) by (apply after_free_erasable; prog_ok).
  split.
  - exact (owned_interp_fault _ 1 [denote (CFree 1); Ret tt] [Child; Parent] Fin.F1
      (inl1 (HFree 1)) _ He eq_refl (ex_intro _ 0 (denote_free_head 1)) eq_refl).
  - exact (owned_interp_fault _ 0 [denote (CFree 1)] [Child] Fin.F1
      (inl1 (HFree 1)) _ (erasable_project Child _ He) eq_refl
      (ex_intro _ 0 (denote_free_head 1)) eq_refl).
Qed.

(** [CFree 0] succeeds silently and changes neither heap. *)
Lemma free_zero_noop : exists c',
  owned_stutter (bfocus pfree0) c' /\ forall i, oc_heap c' i = oc_heap (bfocus pfree0) i.
Proof.
  eexists; split.
  - exact (owned_stutter_prim (bfocus pfree0) 1 [denote pfree0; Ret tt] [Child; Parent] Fin.F1
      (inl1 (HFree 0)) _ tt _ (bfocus_erasable pfree0 ltac:(prog_ok) ltac:(prog_ok)) eq_refl
      (ex_intro _ 0 (denote_free_head 0)) eq_refl).
  - intros [|]; reflexivity.
Qed.

(** *** A foreign read is not confined *)

Definition pread_foreign : CProg unit := CBind (CRead 2) (fun _ => CRet tt).

Lemma read_foreign_not_confined : ~ confined bC (denote pread_foreign).
Proof.
  intros Hc.
  apply (confined_prim _ _ (inl1 (HRead 2)) (fun _ => denote (CRet tt)) Hc
           (ex_intro _ 0 (denote_read_bind_head 2 _))).
  reflexivity.
Qed.

Lemma read_foreign_not_admissible : ~ admissible pread_foreign CYield bC bP List.nil 0.
Proof. intros (_ & _ & _ & _ & _ & Hc & _); exact (read_foreign_not_confined Hc). Qed.

(** Yet cell [2] is present in the joined heap, where the original runner
    reads [7] and continues. *)
Lemma read_foreign_joined :
  fst (bC ⊎ bP) 2 = Some 7 /\
  interp_schedule_nd sh 2 [denote pread_foreign; Ret tt] (Some Fin.F1) (bC ⊎ bP, (List.nil, 0)) ~
  interp_schedule_nd sh 2 [denote (CRet tt); Ret tt] (Some Fin.F1) (bC ⊎ bP, (List.nil, 0)).
Proof.
  split; [reflexivity|].
  rewrite (interp_schedule_nd_equ sh 2 [denote pread_foreign; Ret tt]
             ([Ret tt; Ret tt] @ Fin.F1 := (denote_flow (CRead 2) >>=
                fun flow => match flow with None => Ret tt | Some _ => denote (CRet tt) end))
             (Some Fin.F1) _).
  - exact (interp_nd_source_read_value 1 [Ret tt; Ret tt] Fin.F1 2 7 _ _ _ List.nil 0 eq_refl).
  - intros i; dependent destruction i; [apply source_raw_bind|reflexivity].
Qed.

End HeapRegression.

From TICL Require Import Lang.CoCSL.Owned CTree.Interp.CSL.Owned CTree.Interp.CSL.Asep.
From Stdlib Require Import List Lia Arith.PeanoNat Fin Vector Relations
  Classes.Morphisms Classes.RelationClasses Program.Equality.
From Coinduction Require Import all.
From TICL Require Import CTree.Core CTree.Events.Yield CTree.Events.Writer CTree.Interp.Yield.SBisim
  CTree.Logic.AG CTree.Logic.Bind CTree.Logic.Trace Utils.Vectors Utils.Pcm Utils.Relations
  Utils.Execution.

(** * Two looping lineages, their fair schedule, and divergence boundaries *)
Module AlwaysRegression.
(** The imported libraries turn universe polymorphism on; these concrete
    configurations would otherwise carry hundreds of universes each. *)
#[local] Unset Universe Polymorphism.
Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

(** ** Threads *)


(** Each lineage loops: write its cell with the value it already holds, emit,
    yield. *)
Definition body (a v tag : nat) : CProg (option unit) :=
  CBind (CWrite a v) (fun _ => CBind (CEmit tag v) (fun _ =>
    CBind CYield (fun _ => CRet (Some tt : option unit)))).
Definition cloop (a v tag : nat) : CProg unit := CUntilNone (body a v tag).

(** Its three phases, after any guards and pure binds. *)
Definition tY a v tag : thread sE Bn :=
  Vis (inl1 Yield : CEff unit) (fun _ => Guard (denote (cloop a v tag))).
Definition tE a v tag : thread sE Bn :=
  Vis (inr1 (inr1 (inr1 (inr1 (Log (tag, v))))) : CEff unit) (fun _ => tY a v tag).
Definition tW a v tag : thread sE Bn :=
  Vis (inr1 (inr1 (inl1 (HWrite a v))) : CEff unit) (fun _ => tE a v tag).

Lemma cloop_unfold a v tag : denote (cloop a v tag) ≅ tW a v tag.
Proof.
  unfold denote at 1, cloop; rewrite source_raw_until; unfold body.
  rewrite source_raw_bind, source_raw_write_head.
  unfold tW; apply vis_equ_node; intros [].
  rewrite source_raw_bind, source_raw_emit_head.
  unfold tE; apply vis_equ_node; intros [].
  rewrite source_raw_bind, source_raw_yield_head.
  unfold tY; apply vis_equ_node; intros [].
  rewrite source_raw_ret; reflexivity.
Qed.

Inductive phase := PW | PE | PY.

Definition in_phase (a v tag : nat) (ph : phase) (t : thread sE Bn) : Prop :=
  match ph with
  | PW => exists n, t ≅ guards n (tW a v tag)
  | PE => t ≅ tE a v tag
  | PY => t ≅ tY a v tag
  end.

Definition phase_succ (ph : phase) : phase :=
  match ph with PW => PE | PE => PY | PY => PW end.

Definition phase_thread (a v tag : nat) (ph : phase) : thread sE Bn :=
  match ph with PW => tE a v tag | PE => tY a v tag | PY => Guard (denote (cloop a v tag)) end.

Definition phase_cfg (i : side) (a v tag : nat) (ph : phase) (c : OwnedCfg) : OwnedCfg :=
  match ph with
  | PW => set_heap c i (upd (fst (oc_heap c i)) a v, snd (oc_heap c i))
  | PE => emit_cfg c i
  | PY => c
  end.

Definition phase_focus {n} (j : Fin.t n) (ph : phase) : option (Fin.t n) :=
  match ph with PY => None | _ => Some j end.

Lemma phase_thread_in a v tag ph t :
  t ≅ phase_thread a v tag ph -> in_phase a v tag (phase_succ ph) t.
Proof.
  destruct ph; cbn; intro H; [exact H|exact H|].
  exists 1; cbn; rewrite H; apply guard_equ_node, cloop_unfold.
Qed.

Lemma tE_in a v tag : in_phase a v tag PE (tE a v tag).
Proof. cbn; reflexivity. Qed.
Lemma tY_in a v tag : in_phase a v tag PY (tY a v tag).
Proof. cbn; reflexivity. Qed.


Lemma phase_cfg_own i a0 v0 tag0 ph c :
  fst (oc_heap c i) a0 = Some v0 -> fst (oc_heap (phase_cfg i a0 v0 tag0 ph c) i) a0 = Some v0.
Proof.
  intro H; destruct ph; cbn; [|exact H|exact H].
  unfold side_upd; rewrite (proj2 (side_eqb_spec i i) eq_refl); apply upd_eq.
Qed.

Lemma phase_cfg_other i k a0 v0 tag0 ph c :
  i <> k -> oc_heap (phase_cfg i a0 v0 tag0 ph c) k = oc_heap c k.
Proof.
  intro H; destruct ph; cbn; [|reflexivity|reflexivity].
  unfold side_upd; destruct (side_eqb k i) eqn:E; [|reflexivity].
  apply side_eqb_spec in E; congruence.
Qed.

(** ** The two-loop fork *)

Definition pc : CProg unit := cloop 1 1 1.
Definition pp : CProg unit := cloop 2 8 0.
Definition hC : ManagedHeap := (hsingle 1 1, hemp).
Definition hP : ManagedHeap := (hsingle 2 8, hemp).
Definition ctx0 : Ctx.Ctx := List.nil.
Definition c0 : OwnedCfg := init_owned pc pp hC hP ctx0 0.

Definition cellC (c : OwnedCfg) : Prop := fst (oc_heap c Child) 1 = Some 1.
Definition cellP (c : OwnedCfg) : Prop := fst (oc_heap c Parent) 2 = Some 8.

Lemma hC_hP_disj : hC # hP.
Proof.
  split; intro x; cbn; unfold hsingle, hemp; [|now left].
  destruct (Nat.eq_dec 1 x); [right; destruct (Nat.eq_dec 2 x); [lia|reflexivity]|now left].
Qed.

Lemma loops_admissible : admissible pc pp hC hP ctx0 0.
Proof.
  apply admissible_intro.
  - apply managed_wf_preallocated.
  - apply managed_wf_preallocated.
  - apply hC_hP_disj.
  - cbn; repeat split.
  - cbn; repeat split.
  - cbn; repeat split; discriminate.
  - cbn; repeat split; discriminate.
Qed.

(** ** One fair schedule

    Positions: the parent's first iteration, then the child's first
    selection and write, then the periodic rounds. *)
Inductive pos := Q0 | Q1 | Q2 | R0 | R1 | C0 | C1 | C2 | C3 | P0 | P1 | P2 | P3.

Definition next_pos (p : pos) : pos :=
  match p with
  | Q0 => Q1 | Q1 => Q2 | Q2 => R0 | R0 => R1 | R1 => C2
  | C0 => C1 | C1 => C2 | C2 => C3 | C3 => P0
  | P0 => P1 | P1 => P2 | P2 => P3 | P3 => C0
  end.

Definition GLc : thread sE Bn := Guard (denote pc).
Definition GLp : thread sE Bn := Guard (denote pp).

Definition pool_of (p : pos) : TaggedPool :=
  match p with
  | Q0 => mk_pool 2 [denote pc; denote pp] [Child; Parent] (Some (Fin.FS Fin.F1))
  | Q1 => mk_pool 2 [denote pc; tE 2 8 0] [Child; Parent] (Some (Fin.FS Fin.F1))
  | Q2 => mk_pool 2 [denote pc; tY 2 8 0] [Child; Parent] (Some (Fin.FS Fin.F1))
  | R0 => mk_pool 2 [denote pc; GLp] [Child; Parent] None
  | R1 => mk_pool 2 [denote pc; GLp] [Child; Parent] (Some Fin.F1)
  | C0 => mk_pool 2 [GLc; GLp] [Child; Parent] None
  | C1 => mk_pool 2 [GLc; GLp] [Child; Parent] (Some Fin.F1)
  | C2 => mk_pool 2 [tE 1 1 1; GLp] [Child; Parent] (Some Fin.F1)
  | C3 => mk_pool 2 [tY 1 1 1; GLp] [Child; Parent] (Some Fin.F1)
  | P0 => mk_pool 2 [GLc; GLp] [Child; Parent] None
  | P1 => mk_pool 2 [GLc; GLp] [Child; Parent] (Some (Fin.FS Fin.F1))
  | P2 => mk_pool 2 [GLc; tE 2 8 0] [Child; Parent] (Some (Fin.FS Fin.F1))
  | P3 => mk_pool 2 [GLc; tY 2 8 0] [Child; Parent] (Some (Fin.FS Fin.F1))
  end.

Definition pos_owner (p : pos) : side :=
  match p with
  | Q0 | Q1 | Q2 | P0 | P1 | P2 | P3 => Parent
  | R0 | R1 | C0 | C1 | C2 | C3 => Child
  end.

Definition pos_phase (p : pos) : option phase :=
  match p with
  | Q0 | R1 | C1 | P1 => Some PW
  | Q1 | C2 | P2 => Some PE
  | Q2 | C3 | P3 => Some PY
  | R0 | C0 | P0 => None
  end.

Definition side_cell (i : side) : nat * nat * nat :=
  match i with Child => (1, 1, 1) | Parent => (2, 8, 0) end.

Definition pos_cfg (p : pos) (c : OwnedCfg) : OwnedCfg :=
  match pos_phase p with
  | Some ph => let '(a, v, tag) := side_cell (pos_owner p) in phase_cfg (pos_owner p) a v tag ph c
  | None => c
  end.

(** The concrete pool update is iterated without a second recursive runner. *)
Definition run (n : nat) : pos * OwnedCfg :=
  Nat.iter n
    (fun '(p, c) =>
      (next_pos p, set_pool (pos_cfg p c) (pool_of (next_pos p))))
    (Q0, c0).
Lemma run_pool n : oc_pool (snd (run n)) = pool_of (fst (run n)).
Proof.
  unfold run.
  apply (@Nat.iter_invariant n (pos * OwnedCfg) _
    (fun pc => oc_pool (snd pc) = pool_of (fst pc))).
  - intros [p c] _; reflexivity.
  - reflexivity.
Qed.

Lemma run_pos_S n : fst (run (S n)) = next_pos (fst (run n)).
Proof.
  change (fst (let '(p, c) := run n in
    (next_pos p, set_pool (pos_cfg p c) (pool_of (next_pos p)))) =
    next_pos (fst (run n))).
  destruct (run n); reflexivity.
Qed.


(** ** Boundary: a parent that never yields *)

(** The parent emits forever without yielding; the child's write of [1] over
    its [0] is pending. *)
Definition bchild : CProg unit := CWrite 1 1.
Definition bparent : CProg unit :=
  CUntilNone (CBind (CEmit 0 8) (fun _ => CRet (Some tt : option unit))).
Definition bC : ManagedHeap := (hsingle 1 0, hemp).
Definition b0 : OwnedCfg := init_owned bchild bparent bC hP ctx0 0.

Definition tM : thread sE Bn :=
  Vis (inr1 (inr1 (inr1 (inr1 (Log (0, 8))))) : CEff unit) (fun _ => Guard (denote bparent)).
Definition tWc : thread sE Bn :=
  Vis (inr1 (inr1 (inl1 (HWrite 1 1))) : CEff unit) (fun _ => Ret tt).

Lemma bparent_unfold : denote bparent ≅ tM.
Proof.
  unfold denote at 1, bparent; rewrite source_raw_until.
  rewrite source_raw_bind, source_raw_emit_head.
  unfold tM; apply vis_equ_node; intros [].
  rewrite source_raw_ret; reflexivity.
Qed.

Lemma bchild_unfold : denote bchild ≅ tWc.
Proof.
  unfold denote, bchild; rewrite source_raw_write_head.
  apply vis_equ_node; intros []; reflexivity.
Qed.

Lemma bC_hP_disj : bC # hP.
Proof.
  split; intro x; cbn; unfold hsingle, hemp; [|now left].
  destruct (Nat.eq_dec 1 x); [right; destruct (Nat.eq_dec 2 x); [lia|reflexivity]|now left].
Qed.

Lemma boundary_admissible : admissible bchild bparent bC hP ctx0 0.
Proof.
  apply admissible_intro.
  - apply managed_wf_preallocated.
  - apply managed_wf_preallocated.
  - apply bC_hP_disj.
  - cbn; repeat split.
  - cbn; repeat split.
  - cbn; discriminate.
  - cbn; repeat split.
Qed.

(** ** A guard-only divergent thread is stuck *)

Definition spin : CProg unit := CUntilNone (CRet (Some tt : option unit)).

Lemma spin_unfold : denote spin ≅ Guard (denote spin).
Proof.
  unfold denote at 1, spin; rewrite source_raw_until, source_raw_ret; reflexivity.
Qed.

Local Lemma spin_fixed : owned_interp (init_local Child spin managed_empty ctx0 0 true) ≅
  Guard (owned_interp (init_local Child spin managed_empty ctx0 0 true)).
Proof.
  set (c := init_local Child spin managed_empty ctx0 0 true).
  transitivity (owned_interp (set_pool c (mk_pool 1 [Guard (denote spin)] [Child] (Some Fin.F1)))).
  - unfold owned_interp; apply interp_schedule_nd_equ.
    intro j; dependent destruction j; [exact spin_unfold|inversion j].
  - exact (owned_interp_guard (set_pool c (mk_pool 1 [Guard (denote spin)] [Child] (Some Fin.F1)))
      0 [Guard (denote spin)] [Child] Fin.F1 (denote spin) eq_refl eq_refl).
Qed.

Theorem spin_stuck : is_stuck (owned_interp (init_local Child spin managed_empty ctx0 0 true)).
Proof.
  intros l u H; rewrite (guard_fixed_spin _ spin_fixed) in H.
  eapply spin_is_stuck; exact H.
Qed.

Import TiclNotations.
Local Open Scope ticl_scope.
Theorem spin_no_ag :
  ~ <( {owned_interp (init_local Child spin managed_empty ctx0 0 true)}, World.Pure |=L AG ⊤ )>.
Proof. exact (guard_fixed_no_ag _ _ _ spin_fixed). Qed.

(** ** Boundary: global liveness does not split *)

Definition live : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World.World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false (CNow (fun _ => True)).

Definition bloop : TaggedPool :=
  mk_pool 2 [denote bchild; denote bparent] [Child; Parent] (Some (Fin.FS Fin.F1)).

(** Configurations whose focused parent is about to emit. *)
Definition bstate : Type := { c : OwnedCfg | erasable c /\ oc_pool c = bloop }.

Lemma bnext_ok c : erasable c /\ oc_pool c = bloop ->
  erasable (set_pool (emit_cfg c Parent) bloop) /\
  oc_pool (set_pool (emit_cfg c Parent) bloop) = bloop.
Proof. intros [He Hp]; split; [rewrite <- Hp; exact He|reflexivity]. Qed.

Definition bnext (x : bstate) : bstate :=
  exist _ (set_pool (emit_cfg (proj1_sig x) Parent) bloop) (bnext_ok _ (proj2_sig x)).
Definition bpick (x : bstate) : CSLObs (nat * nat) :=
  CSLEmit (stamp (0, 8) (global_count (proj1_sig x))).

(** Each parent turn is one emission followed by the next turn. *)
Lemma boundary_log x :
  owned_interp (proj1_sig x) ~ Vis (Log (bpick x)) (fun _ => owned_interp (proj1_sig (bnext x))).
Proof.
  destruct x as [c [He Hp]]; cbn [proj1_sig bnext bpick].
  assert (Hh : headed (denote bparent) tM) by (exists 0; exact bparent_unfold).
  destruct (owned_interp_prim c 1 [denote bchild; denote bparent] [Child; Parent] (Fin.FS Fin.F1)
    (inr1 (inr1 (Log (0, 8))) : sE unit) (fun _ => Guard (denote bparent))
    (Some (CSLEmit (stamp (0, 8) (global_count c)))) tt (emit_cfg c Parent) He Hp Hh eq_refl)
    as (m & E).
  rewrite E, guards_sbisim; cbn [step_logs emit_list List.fold_right].
  unfold log, CTree.trigger; rewrite bind_vis; apply sb_vis; intros [].
  rewrite bind_ret_l, guards_sbisim.
  rewrite (owned_interp_guard (set_pool (emit_cfg c Parent)
    (mk_pool 2 ([denote bchild; denote bparent] @ Fin.FS Fin.F1 := Guard (denote bparent))
      [Child; Parent] (Some (Fin.FS Fin.F1)))) 1 _ _ (Fin.FS Fin.F1) (denote bparent)
    eq_refl eq_refl), sb_guard.
  reflexivity.
Qed.

Lemma bstart_ok : erasable b0 /\ oc_pool b0 = bloop.
Proof. split; [apply admissible_erasable, boundary_admissible|reflexivity]. Qed.

(** The shared runner never stops: the parent emits forever. *)
Theorem boundary_global_ag : agc live (owned_interp b0) Pure.
Proof.
  pose proof (ag_log_family (fun x : bstate => owned_interp (proj1_sig x)) bnext bpick
    boundary_log (exist _ b0 bstart_ok) Pure ltac:(constructor)) as H.
  exact H.
Qed.

(** The child's own runner selects, writes, and returns. *)
Theorem boundary_local_no_ag : ~ agc live (owned_interp (project Child b0)) Pure.
Proof.
  intro H; unfold live in H; rewrite <- unfold_entails_ag in H.
  assert (E : owned_interp (project Child b0) ~
    interp_schedule_nd sh 1 [denote bchild] None (bC, (ctx0, 0))).
  { unfold owned_interp; rewrite owned_joined_state_project; reflexivity. }
  rewrite E, interp_schedule_nd_select in H.
  apply (ag_brS _ _ Fin.F1) in H as [_ H]; specialize (H Fin.F1).
  change ([denote bchild] : pool sE Bn 1) with
    (([Ret tt] : pool sE Bn 1) @ Fin.F1 := denote (CWrite 1 1)) in H.
  unfold denote, bC in H; rewrite interp_nd_source_write_present in H.
  2: { unfold hsingle; destruct (Nat.eq_dec 1 1); [discriminate|congruence]. }
  apply ag_log_iff in H as [_ H].
  rewrite (interp_schedule_nd_ret sh) in H by reflexivity.
  rewrite interp_schedule_nd_empty in H.
  exact (ag_ret _ _ _ H).
Qed.

(** Hence no rank releases the child here. *)
Theorem boundary_no_release rank : ~ asep_release Child (fun _ => True) rank.
Proof.
  intro Hr.
  set (s0 := {| as_cfg := b0; as_global := Pure; as_local := fun _ => Pure |}).
  assert (Hok : asep_state_ok s0).
  { split; [exact (proj1 bstart_ok)|split; [constructor|intro; constructor]]. }
  apply boundary_local_no_ag.
  exact (asep_agc_project (fun _ => True) Child rank live live s0
    asep_closed_true (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_entails_live _ _) Hr Hok I boundary_global_ag).
Qed.

End AlwaysRegression.

From TICL Require Import Lang.CoCSL.Asep Lang.CoCSL.Owned CTree.Interp.CSL.Owned CTree.Interp.CSL.Asep.
From Stdlib Require Import List Lia Arith.PeanoNat Fin Vector Relations Strings.String
  Classes.Morphisms Classes.RelationClasses Program.Equality.
From Coinduction Require Import all.
From ExtLib Require Import Structures.Maps Data.Map.FMapAList Data.String.
From TICL Require Import CTree.Core CTree.Events.Yield CTree.Events.Writer CTree.Logic.Sim
  Utils.Vectors Utils.Pcm.

Module FiniteRegression.
Import CTreeNotations TICL.Logic.Semantics TICL.Logic.Syntax.TiclNotations VectorNotations CoCSLSyntax.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

Definition fchild : CProg unit :=
  CBind (CRead 1) (fun v => CBind (CWrite 1 (S v)) (fun _ => CEmit 1 1)).
Definition fparent : CProg unit :=
  CBind (CRead 2) (fun v => CBind (CWrite 2 (S v)) (fun _ => CEmit 0 8)).
Definition fk : unit -> CProg unit := fun _ => fparent.
Definition hC : ManagedHeap := (hsingle 1 0, hemp).
Definition hP : ManagedHeap := (hsingle 2 7, hemp).
Definition ctx0 : Ctx.Ctx := List.nil.

Lemma denote_read_bind a (next : nat -> CProg unit) :
  denote (CBind (CRead a) next) ≅
    Vis (inr1 (inr1 (inl1 (HRead a))) : CEff nat) (fun v => denote (next v)).
Proof.
  unfold denote; cbn [denote_flow]; unfold heap_read, CTree.trigger.
  rewrite !bind_bind, bind_vis; step; constructor; intro x; rewrite !bind_ret_l; reflexivity.
Qed.

Lemma denote_write_bind a v (next : unit -> CProg unit) :
  denote (CBind (CWrite a v) next) ≅
    Vis (inr1 (inr1 (inl1 (HWrite a v))) : CEff unit) (fun u => denote (next u)).
Proof.
  unfold denote; cbn [denote_flow]; unfold heap_write, CTree.trigger.
  rewrite !bind_bind, bind_vis; step; constructor; intros [].
  rewrite !bind_ret_l; reflexivity.
Qed.

Lemma denote_emit q v :
  denote (CEmit q v) ≅
    Vis (inr1 (inr1 (inr1 (inr1 (Log (q, v))))) : CEff unit) (fun _ => Ret tt).
Proof.
  unfold denote; rewrite source_raw_emit_head; step; constructor; intros []; reflexivity.
Qed.

Lemma hC_hP_disj : hC # hP.
Proof.
  split; intro a; cbn; unfold hsingle, hemp; [|auto].
  destruct (Nat.eq_dec 1 a), (Nat.eq_dec 2 a); auto; congruence.
Qed.

Lemma fadmissible : admissible fchild (fk tt) hC hP ctx0 0.
Proof.
  apply admissible_intro.
  - apply managed_wf_preallocated.
  - apply managed_wf_preallocated.
  - exact hC_hP_disj.
  - cbn; repeat split; auto.
  - cbn; repeat split; auto.
  - cbn; repeat split; discriminate.
  - cbn; repeat split; discriminate.
Qed.


(** ** Concrete configurations of the finite run *)

Definition hC' : ManagedHeap := (upd (hsingle 1 0) 1 1, hemp).
Definition hP' : ManagedHeap := (upd (hsingle 2 7) 2 8, hemp).
Definition hsd (hc hp : ManagedHeap) : side -> ManagedHeap :=
  fun i => match i with Child => hc | Parent => hp end.

Definition mkc {n} (v : pool sE Bn n) (g : Vector.t side n) (f : option (Fin.t n))
  (hc hp : ManagedHeap) (cc cp : nat) : OwnedCfg :=
  {| oc_pool := mk_pool n v g f; oc_anchor := hsd hC hP; oc_heap := hsd hc hp;
     oc_ctx := ctx0; oc_base := 0;
     oc_count := fun i => match i with Child => cc | Parent => cp end |}.

Definition tC1 : thread sE Bn := denote (CBind (CWrite 1 1) (fun _ => CEmit 1 1)).
Definition tC2 : thread sE Bn := denote (CEmit 1 1).
Definition tP1 : thread sE Bn := denote (CBind (CWrite 2 8) (fun _ => CEmit 0 8)).
Definition tP2 : thread sE Bn := denote (CEmit 0 8).

Definition s0 := init_owned fchild (fk tt) hC hP ctx0 0.
Definition s1 := mkc [denote fchild; tP1] [Child; Parent] (Some (Fin.FS Fin.F1)) hC hP 0 0.
Definition s2 := mkc [denote fchild; tP2] [Child; Parent] (Some (Fin.FS Fin.F1)) hC hP' 0 0.
Definition s3 := mkc [denote fchild; Ret tt] [Child; Parent] (Some (Fin.FS Fin.F1)) hC hP' 0 1.
Definition s4 := mkc [denote fchild] [Child] None hC hP' 0 1.
Definition s5 := mkc [denote fchild] [Child] (Some Fin.F1) hC hP' 0 1.
Definition s6 := mkc [tC1] [Child] (Some Fin.F1) hC hP' 0 1.
Definition s7 := mkc [tC2] [Child] (Some Fin.F1) hC' hP' 0 1.
Definition s8 := mkc [Ret tt] [Child] (Some Fin.F1) hC' hP' 1 1.
Definition s9 := mkc [] [] None hC' hP' 1 1.

Local Ltac slot_tac :=
  split; cbn -[denote];
  [first [reflexivity | match goal with H : forall x, _ ≅ _ |- _ => apply H end] | reflexivity].

Local Ltac oequ :=
  unfold owned_equ, tp_equ, tp_slots, focus_nat;
  rewrite ?vector_remove_tail, ?vector_remove_head;
  cbn -[denote];
  split; [split; [repeat (apply List.Forall2_cons; [slot_tac|]); apply List.Forall2_nil | reflexivity]|];
  repeat match goal with
  | |- _ /\ _ => split
  | |- forall i : side, _ => intros []
  | |- heq _ _ => intro; reflexivity
  | |- _ = _ => reflexivity
  | |- _ ≈ _ => cbn
  end.

Local Ltac ready :=
  first [left; reflexivity
        |right; exists Fin.F1; split; reflexivity
        |right; exists (Fin.FS Fin.F1); split; reflexivity].

Local Lemma stutter_equ_r c d e : owned_stutter c d -> owned_equ d e -> owned_stutter c e.
Proof.
  intros S E; exact (owned_stutter_trans _ _ _ S (owned_stutter_equ _ _ (proj1 (proj2 S)) E)).
Qed.

Local Lemma move_equ_r i c og ol d e :
  owned_move i c og ol d -> owned_equ d e -> owned_side_ready i e -> owned_move i c og ol e.
Proof.
  intros M E R; exact (owned_move_stutter_r _ _ _ _ _ _ M
    (owned_stutter_equ _ _ (proj1 (proj2 M)) E) R).
Qed.

(** ** The run, one retained raw transition or stutter at a time *)

Lemma er0 : erasable s0.
Proof. exact (admissible_erasable _ _ _ _ _ _ fadmissible). Qed.

Lemma run01 : owned_stutter s0 s1.
Proof.
  refine (stutter_equ_r _ _ _ (owned_stutter_prim s0 1 [denote fchild; denote fparent] [Child; Parent] (Fin.FS Fin.F1)
    (inl1 (HRead 2)) _ 7 s0 er0 eq_refl (ex_intro _ 0 (denote_read_bind 2 _)) eq_refl) _); oequ.
Qed.

Lemma run12 : owned_move Parent s1 (Some (CSLHeap (hC ⊎ hP')))
  (Some (CSLHeap (joined_heap (project Parent s2)))) s2.
Proof.
  refine (move_equ_r _ _ _ _ _ _ (owned_move_heap s1 1 [denote fchild; tP1] [Child; Parent] (Fin.FS Fin.F1)
    (inl1 (HWrite 2 8)) (fun _ => tP2) tt (set_heap s1 Parent hP') (proj1 (proj2 run01)) eq_refl
    (ex_intro _ 0 (denote_write_bind 2 8 _)) eq_refl) _ _); [oequ|ready].
Qed.

Lemma run23 : owned_move Parent s2 (Some (CSLEmit (stamp (0, 8) 0)))
  (Some (CSLEmit (stamp (0, 8) 0))) s3.
Proof.
  refine (move_equ_r _ _ _ _ _ _ (owned_move_emit s2 1 [denote fchild; tP2] [Child; Parent] (Fin.FS Fin.F1) (0, 8)
    (fun _ => Ret tt) (proj1 (proj2 run12)) eq_refl (ex_intro _ 0 (denote_emit 0 8))) _ _); [oequ|ready].
Qed.

Lemma run34 : owned_stutter s3 s4.
Proof.
  refine (stutter_equ_r _ _ _ (owned_stutter_ret s3 1 [denote fchild; Ret tt] [Child; Parent] (Fin.FS Fin.F1)
    (proj1 (proj2 run23)) eq_refl ltac:(exists 0; reflexivity)) _); oequ.
Qed.

Lemma run45 : owned_move Child s4 None None s5.
Proof.
  refine (move_equ_r _ _ _ _ _ _ (owned_move_select s4 0 [denote fchild] [Child] Fin.F1 (proj1 (proj2 run34)) eq_refl) _ _); [oequ|ready].
Qed.

Lemma run56 : owned_stutter s5 s6.
Proof.
  refine (stutter_equ_r _ _ _ (owned_stutter_prim s5 0 [denote fchild] [Child] Fin.F1
    (inl1 (HRead 1)) _ 0 s5 (proj1 (proj2 run45)) eq_refl
    (ex_intro _ 0 (denote_read_bind 1 _)) eq_refl) _); oequ.
Qed.

Lemma run67 : owned_move Child s6 (Some (CSLHeap (hC' ⊎ hP')))
  (Some (CSLHeap (joined_heap (project Child s7)))) s7.
Proof.
  refine (move_equ_r _ _ _ _ _ _ (owned_move_heap s6 0 [tC1] [Child] Fin.F1
    (inl1 (HWrite 1 1)) (fun _ => tC2) tt (set_heap s6 Child hC') (proj1 (proj2 run56)) eq_refl
    (ex_intro _ 0 (denote_write_bind 1 1 _)) eq_refl) _ _); [oequ|ready].
Qed.

(** Globally the child's emission has index 1; in its projection, index 0. *)
Lemma run78 : owned_move Child s7 (Some (CSLEmit (stamp (1, 1) 1)))
  (Some (CSLEmit (stamp (1, 1) 0))) s8.
Proof.
  refine (move_equ_r _ _ _ _ _ _ (owned_move_emit s7 0 [tC2] [Child] Fin.F1 (1, 1)
    (fun _ => Ret tt) (proj1 (proj2 run67)) eq_refl (ex_intro _ 0 (denote_emit 1 1))) _ _); [oequ|ready].
Qed.

Lemma run89 : owned_stutter s8 s9.
Proof.
  refine (stutter_equ_r _ _ _ (owned_stutter_ret s8 0 [Ret tt] [Child] Fin.F1
    (proj1 (proj2 run78)) eq_refl ltac:(exists 0; reflexivity)) _); oequ.
Qed.


(** ** Canonical trace of the original runner *)

Definition sfinal : SSig := ((hunion (hsingle 1 1) (hsingle 2 8), hemp), (ctx0, 2)).

(** Parent write snapshot and stamp [(0,8)@0], one scheduler selection,
    child write snapshot and stamp [(1,1)@1], then counter 2. *)
Definition ftrace : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) :=
  Vis (Log (CSLHeap (hC ⊎ hP') : CSLObs (nat * nat))) (fun _ =>
  Vis (Log (CSLEmit (stamp (0, 8) 0) : CSLObs (nat * nat))) (fun _ =>
  brS (branchn 1) (fun _ =>
  Vis (Log (CSLHeap (hC' ⊎ hP') : CSLObs (nat * nat))) (fun _ =>
  Vis (Log (CSLEmit (stamp (1, 1) 1) : CSLObs (nat * nat))) (fun _ =>
  Ret (sfinal, tt)))))).

(** A focused primitive with an observation is one logged step of the runner. *)
Local Lemma log_runner c n v g j {Y} (e : sE Y) k o y c1 out :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = Some (Some o, y, c1) ->
  owned_equ (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j))) out ->
  owned_interp c ~ Vis (Log o) (fun _ => owned_interp out).
Proof.
  intros He Hp Hh Hr E.
  destruct (owned_interp_prim c n v g j e k (Some o) y c1 He Hp Hh Hr) as (m & Hm).
  rewrite Hm, guards_sbisim; cbn [step_logs]; rewrite emit_list_cons.
  apply sbisim_vis_id; intros []; split; [|constructor; reflexivity].
  cbn [emit_list List.fold_right]; rewrite guards_sbisim; exact (owned_interp_equ _ _ E).
Qed.

Local Lemma finite_trace_runner (t u v : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) :
  t ~ u -> sbisim (simL event_eq owned_result_rel) u v ->
  sbisim (simL event_eq owned_result_rel) t v.
Proof.
  intros Htu Huv; apply sbisim_clos_sb; econstructor; [exact Htu|exact Huv|reflexivity].
Qed.

Lemma ferase : sbisim (simL event_eq owned_result_rel) (owned_interp s0) ftrace.
Proof.
  assert (E12 : owned_interp s1 ~
    Vis (Log (CSLHeap (hC ⊎ hP') : CSLObs (nat * nat))) (fun _ => owned_interp s2)).
  { eapply (log_runner s1 1 [denote fchild; tP1] [Child; Parent] (Fin.FS Fin.F1)
      (inl1 (HWrite 2 8)) (fun _ => tP2) _ tt (set_heap s1 Parent hP'));
      [exact (proj1 (proj2 run01))|reflexivity|exact (ex_intro _ 0 (denote_write_bind 2 8 _))
      |reflexivity|oequ]. }
  assert (E23 : owned_interp s2 ~
    Vis (Log (CSLEmit (stamp (0,8) 0) : CSLObs (nat * nat))) (fun _ => owned_interp s3)).
  { eapply (log_runner s2 1 [denote fchild; tP2] [Child; Parent] (Fin.FS Fin.F1)
      (inr1 (inr1 (Log (0,8)))) (fun _ => Ret tt) _ tt (emit_cfg s2 Parent));
      [exact (proj1 (proj2 run12))|reflexivity|exact (ex_intro _ 0 (denote_emit 0 8))
      |reflexivity|oequ]. }
  assert (E67 : owned_interp s6 ~
    Vis (Log (CSLHeap (hC' ⊎ hP') : CSLObs (nat * nat))) (fun _ => owned_interp s7)).
  { eapply (log_runner s6 0 [tC1] [Child] Fin.F1
      (inl1 (HWrite 1 1)) (fun _ => tC2) _ tt (set_heap s6 Child hC'));
      [exact (proj1 (proj2 run56))|reflexivity|exact (ex_intro _ 0 (denote_write_bind 1 1 _))
      |reflexivity|oequ]. }
  assert (E78 : owned_interp s7 ~
    Vis (Log (CSLEmit (stamp (1,1) 1) : CSLObs (nat * nat))) (fun _ => owned_interp s8)).
  { eapply (log_runner s7 0 [tC2] [Child] Fin.F1
      (inr1 (inr1 (Log (1,1)))) (fun _ => Ret tt) _ tt (emit_cfg s7 Child));
      [exact (proj1 (proj2 run67))|reflexivity|exact (ex_intro _ 0 (denote_emit 1 1))
      |reflexivity|oequ]. }
  eapply finite_trace_runner; [rewrite (proj1 (proj2 (proj2 run01))); exact E12|].
  unfold ftrace; apply sbisim_vis_id; intros []; split; [|constructor; reflexivity].
  eapply finite_trace_runner; [exact E23|]; apply sbisim_vis_id; intros []; split; [|constructor; reflexivity].
  eapply finite_trace_runner; [rewrite (proj1 (proj2 (proj2 run34)));
    exact (owned_interp_select s4 0 [denote fchild] [Child])|].
  apply sbisim_br_id; intro x.
  destruct (fin_case 0 x) as [->|[x' ->]]; [|inversion x'].
  apply sbisim_step; [constructor|].
  eapply finite_trace_runner; [rewrite (proj1 (proj2 (proj2 run56))); exact E67|].
  apply sbisim_vis_id; intros []; split; [|constructor; reflexivity].
  eapply finite_trace_runner; [exact E78|]; apply sbisim_vis_id; intros []; split; [|constructor; reflexivity].
  eapply finite_trace_runner; [rewrite (proj1 (proj2 (proj2 run89)));
    exact (owned_interp_terminal s9 (proj1 (proj2 run89)) eq_refl)|].
  apply sbisim_ret; constructor.
  split; [reflexivity|split; [reflexivity|]].
  split; intros [|[|[|a]]]; reflexivity.
Qed.


#[local] Instance owned_result_rel_Equivalence : Equivalence owned_result_rel.
Proof.
  split.
  - intros [s x]; repeat split; reflexivity.
  - intros [s x] [s' x'] (H1 & H2 & [Ha Hb]); repeat split; try (symmetry; assumption);
      intro a; [rewrite (Ha a)|rewrite (Hb a)]; reflexivity.
  - intros [s x] [s' x'] [s'' x''] (H1 & H2 & [Ha Hb]) (H1' & H2' & [Ha' Hb']);
      repeat split; try (etransitivity; eassumption);
      intro a; [rewrite (Ha a)|rewrite (Hb a)]; auto.
Qed.

#[local] Instance simL_result_Symmetric :
  Symmetric (simL (E := writerE (CSLObs (nat * nat))) event_eq owned_result_rel).
Proof. intros l l' []; constructor; cbn [event_eq] in *; symmetry; assumption. Qed.

#[local] Instance simL_result_Transitive :
  Transitive (simL (E := writerE (CSLObs (nat * nat))) event_eq owned_result_rel).
Proof.
  intros l1 l2 l3 H1 H2; destruct H1; dependent destruction H2; constructor;
    cbn [event_eq] in *; etransitivity; eassumption.
Qed.

(** The original runner, through [owned_fork_runner], has the same trace. *)
Theorem fork_run_nd_trace :
  sbisim (simL event_eq owned_result_rel) (run_nd (CBind (CFork fchild) fk) (hC ⊎ hP, (ctx0, 0))) ftrace.
Proof.
  eapply finite_trace_runner;
    [symmetry; exact (owned_fork_runner fchild fk hC hP ctx0 0)|exact ferase].
Qed.

(** The original trace, read from the target side. *)
Lemma ftrace_run_nd :
  sbisim (simL event_eq owned_result_rel) ftrace (run_nd (CBind (CFork fchild) fk) (hC ⊎ hP, (ctx0, 0))).
Proof. symmetry; exact fork_run_nd_trace. Qed.


(** ** Observation projection *)

(** Both lineages' first emissions carry local index 0 in their projections
    ([run23], [run78]); globally the child's is index 1, reconstructed from
    both counts. *)
Lemma emit_counters :
  global_count s2 = oc_base s2 + oc_count s2 Child + oc_count s2 Parent /\ global_count s2 = 0 /\
  global_count s7 = oc_base s7 + oc_count s7 Child + oc_count s7 Parent /\ global_count s7 = 1 /\
  local_state Child s9 = (hC', (ctx0, 1)) /\ local_state Parent s9 = (hP', (ctx0, 1)) /\
  snd (joined_state s9) = (ctx0, 2).
Proof. repeat split. Qed.
(** ** Read-only context *)

Definition ctxx : Ctx.Ctx := (("x"%string, 3) :: List.nil)%list.
Definition pe : CProg unit := CBind (CEval (CVar "x"%string)) (fun _ => CRet tt).

Lemma denote_var_bind name (next : nat -> CProg unit) :
  denote (CBind (CEval (CVar name)) next) ≅
    Vis (inr1 (inr1 (inr1 (inl1 Get))) : CEff Ctx.Ctx) (fun ctx =>
      match lookup name ctx with
      | Some v => Vis (inl1 Yield : CEff unit) (fun _ => denote (next v))
      | None => Stuck
      end).
Proof.
  unfold denote; cbn [denote_flow]; rewrite !bind_bind, source_raw_var.
  unfold source_get, CTree.trigger; rewrite bind_vis; step; constructor; intro ctx.
  rewrite bind_ret_l; match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end; [|reflexivity].
  step; constructor; intros []; rewrite bind_ret_l; reflexivity.
Qed.

(** The original runner performs the same read-then-yield. *)
Lemma var_run_nd :
  run_nd pe (managed_empty, (ctxx, 0)) ~
    interp_schedule_nd sh 1 [denote (CRet tt)] None (managed_empty, (ctxx, 0)).
Proof.
  rewrite run_nd_unfold.
  rewrite (interp_schedule_nd_equ sh 1 _
             ([denote pe] @ Fin.F1 := (denote_exp (CVar "x"%string) >>= fun _ => denote (CRet tt)))).
  - exact (interp_nd_var 0 [denote pe] Fin.F1 "x"%string 3 (fun _ => denote (CRet tt)) (managed_empty, (ctxx, 0)) eq_refl).
  - intro j; destruct (fin_case 0 j) as [->|[j' ->]]; [|inversion j'].
    cbn -[denote denote_exp]; unfold denote, pe; cbn [denote_flow]; rewrite !bind_bind.
    apply equ_clo_bind_eq; intro v; rewrite !bind_ret_l; reflexivity.
Qed.

(** A missing variable is stuck after the read in the original runner. *)
Lemma var_missing_run_nd :
  run_nd pe (managed_empty, (ctx0, 0)) ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  rewrite run_nd_unfold.
  rewrite (interp_schedule_nd_equ sh 1 _
             ([denote pe] @ Fin.F1 := (denote_exp (CVar "x"%string) >>= fun _ => denote (CRet tt)))).
  - apply interp_nd_var_missing; reflexivity.
  - intro j; destruct (fin_case 0 j) as [->|[j' ->]]; [|inversion j'].
    cbn -[denote denote_exp]; unfold denote, pe; cbn [denote_flow]; rewrite !bind_bind.
    apply equ_clo_bind_eq; intro v; rewrite !bind_ret_l; reflexivity.
Qed.

(** The continuation observes the value returned by [Get], not just its clock. *)
Definition pe_value : CProg unit :=
  CBind (CEval (CVar "x"%string)) (fun v => CEmit 9 v).

Lemma var_value_run_nd_yield :
  run_nd pe_value (managed_empty, (ctxx, 0)) ~
    interp_schedule_nd sh 1 [denote (CEmit 9 3)] None (managed_empty, (ctxx, 0)).
Proof.
  rewrite run_nd_unfold.
  rewrite (interp_schedule_nd_equ sh 1 _
    ([denote pe_value] @ Fin.F1 :=
      (denote_exp (CVar "x"%string) >>= fun v => denote (CEmit 9 v)))).
  - exact (interp_nd_var 0 [denote pe_value] Fin.F1 "x"%string 3
      (fun v => denote (CEmit 9 v)) (managed_empty, (ctxx, 0)) eq_refl).
  - intro j; destruct (fin_case 0 j) as [->|[j' ->]]; [|inversion j'].
    cbn -[denote denote_exp]; unfold denote, pe_value; cbn [denote_flow]; rewrite !bind_bind.
    apply equ_clo_bind_eq; intro v; rewrite !bind_ret_l; reflexivity.
Qed.

(** Exactly one scheduler selection occurs after the implicit yield, before
    [(9,3)@0]; the context is retained and only the counter advances. *)
Lemma var_value_run_nd_trace :
  run_nd pe_value (managed_empty, (ctxx, 0)) ~
    (brS (branchn 1) (fun _ =>
      Vis (Log (CSLEmit (stamp (9, 3) 0) : CSLObs (nat * nat)))
        (fun _ => Ret ((managed_empty, (ctxx, 1)), tt)))
      : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  rewrite var_value_run_nd_yield, interp_schedule_nd_select.
  apply sbisim_br_id; intro j.
  destruct (fin_case 0 j) as [->|[j' ->]]; [|inversion j'].
  apply sbisim_step; [constructor|].
  lazymatch goal with |- _ ~ ?rhs =>
  change (interp_schedule_nd sh 1
    ([denote (CEmit 9 3)] @ Fin.F1 := (denote_flow (CEmit 9 3);; Ret tt))
    (Some Fin.F1) (managed_empty, (ctxx, 0)) ~ rhs)
  end.
  rewrite interp_nd_source_emit_log.
  unfold log, CTree.trigger; rewrite bind_vis.
  apply sbisim_vis_id; intros []; split; [|constructor].
  rewrite bind_ret_l.
  rewrite (interp_schedule_nd_ret sh 0 _ Fin.F1 _) by reflexivity.
  rewrite interp_schedule_nd_empty; reflexivity.
Qed.

Lemma var_value_missing_run_nd :
  run_nd pe_value (managed_empty, (ctx0, 0)) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  rewrite run_nd_unfold.
  rewrite (interp_schedule_nd_equ sh 1 _
    ([denote pe_value] @ Fin.F1 :=
      (denote_exp (CVar "x"%string) >>= fun v => denote (CEmit 9 v)))).
  - apply interp_nd_var_missing; reflexivity.
  - intro j; destruct (fin_case 0 j) as [->|[j' ->]]; [|inversion j'].
    cbn -[denote denote_exp]; unfold denote, pe_value; cbn [denote_flow]; rewrite !bind_bind.
    apply equ_clo_bind_eq; intro v; rewrite !bind_ret_l; reflexivity.
Qed.

Lemma var_value_missing_raw_stuck :
  is_stuck (run_nd pe_value (managed_empty, (ctx0, 0))).
Proof. rewrite var_value_missing_run_nd; apply Stuck_is_stuck. Qed.

(** ** Allocation and context writes are outside the component fragment *)

Lemma assign_rejected : ~ component_ok (CAssign "x"%string (CLit 1)).
Proof. intro H; cbn in H; destruct H as (_ & _ & H); exact (H ctx0). Qed.

(** Rejection does not change the original runner's context-write semantics. *)
Definition assigned_ctx : Ctx.Ctx := add "x"%string 1 ctx0.

Lemma assign_run_nd_trace memory base :
  run_nd (CAssign "x"%string (CLit 1)) (memory, (ctx0, base)) ~
    (Vis (Log (CSLCtx assigned_ctx : CSLObs (nat * nat)))
      (fun _ => Ret ((memory, (assigned_ctx, base)), tt))
      : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  rewrite run_nd_unfold.
  rewrite (interp_schedule_nd_equ sh 1 _
    ([Ret tt] @ Fin.F1 :=
      (source_get >>= fun ctx => source_put (add "x"%string 1 ctx) >>= fun _ => Ret tt))
    (Some Fin.F1) (memory, (ctx0, base))
    (cons_pool_equ _ _ _ _ (denote_assign_lit "x"%string 1) (pool_equ_refl _))).
  rewrite interp_nd_get_ctx; cbv beta.
  rewrite interp_nd_put_ctx.
  unfold log, CTree.trigger; rewrite bind_vis.
  apply sbisim_vis_id; intros []; split; [|constructor].
  rewrite bind_ret_l.
  rewrite (interp_schedule_nd_ret sh 0 _ Fin.F1 _) by reflexivity.
  rewrite interp_schedule_nd_empty; reflexivity.
Qed.

Lemma assign_result memory base :
  lookup "x"%string (csl_context (memory, (assigned_ctx, base))) = Some 1 /\
  csl_memory (memory, (assigned_ctx, base)) = memory /\
  csl_counter (memory, (assigned_ctx, base)) = base.
Proof. repeat split. Qed.

Lemma assign_original_return :
  <( {run_nd (CAssign "x"%string (CLit 1)) (hC, (ctx0, 0))}, World.Pure |=R
    ⊤ AU ret {fun '(s, _) _ =>
      lookup "x"%string (csl_context s) = Some 1 /\
      csl_memory s = hC /\ csl_counter s = 0} )>.
Proof.
  apply (au_csl_nd_assign_lit (b:=true)).
  - apply ticl_now; split; [exact I|constructor].
  - apply ret_ret; [constructor|exact (assign_result hC 0)].
Qed.

Lemma alloc_rejected : ~ component_ok (CAlloc 1).
Proof. intro H; exact H. Qed.

(** First fit is absolute: alone, the allocator returns 1; with cell 1
    framed in, it returns 2. *)
Lemma alloc_isolated :
  heap_handler (F := writerE (CSLObs (nat * nat))) (B := Bn) _ (HAlloc 1) (managed_empty, tt) ≅
    Ret ((managed_alloc managed_empty 1 1, tt), 1).
Proof.
  apply (heap_handler_alloc_first_guards hemp hemp 1 1 tt); try lia.
  - intros o O; reflexivity.
Qed.

Lemma alloc_framed :
  heap_handler (F := writerE (CSLObs (nat * nat))) (B := Bn) _ (HAlloc 1) (hC, tt) ≅
    Guard (Ret ((managed_alloc hC 2 1, tt), 2)).
Proof.
  apply (heap_handler_alloc_first_guards (hsingle 1 0) hemp 1 2 tt); try lia.
  - intros [|o] O; [reflexivity|lia].
  - intros j J1 J2 F; assert (j = 1) as -> by lia; specialize (F 0 ltac:(lia)); discriminate.
Qed.

End FiniteRegression.

(** * Original-TICL bridge regressions on the canonical trace *)
From TICL Require Import CTree.Logic.Trans CTree.Logic.CanStep CTree.Logic.AF CTree.Logic.EF
  CTree.Logic.Trace Logic.Congruence.

Module FiniteTiclRegression.
#[local] Unset Universe Polymorphism.
Import FiniteRegression CTreeNotations TICL.Logic.Semantics
  TICL.Logic.Syntax.TiclNotations VectorNotations CoCSLSyntax.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

Definition final_cells (r : SSig * unit) : Prop :=
  fst (csl_memory (fst r)) 1 = Some 1 /\
  fst (csl_memory (fst r)) 2 = Some 8.

Lemma final_cells_proper : Proper (owned_result_rel ==> iff) final_cells.
Proof.
  intros [s x] [s' x'] (_ & _ & [HD _]).
  unfold final_cells; cbn; rewrite (HD 1), (HD 2); reflexivity.
Qed.

Local Lemma ftrace_emit : ftrace ≅
  emit_list (CSLHeap (hC ⊎ hP') :: CSLEmit (stamp (0, 8) 0) :: List.nil)%list
    (brS (branchn 1) (fun _ =>
      emit_list (CSLHeap (hC' ⊎ hP') :: CSLEmit (stamp (1, 1) 1) :: List.nil)%list (Ret (sfinal, tt)))).
Proof.
  assert (Hbr : forall Y (c : Bn Y) (k k' : Y -> ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)),
    (forall y, k y ≅ k' y) -> brS c k ≅ brS c k')
    by (intros Y c k k' Hk; step; constructor; intro y; step; constructor; exact (Hk y)).
  unfold ftrace; rewrite emit_list_cons; apply vis_equ_node; intros [].
  rewrite emit_list_cons; apply vis_equ_node; intros [].
  apply Hbr; intros _.
  rewrite emit_list_cons; apply vis_equ_node; intros [].
  rewrite emit_list_cons; apply vis_equ_node; intros []; reflexivity.
Qed.

(** Both universal and existential eventual returns hold on the trace. *)
Local Lemma ftrace_f q :
  entails (SSig * unit) true
    (Cu q (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (fun r (_ : World (writerE (CSLObs (nat * nat)))) =>
      final_cells r))) ftrace World.Pure.
Proof.
  rewrite ftrace_emit; apply (f_emit_list (b:=true) q); [constructor|].
  cbn [after_logs].
  destruct q.
  - apply (au_brS (b:=true) _ _ Fin.F1); right; split; [csplit; auto with ticl|intros _].
    apply (f_emit_list (b:=true) Q_A); [constructor|].
    cleft; apply ret_ret; [constructor|split; reflexivity].
  - apply (eu_brS (b:=true)); right; split; [csplit; auto with ticl|exists Fin.F1].
    apply (f_emit_list (b:=true) Q_E); [constructor|].
    cleft; apply ret_ret; [constructor|split; reflexivity].
Qed.

(** The trace property transports to the original runner. *)
Local Lemma raw_f q :
  entails (SSig * unit) true
    (Cu q (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (fun r' (_ : World (writerE (CSLObs (nat * nat)))) =>
      exists r, owned_result_rel r r' /\ final_cells r)))
    (run_nd (CBind (CFork fchild) fk) (hC ⊎ hP, (ctx0, 0))) World.Pure.
Proof.
  pose proof (ticl_csim true event_eq owned_result_rel _
    (conj event_eq_right_unique owned_result_rel_right_unique) _ _ _ _
    (sbisim_csim _ _ _ _ ftrace_run_nd) (SimPure _ _) (ftrace_f q)) as H.
  apply (proj1 (framer_event_eq _ true _ _ _ _)) in H; exact H.
Qed.

Local Lemma final_rel r' (w : World (writerE (CSLObs (nat * nat)))) :
  (exists r, owned_result_rel r r' /\ final_cells r) -> final_cells r'.
Proof. intros (r & R & F); exact (proj1 (final_cells_proper r r' R) F). Qed.

Theorem finite_raw_af_done :
  auc (entails (SSig * unit) false (CNow (fun _ => True)))
    (fun _ wd => done_with (fun r _ => final_cells r) wd)
    (run_nd (CBind (CFork fchild) fk) (hC ⊎ hP, (ctx0, 0))) World.Pure.
Proof.
  eapply aur_done_mono; [exact final_rel|apply af_ret_done, raw_f].
Qed.

Theorem finite_raw_ef_done :
  euc (entails (SSig * unit) false (CNow (fun _ => True)))
    (fun _ wd => done_with (fun r _ => final_cells r) wd)
    (run_nd (CBind (CFork fchild) fk) (hC ⊎ hP, (ctx0, 0))) World.Pure.
Proof.
  eapply euc_mono_r; [|apply ef_ret_done, raw_f].
  intros t wd Hd; exact (done_with_mono _ _ final_rel wd Hd).
Qed.

Lemma finite_terminal_erasable : erasable s9.
Proof. exact (proj1 (proj2 run89)). Qed.

Theorem terminal_raw_value_transition :
  exists T,
    ktrans_ (owned_interp s9) World.Pure
      T (World.Done (joined_state s9, tt)) /\
        T ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  destruct (sbisim_trans_l _ _ _ _ (symmetry (owned_interp_terminal s9 finite_terminal_erasable eq_refl))
    (trans_ret (joined_state s9, tt))) as (T & Ht & Hs).
  exists T; split; [apply KtransDone; exact Ht|symmetry; exact Hs].
Qed.

Theorem terminal_not_raw_done :
  ~ done_with (E := writerE (CSLObs (nat * nat)))
      (fun (r : SSig * unit) _ => final_cells r) World.Pure.
Proof. intro H; inversion H. Qed.

Theorem terminal_raw_af_done :
  auc (entails (SSig * unit) false (CNow (fun _ => True)))
    (fun _ wd => done_with (fun r _ => final_cells r) wd)
    (owned_interp s9) World.Pure.
Proof.
  apply af_ret_done.
  rewrite (owned_interp_terminal s9 finite_terminal_erasable eq_refl).
  cleft; apply ret_ret; [constructor|split; reflexivity].
Qed.

End FiniteTiclRegression.

Module SilentReadTiclRegression.
Import CTreeNotations TICL.Logic.Semantics TICL.Logic.Syntax.TiclNotations
  VectorNotations CoCSLSyntax.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

Definition read_loop : CProg unit :=
  CUntilNone (CBind (CRead 2) (fun _ => CoCSLSyntax.CRet (Some tt : option unit))).
Definition read_heap : ManagedHeap := (hsingle 2 8, hemp).
Definition read_initial : OwnedCfg :=
  init_owned (CoCSLSyntax.CRet tt) read_loop managed_empty read_heap List.nil 0.
Definition read_alone : OwnedCfg := init_local Parent read_loop read_heap List.nil 0 true.
Definition read_head : thread sE Bn :=
  Vis (inr1 (inr1 (inl1 (HRead 2))) : CEff nat)
    (fun _ => Guard (denote read_loop)).

Lemma read_loop_unfold : denote read_loop ≅ read_head.
Proof.
  unfold denote at 1, read_loop; rewrite source_raw_until, source_raw_bind,
    source_raw_read_head.
  unfold read_head; apply vis_equ_node; intro x.
  rewrite source_raw_ret; reflexivity.
Qed.

Lemma read_admissible :
  admissible (CoCSLSyntax.CRet tt) read_loop managed_empty read_heap List.nil 0.
Proof.
  apply admissible_intro.
  - apply managed_wf_empty.
  - apply managed_wf_preallocated.
  - split; intro a; left; reflexivity.
  - exact I.
  - cbn; split; [exact I|intro; exact I].
  - exact I.
  - cbn; split; [discriminate|intro; exact I].
Qed.

Theorem read_loop_projection : owned_equ (project Parent read_initial) read_alone.
Proof. apply project_init_parent. Qed.

(** A successful read keeps every field; the continuation guards back to the
    same source loop. *)
Definition read_again : OwnedCfg := set_pool read_initial
  (mk_pool 2 [denote (CoCSLSyntax.CRet tt); Guard (denote read_loop)]
    [Child; Parent] (Some (Fin.FS Fin.F1))).

Lemma read_first_stutter : owned_stutter read_initial read_again.
Proof.
  pose proof (admissible_erasable _ _ _ _ _ _ read_admissible) as He.
  exact (owned_stutter_prim read_initial 1
    [denote (CoCSLSyntax.CRet tt); denote read_loop] [Child; Parent] (Fin.FS Fin.F1)
    (inl1 (HRead 2)) (fun _ => Guard (denote read_loop)) 8 read_initial
    He eq_refl (ex_intro _ 0 read_loop_unfold) eq_refl).
Qed.

(** Every later read is silent and returns to [read_again]: the runner is a
    guard cycle. *)
Theorem read_loop_erasure_stuck : is_stuck (owned_interp read_initial).
Proof.
  pose proof read_first_stutter as (_ & Ha & Hs & _).
  assert (Hh : headed ([denote (CoCSLSyntax.CRet tt); Guard (denote read_loop)] $ Fin.FS Fin.F1)
    (Vis (inr1 (inr1 (inl1 (HRead 2))) : CEff nat) (fun _ => Guard (denote read_loop)))).
  { exists 1; cbn [guards]; apply guard_equ_node, read_loop_unfold. }
  destruct (owned_interp_prim read_again 1 _ [Child; Parent] (Fin.FS Fin.F1)
    (inl1 (HRead 2)) _ None 8 read_again Ha eq_refl Hh eq_refl) as (m & Hm).
  change (owned_interp read_again ≅ guards m (guards 2 (owned_interp read_again))) in Hm.
  rewrite <- guards_add, Nat.add_comm in Hm.
  apply guards_fixed_spin in Hm.
  intros l T Ht; destruct (sbisim_trans_l _ _ _ _ Hs Ht) as (U & HU & _).
  rewrite Hm in HU; eapply spin_is_stuck; exact HU.
Qed.

Theorem read_loop_erasure_no_ag :
  ~ <( {owned_interp read_initial}, World.Pure |=L AG ⊤ )>.
Proof.
  intro H; cdestruct H; destruct Hs as (T & w & Ht).
  apply ktrans_trans in Ht as (l & Ht & _); exact (read_loop_erasure_stuck l T Ht).
Qed.

Theorem read_loop_original_stuck :
  is_stuck (run_nd (CBind (CFork (CoCSLSyntax.CRet tt)) (fun _ => read_loop))
    (managed_empty ⊎ read_heap, (List.nil, 0))).
Proof.
  pose proof (owned_fork_runner (CoCSLSyntax.CRet tt) (fun _ => read_loop)
    managed_empty read_heap List.nil 0) as Hsb.
  step in Hsb; destruct Hsb as [_ Hb]; cbn in Hb.
  intros l T Ht; destruct (Hb l T Ht) as (l' & T' & Ht' & _ & _).
  exact (read_loop_erasure_stuck l' T' Ht').
Qed.

Theorem read_loop_original_no_ag :
  ~ <( {run_nd (CBind (CFork (CoCSLSyntax.CRet tt)) (fun _ => read_loop))
    (managed_empty ⊎ read_heap, (List.nil, 0))}, World.Pure |=L AG ⊤ )>.
Proof.
  intro H; cdestruct H; destruct Hs as (T & w & Ht).
  apply ktrans_trans in Ht as (l & Ht & _); exact (read_loop_original_stuck l T Ht).
Qed.

End SilentReadTiclRegression.
