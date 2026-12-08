(** * Source admission for CoCSL owned components. *)

From TICL Require Export CTree.Interp.CSL.Owned Lang.CoCSL.Frame.
From Stdlib Require Import List Lia Arith.PeanoNat Fin Vector Relations
  Classes.Morphisms Classes.RelationClasses Program.Equality.
From Coinduction Require Import all.
From TICL Require Import
  CTree.Core
  CTree.Events.Yield
  CTree.Events.Writer
  CTree.Interp.State.Mod
  CTree.Interp.Refine
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.SBisim
  CTree.Interp.Yield.Nondeterministic
  CTree.Interp.Yield.Frame
  Logic.Simulation
  CTree.Logic.Sim
  Utils.Vectors
  Utils.Pcm.

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

Definition init_owned (child parent : CProg unit) (h h' : ManagedHeap)
  (ctx : Ctx.Ctx) (base : nat) : OwnedCfg :=
  init_owned_threads (denote child) (denote parent) h h' ctx base.

Definition init_local (i : side) (p : CProg unit) (h : ManagedHeap)
  (ctx : Ctx.Ctx) (base : nat) (focused : bool) : OwnedCfg :=
  init_local_thread i (denote p) h ctx base focused.

Definition component_ok {A} (p : CProg A) : Prop := prog_ok (okE_thread component_event_ok) p.

Definition admissible (child parent : CProg unit) (h h' : ManagedHeap) (ctx : Ctx.Ctx) (base : nat)
  : Prop :=
  managed_wf h /\ managed_wf h' /\ h # h' /\
  component_ok child /\ component_ok parent /\
  confined h (denote child) /\ confined h' (denote parent).

Lemma project_init_child child parent h h' ctx base :
  owned_equ (project Child (init_owned child parent h h' ctx base))
    (init_local Child child h ctx base false).
Proof. apply project_init_threads_child. Qed.

Lemma project_init_parent child parent h h' ctx base :
  owned_equ (project Parent (init_owned child parent h h' ctx base))
    (init_local Parent parent h' ctx base true).
Proof. apply project_init_threads_parent. Qed.

Lemma init_owned_wf child parent h h' ctx base :
  managed_wf h -> managed_wf h' -> h # h' -> owned_wf (init_owned child parent h h' ctx base).
Proof. apply init_owned_threads_wf. Qed.

Fixpoint addr_ok (r : ManagedHeap) {A} (p : CProg A) : Prop :=
  match p with
  | CRead a => fst r a <> None
  | CWrite a _ => fst r a <> None
  | CFree b => b = 0 \/ snd r b <> None
  | CCAS (CLit a) _ _ => fst r a <> None
  | CCAS _ _ _ => False
  | CFork body => addr_ok r body
  | CBind body next => addr_ok r body /\ forall x, addr_ok r (next x)
  | CUntilNone body => addr_ok r body
  | CIf _ yes no => addr_ok r yes /\ addr_ok r no
  | CWhile _ body => addr_ok r body
  | _ => True
  end.

Local Ltac fr_trig :=
  unfold heap_read, heap_write, heap_free, heap_cas, heap_alloc, source_get, source_put,
    source_yield, source_fork, CTree.trigger;
  apply fr_vis; [cbn; first [exact I|assumption]|intro; apply fr_ret].

Local Lemma exp_framable r e : Framable (okE_thread (addr_okE r)) (denote_exp e).
Proof.
  apply denote_exp_framable.
  induction e; cbn; repeat split; assumption.
Qed.

Local Lemma addr_ok_framable r {A} (p : CProg A) :
  addr_ok r p -> Framable (okE_thread (addr_okE r)) (denote_flow p).
Proof.
  induction p as [a|a v|q v| |body IH|A x|A B body IH next IHnext|A body IH|size|base
    |a expected desired|e|name e|A test yes IHyes no IHno|test body IH];
    cbn [denote_flow addr_ok]; intro Hp.
  - apply framable_bind; [fr_trig|intro x; apply fr_ret].
  - apply framable_bind; [fr_trig|intros []; apply fr_ret].
  - apply framable_bind; [fr_trig|intros []; apply fr_ret].
  - apply framable_bind; [fr_trig|intros []; apply fr_ret].
  - apply framable_bind; [fr_trig|].
    intros []; cbn.
    + apply framable_bind; [exact (IH Hp)|intro flow; apply fr_ret].
    + apply fr_ret.
  - apply fr_ret.
  - destruct Hp as [Hb Hn].
    apply framable_bind; [exact (IH Hb)|].
    intros [x|]; [apply IHnext, Hn|apply fr_ret].
  - apply framable_iter; intros [].
    apply framable_bind; [exact (IH Hp)|].
    intros [[x|]|]; apply fr_ret.
  - apply framable_bind; [fr_trig|intro a; apply fr_ret].
  - apply framable_bind; [fr_trig|intros []; apply fr_ret].
  - destruct a as [|a| | |]; try contradiction; cbn [denote_exp].
    eapply framable_equ; [symmetry; apply bind_ret_l|].
    apply framable_bind; [apply exp_framable|intro old].
    apply framable_bind; [apply exp_framable|intro value].
    apply framable_bind; [fr_trig|intro b; apply fr_ret].
  - apply framable_bind; [apply exp_framable|intro v; apply fr_ret].
  - apply framable_bind; [apply exp_framable|intro v].
    apply framable_bind; [fr_trig|].
    intro ctx; apply framable_bind; [fr_trig|intros []; apply fr_ret].
  - destruct Hp as [Hy Hn].
    apply framable_bind; [apply exp_framable|intro v].
    destruct (CoCSLSyntax.is_true v); auto.
  - apply framable_iter; intros [].
    apply framable_bind; [apply exp_framable|intro v].
    destruct (CoCSLSyntax.is_true v); [|apply fr_ret].
    apply framable_bind; [exact (IH Hp)|].
    intros [[]|]; apply fr_ret.
Qed.

Lemma addr_ok_confined r (p : CProg unit) : addr_ok r p -> confined r (denote p).
Proof.
  intro Hp; unfold confined, denote.
  apply framable_bind; [apply addr_ok_framable, Hp|intro; apply fr_ret].
Qed.

Lemma admissible_intro child parent h h' ctx base :
  managed_wf h -> managed_wf h' -> h # h' ->
  component_ok child -> component_ok parent ->
  addr_ok h child -> addr_ok h' parent ->
  admissible child parent h h' ctx base.
Proof.
  intros; do 5 (split; [assumption|]); split; apply addr_ok_confined; assumption.
Qed.

Local Lemma denote_thread_ok p : component_ok p -> Framable (okE_thread component_event_ok) (denote p) /\ BranchFree (denote p).
Proof.
  intro Hp; split; [|apply denote_branchfree].
  unfold denote; apply framable_bind; [apply denote_flow_framable, Hp|intro; apply fr_ret].
Qed.

Lemma admissible_erasable child parent h h' ctx base :
  admissible child parent h h' ctx base -> erasable (init_owned child parent h h' ctx base).
Proof.
  intros (Wh & Wh' & D & Oc & Op & Cc & Cp).
  destruct (denote_thread_ok child Oc) as [Fc Bc].
  destruct (denote_thread_ok parent Op) as [Fp Bp].
  split; [apply init_owned_wf; assumption|split; [|split]].
  - apply pool_framable_cons; [exact Fc|].
    apply pool_framable_cons; [exact Fp|intro i; inversion i].
  - apply pool_branchfree_cons; [exact Bc|].
    apply pool_branchfree_cons; [exact Bp|intro i; inversion i].
  - intro j; dependent destruction j; [exact Cc|].
    dependent destruction j; [exact Cp|inversion j].
Qed.

(** Every slot of a pool of denoted, admitted programs is erasable. *)
Lemma erasable_denote_pool c :
  owned_wf c ->
  (forall j, exists p : CProg unit,
     (tp_threads (oc_pool c) $ j) ≅ denote p /\ component_ok p /\
     addr_ok (oc_anchor c (tp_tags (oc_pool c) $ j)) p) ->
  erasable c.
Proof.
  intros W H; split; [exact W|split; [|split]]; intro j; destruct (H j) as (p & E & Hp & Ha).
  - eapply framable_equ; [symmetry; exact E|exact (proj1 (denote_thread_ok p Hp))].
  - rewrite E; exact (proj2 (denote_thread_ok p Hp)).
  - eapply confined_equ; [symmetry; exact E|apply addr_ok_confined, Ha].
Qed.

From TICL Require Import Lang.CoCSL.Sequential.

Theorem owned_fork_runner (child : CProg unit) (k : unit -> CProg unit) h h' ctx base :
  owned_interp (init_owned child (k tt) h h' ctx base) ~
  run_nd (CBind (CFork child) k) (h ⊎ h', (ctx, base)).
Proof.
  rewrite run_nd_fork_bind.
  unfold owned_interp, init_owned, init_owned_threads, joined_state, joined_heap, global_count.
  cbn; rewrite !Nat.add_0_r; reflexivity.
Qed.

