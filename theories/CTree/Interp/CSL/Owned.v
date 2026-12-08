(** * Ownership of CSL thread pools and the canonical runner.

    A forked CoCSL program after its outer fork is a pool whose slots are
    tagged with the lineage ([Child] or [Parent]) that owns them.  Each
    lineage owns a disjoint [ManagedHeap] reserved at the fork (its immutable
    [oc_anchor]) and its current heap and emission count.  The variable
    context is shared and read-only here.

    [owned_interp] runs a configuration with the canonical ND scheduler of
    [CTree.Interp.Yield.Mod] over the joined heap; [project] keeps exactly one
    lineage, in its original order.  Every raw transition of [owned_interp] is
    a stutter or a move of one lineage ([owned_trans_forward]), and every raw
    transition of a ready lineage's projection is such a move
    ([owned_local_lift]). *)

From TICL Require Export CTree.Interp.CSL.Frame.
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
From TICL Require Import CTree.Trace CTree.Logic.Trace CTree.Logic.Trans
  Logic.World Logic.Setoid Logic.Semantics.

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

(** ** Lineages *)

Inductive side := Child | Parent.

Definition side_eq_dec (a b : side) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition side_eqb (a b : side) : bool :=
  match a, b with Child, Child | Parent, Parent => true | _, _ => false end.

Lemma side_eqb_spec a b : side_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; intuition congruence. Qed.

Definition other (i : side) : side := match i with Child => Parent | Parent => Child end.

(** Overwrite one lineage's field. *)
Definition side_upd {A} (f : side -> A) (i : side) (x : A) : side -> A :=
  fun j => if side_eqb j i then x else f j.

(** Keep one lineage's field and reset the other to [d]. *)
Definition side_only {A} (f : side -> A) (i : side) (d : A) : side -> A :=
  fun j => if side_eqb j i then f j else d.

(** ** Pools and configurations *)

Record TaggedPool := {
  tp_size : nat;
  tp_threads : pool sE Bn tp_size;
  tp_tags : Vector.t side tp_size;
  tp_focus : option (Fin.t tp_size)
}.

Record OwnedCfg := {
  oc_pool : TaggedPool;
  oc_anchor : side -> ManagedHeap;
  oc_heap : side -> ManagedHeap;
  oc_ctx : Ctx.Ctx;
  oc_base : nat;
  oc_count : side -> nat
}.

Definition mk_pool n (v : pool sE Bn n) (g : Vector.t side n) (f : option (Fin.t n)) : TaggedPool :=
  {| tp_size := n; tp_threads := v; tp_tags := g; tp_focus := f |}.

Definition set_pool (c : OwnedCfg) (p : TaggedPool) : OwnedCfg :=
  {| oc_pool := p; oc_anchor := oc_anchor c; oc_heap := oc_heap c; oc_ctx := oc_ctx c;
     oc_base := oc_base c; oc_count := oc_count c |}.

Definition set_heap (c : OwnedCfg) (i : side) (m : ManagedHeap) : OwnedCfg :=
  {| oc_pool := oc_pool c; oc_anchor := oc_anchor c; oc_heap := side_upd (oc_heap c) i m;
     oc_ctx := oc_ctx c; oc_base := oc_base c; oc_count := oc_count c |}.

(** Emission advances only the owner's count. *)
Definition emit_cfg (c : OwnedCfg) (i : side) : OwnedCfg :=
  {| oc_pool := oc_pool c; oc_anchor := oc_anchor c; oc_heap := oc_heap c;
     oc_ctx := oc_ctx c; oc_base := oc_base c;
     oc_count := side_upd (oc_count c) i (S (oc_count c i)) |}.

Definition global_count (c : OwnedCfg) : nat :=
  oc_base c + oc_count c Child + oc_count c Parent.

(** The state one lineage sees, and the state the original runner sees. *)
Definition local_state (i : side) (c : OwnedCfg) : SSig :=
  (oc_heap c i, (oc_ctx c, oc_base c + oc_count c i)).

Definition joined_heap (c : OwnedCfg) : ManagedHeap := oc_heap c Child ⊎ oc_heap c Parent.

Definition joined_state (c : OwnedCfg) : SSig :=
  (joined_heap c, (oc_ctx c, global_count c)).


(** A thread reaches the non-guard head [u] after finitely many guards. *)
Definition headed (t u : thread sE Bn) : Prop := exists n, t ≅ guards n u.


(** ** Initial configurations *)

(** The state after the outer fork: child slot first, parent focused. *)
Definition init_owned_threads (child parent : thread sE Bn)
  (h h' : ManagedHeap) (ctx : Ctx.Ctx) (base : nat) : OwnedCfg :=
  let hs := fun i => match i with Child => h | Parent => h' end in
  {| oc_pool := mk_pool 2 [child; parent]%vector [Child; Parent]%vector
       (Some (Fin.FS Fin.F1));
     oc_anchor := hs; oc_heap := hs; oc_ctx := ctx; oc_base := base;
     oc_count := fun _ => 0 |}.

(** A standalone singleton lineage, focused or awaiting selection. *)
Definition init_local_thread (i : side) (t : thread sE Bn)
  (h : ManagedHeap) (ctx : Ctx.Ctx) (base : nat) (focused : bool) : OwnedCfg :=
  let hs := side_only (fun _ => h) i managed_empty in
  {| oc_pool := mk_pool 1 [t]%vector [i]%vector
       (if focused then Some Fin.F1 else None);
     oc_anchor := hs; oc_heap := hs; oc_ctx := ctx; oc_base := base;
     oc_count := fun _ => 0 |}.

(** ** Projection onto one lineage *)

Definition fin_nat {n} (j : Fin.t n) : nat := proj1_sig (Fin.to_nat j).

Definition tp_slots (p : TaggedPool) : list (thread sE Bn * side) :=
  List.combine (Vector.to_list (tp_threads p)) (Vector.to_list (tp_tags p)).

Definition owned_by (i : side) (s : thread sE Bn * side) : bool := side_eqb (snd s) i.

Definition proj_indices (i : side) (p : TaggedPool) : list (Fin.t (tp_size p)) :=
  List.filter (fun j => side_eqb (tp_tags p $ j) i) (fin_all (tp_size p)).

Definition proj_slots (i : side) (p : TaggedPool) : list (thread sE Bn * side) :=
  List.map (fun j => (tp_threads p $ j, tp_tags p $ j)) (proj_indices i p).

Lemma tp_slots_indices p :
  List.map (fun j => (tp_threads p $ j, tp_tags p $ j)) (fin_all (tp_size p)) = tp_slots p.
Proof.
  destruct p as [n v g f]; unfold tp_slots; cbn [tp_threads tp_tags tp_size]; clear f.
  revert g; induction v as [|x n v IH]; intros g; dependent destruction g; [reflexivity|].
  rewrite !Vector.to_list_cons; cbn [fin_all List.map List.combine].
  rewrite List.map_map; f_equal; apply IH.
Qed.

Lemma proj_slots_filter i p : proj_slots i p = List.filter (owned_by i) (tp_slots p).
Proof.
  rewrite <- tp_slots_indices; unfold proj_slots, proj_indices.
  rewrite List.filter_map_swap; reflexivity.
Qed.

Lemma vector_to_list_length {A n} (v : Vector.t A n) : List.length (Vector.to_list v) = n.
Proof.
  induction v as [|x n v IH]; [reflexivity|].
  rewrite Vector.to_list_cons; cbn; now rewrite IH.
Qed.

Lemma vector_to_list_nth_error {A n} (v : Vector.t A n) (j : Fin.t n) :
  List.nth_error (Vector.to_list v) (fin_nat j) = Some (v $ j).
Proof.
  induction v as [|x n v IH]; [inversion j|].
  dependent destruction j; rewrite Vector.to_list_cons; [reflexivity|].
  unfold fin_nat in *; cbn; destruct (Fin.to_nat j) as [k Hk] eqn:Hj; cbn.
  specialize (IH j); rewrite Hj in IH; exact IH.
Qed.

Lemma nth_error_combine_some {A B} (l : list A) (l' : list B) k x y :
  List.nth_error l k = Some x -> List.nth_error l' k = Some y ->
  List.nth_error (List.combine l l') k = Some (x, y).
Proof.
  revert l' k; induction l as [|a l IH]; intros [|b l'] [|k] H H'; cbn in *;
    try discriminate; try congruence.
  apply IH; assumption.
Qed.

Lemma tp_slots_nth_error (p : TaggedPool) (j : Fin.t (tp_size p)) :
  List.nth_error (tp_slots p) (fin_nat j) = Some (tp_threads p $ j, tp_tags p $ j).
Proof.
  unfold tp_slots; apply nth_error_combine_some; apply vector_to_list_nth_error.
Qed.

Lemma filter_firstn_lt {A} (p : A -> bool) (l : list A) k x :
  List.nth_error l k = Some x -> p x = true ->
  List.length (List.filter p (List.firstn k l)) < List.length (List.filter p l).
Proof.
  revert k; induction l as [|a l IH]; intros [|k] Hn Hp; cbn in *; try discriminate.
  - injection Hn as ->; rewrite Hp; cbn; lia.
  - destruct (p a); cbn; [specialize (IH k Hn Hp); lia|exact (IH k Hn Hp)].
Qed.

Lemma owned_by_self (i : side) t : owned_by i (t, i) = true.
Proof. destruct i; reflexivity. Qed.

Lemma proj_pos_lt (i : side) (p : TaggedPool) (j : Fin.t (tp_size p)) :
  (tp_tags p $ j) = i ->
  List.length (List.filter (owned_by i) (List.firstn (fin_nat j) (tp_slots p))) <
    List.length (proj_slots i p).
Proof.
  intro Hj; rewrite proj_slots_filter.
  apply (filter_firstn_lt _ _ _ _ (tp_slots_nth_error p j)).
  rewrite Hj; apply owned_by_self.
Qed.

(** An owned focus is rebased to its rank among its lineage; a foreign focus
    is cleared. *)
Definition proj_focus (i : side) (p : TaggedPool) : option (Fin.t (List.length (proj_slots i p))) :=
  match tp_focus p with
  | Some j =>
      match side_eq_dec (tp_tags p $ j) i with
      | left H => Some (Fin.of_nat_lt (proj_pos_lt i p j H))
      | right _ => None
      end
  | None => None
  end.

Definition project_pool (i : side) (p : TaggedPool) : TaggedPool :=
  {| tp_size := List.length (proj_slots i p);
     tp_threads := Vector.map fst (Vector.of_list (proj_slots i p));
     tp_tags := Vector.map snd (Vector.of_list (proj_slots i p));
     tp_focus := proj_focus i p |}.

Definition project (i : side) (c : OwnedCfg) : OwnedCfg :=
  {| oc_pool := project_pool i (oc_pool c);
     oc_anchor := side_only (oc_anchor c) i managed_empty;
     oc_heap := side_only (oc_heap c) i managed_empty;
     oc_ctx := oc_ctx c;
     oc_base := oc_base c;
     oc_count := side_only (oc_count c) i 0 |}.


(** ** Configuration equivalence *)

Definition slot_equ (s s' : thread sE Bn * side) : Prop := fst s ≅ fst s' /\ snd s = snd s'.

Definition focus_nat (p : TaggedPool) : option nat := option_map fin_nat (tp_focus p).

Definition tp_equ (p q : TaggedPool) : Prop :=
  List.Forall2 slot_equ (tp_slots p) (tp_slots q) /\ focus_nat p = focus_nat q.

Definition owned_equ (c d : OwnedCfg) : Prop :=
  tp_equ (oc_pool c) (oc_pool d) /\
  (forall i, oc_anchor c i ≈ oc_anchor d i) /\
  (forall i, oc_heap c i ≈ oc_heap d i) /\
  oc_ctx c = oc_ctx d /\ oc_base c = oc_base d /\
  (forall i, oc_count c i = oc_count d i).


(** ** Ownership invariant *)

Definition support_le (m r : ManagedHeap) : Prop :=
  (forall a, fst m a <> None -> fst r a <> None) /\
  (forall b, snd m b <> None -> snd r b <> None).

Definition owned_wf (c : OwnedCfg) : Prop :=
  managed_wf (oc_heap c Child) /\ managed_wf (oc_heap c Parent) /\
  managed_wf (oc_anchor c Child) /\ managed_wf (oc_anchor c Parent) /\
  oc_anchor c Child # oc_anchor c Parent /\
  support_le (oc_heap c Child) (oc_anchor c Child) /\
  support_le (oc_heap c Parent) (oc_anchor c Parent) /\
  oc_heap c Child # oc_heap c Parent.

(** ** Admission *)

(** Components may not allocate (first fit is absolute) or write the shared
    context. *)
Definition component_event_ok : forall X, sE X -> Prop :=
  fun X e =>
    match e with
    | inl1 (HAlloc _) => False
    | inr1 (inl1 (Put _)) => False
    | _ => True
    end.

(** The address a pending primitive touches lies in reservation [r]. *)
Definition prim_addr_ok (r : ManagedHeap) {Y} (e : sE Y) : Prop :=
  match e with
  | inl1 he =>
      match he with
      | HRead a | HWrite a _ | HCAS a _ _ => fst r a <> None
      | HFree b => b = 0 \/ snd r b <> None
      | HAlloc _ => True
      end
  | inr1 _ => True
  end.


(** Primitive admission for one reservation. *)
Definition addr_okE (r : ManagedHeap) : forall Y, sE Y -> Prop := fun Y e => prim_addr_ok r e.

(** Every pending primitive of the thread, reachable or not, stays inside
    [r], whether or not it would succeed. *)
Definition confined (r : ManagedHeap) (t : thread sE Bn) : Prop :=
  Framable (okE_thread (addr_okE r)) t.

(** Returned states agree exactly except for extensional heap equality. *)
Definition owned_result_rel : relation (SSig * unit) :=
  fun '(s, x) '(s', x') => x = x' /\ snd s = snd s' /\ csl_memory s ≈ csl_memory s'.


(** ** Equivalence and transition congruence *)

Lemma Forall2_slot_refl l : List.Forall2 slot_equ l l.
Proof. induction l; constructor; [split; reflexivity|assumption]. Qed.

Lemma Forall2_slot_sym l l' : List.Forall2 slot_equ l l' -> List.Forall2 slot_equ l' l.
Proof.
  induction 1 as [|x y l l' [Ht Hs] _ IH]; constructor; [split; symmetry; assumption|exact IH].
Qed.

Lemma Forall2_slot_trans l1 l2 l3 :
  List.Forall2 slot_equ l1 l2 -> List.Forall2 slot_equ l2 l3 -> List.Forall2 slot_equ l1 l3.
Proof.
  intros H; revert l3; induction H as [|x y l l' Hxy _ IH]; intros l3 H3; [exact H3|].
  inversion H3 as [|? z ? l'' Hyz H3']; subst; constructor.
  - destruct Hxy, Hyz; split; etransitivity; eassumption.
  - apply IH, H3'.
Qed.

#[global] Instance owned_equ_Equivalence : Equivalence owned_equ.
Proof.
  split.
  - intros c; refine (conj (conj (Forall2_slot_refl _) eq_refl)
      (conj _ (conj _ (conj eq_refl (conj eq_refl _))))); intros i;
      first [apply peq_refl|reflexivity].
  - intros c d ((Hs & Hf) & Ea & Eh & Ex & Eb & Ec).
    refine (conj (conj (Forall2_slot_sym _ _ Hs) (eq_sym Hf))
      (conj _ (conj _ (conj (eq_sym Ex) (conj (eq_sym Eb) _))))); intros i.
    + apply peq_sym, Ea.
    + apply peq_sym, Eh.
    + symmetry; apply Ec.
  - intros c d e ((Hs & Hf) & Ea & Eh & Ex & Eb & Ec)
      ((Hs' & Hf') & Ea' & Eh' & Ex' & Eb' & Ec').
    refine (conj (conj (Forall2_slot_trans _ _ _ Hs Hs') (eq_trans Hf Hf'))
      (conj _ (conj _ (conj (eq_trans Ex Ex') (conj (eq_trans Eb Eb') _))))); intros i.
    + exact (peq_trans _ _ _ (Ea i) (Ea' i)).
    + exact (peq_trans _ _ _ (Eh i) (Eh' i)).
    + exact (eq_trans (Ec i) (Ec' i)).
Qed.

Lemma joined_heap_equ c d : owned_equ c d -> joined_heap c = joined_heap d.
Proof.
  intros (_ & _ & Hh & _); unfold joined_heap.
  rewrite (managed_heap_ext _ _ (Hh Child)), (managed_heap_ext _ _ (Hh Parent)).
  reflexivity.
Qed.

Lemma tp_slots_length p : List.length (tp_slots p) = tp_size p.
Proof. unfold tp_slots; rewrite List.length_combine, !vector_to_list_length; apply Nat.min_id. Qed.

Lemma project_size_partition c :
  tp_size (oc_pool (project Child c)) +
  tp_size (oc_pool (project Parent c)) = tp_size (oc_pool c).
Proof.
  change (List.length (proj_slots Child (oc_pool c)) +
    List.length (proj_slots Parent (oc_pool c)) = tp_size (oc_pool c)).
  rewrite !proj_slots_filter, <- tp_slots_length.
  induction (tp_slots (oc_pool c)) as [|[t i] l IH]; [reflexivity|].
  unfold owned_by in *; destruct i;
    cbn [List.filter side_eqb side_eq_dec snd List.length] in *; lia.
Qed.

Lemma tp_equ_size p q : tp_equ p q -> tp_size p = tp_size q.
Proof.
  intros [H _]; rewrite <- (tp_slots_length p), <- (tp_slots_length q).
  exact (List.Forall2_length H).
Qed.

Lemma slots_Forall2_iff n (v w : pool sE Bn n) (g g' : Vector.t side n) :
  List.Forall2 slot_equ (List.combine (Vector.to_list v) (Vector.to_list g))
    (List.combine (Vector.to_list w) (Vector.to_list g')) <->
  (forall j, (v $ j) ≅ (w $ j)) /\ g = g'.
Proof.
  revert w g g'; induction v as [|x n v IH]; intros w g g'.
  - dependent destruction w; dependent destruction g; dependent destruction g'.
    split; [intros _; split; [intros j; inversion j|reflexivity]|intros _; constructor].
  - dependent destruction w; dependent destruction g; dependent destruction g'.
    rewrite !Vector.to_list_cons; cbn [List.combine]; split.
    + intros H; inversion H as [|? ? ? ? [Ht Hs] Hr]; subst; cbn in Ht, Hs; subst.
      apply IH in Hr as [Hp <-]; split; [|reflexivity].
      intros j; dependent destruction j; [exact Ht|apply Hp].
    + intros [Hp Hg]; apply Vector.cons_inj in Hg as [<- <-]; constructor.
      * split; [exact (Hp Fin.F1)|reflexivity].
      * apply IH; split; [intros j; exact (Hp (Fin.FS j))|reflexivity].
Qed.

Lemma tp_equ_mk n v g f w g' f' :
  tp_equ (mk_pool n v g f) (mk_pool n w g' f') <-> (forall j, (v $ j) ≅ (w $ j)) /\ g = g' /\ f = f'.
Proof.
  unfold tp_equ, tp_slots, focus_nat; cbn [tp_threads tp_tags tp_focus mk_pool].
  rewrite slots_Forall2_iff; split.
  - intros [[Hp Hg] Hf]; split; [exact Hp|split; [exact Hg|]].
    destruct f, f'; cbn in Hf; inversion Hf; [f_equal; apply Fin.to_nat_inj; assumption|reflexivity].
  - intros (Hp & -> & ->); auto.
Qed.

Lemma set_pool_equ c d p q : owned_equ c d -> tp_equ p q -> owned_equ (set_pool c p) (set_pool d q).
Proof. intros [_ H] Hp; exact (conj Hp H). Qed.

Lemma set_heap_equ c d i m m' :
  owned_equ c d -> m ≈ m' -> owned_equ (set_heap c i m) (set_heap d i m').
Proof.
  intros (Ep & Ea & Eh & Ex & Eb & Ec) Hm.
  refine (conj Ep (conj Ea (conj _ (conj Ex (conj Eb Ec))))).
  intros j; cbn [set_heap oc_heap]; unfold side_upd; destruct (side_eqb j i); [exact Hm|apply Eh].
Qed.

Lemma emit_cfg_equ c d i : owned_equ c d -> owned_equ (emit_cfg c i) (emit_cfg d i).
Proof.
  intros (Ep & Ea & Eh & Ex & Eb & Ec).
  refine (conj Ep (conj Ea (conj Eh (conj Ex (conj Eb _))))); intros j; cbn;
    unfold side_upd; destruct (side_eqb j i); rewrite ?Eb, ?Ec; auto.
Qed.


Lemma tp_slots_project i p : tp_slots (project_pool i p) = proj_slots i p.
Proof.
  unfold tp_slots, project_pool; cbn [tp_threads tp_tags].
  rewrite !Vector.to_list_map, !Vector.to_list_of_list_opp.
  induction (proj_slots i p) as [|[x s] l IH]; cbn; [reflexivity|now rewrite IH].
Qed.

Lemma Forall2_slot_filter i l l' :
  List.Forall2 slot_equ l l' ->
  List.Forall2 slot_equ (List.filter (owned_by i) l) (List.filter (owned_by i) l').
Proof.
  induction 1 as [|x y l l' Hxy _ IH]; cbn; [constructor|].
  assert (owned_by i x = owned_by i y) as -> by (unfold owned_by; rewrite (proj2 Hxy); reflexivity).
  destruct (owned_by i y); [constructor|]; assumption.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) k l l' :
  List.Forall2 R l l' -> List.Forall2 R (List.firstn k l) (List.firstn k l').
Proof.
  intros H; revert k; induction H; intros [|k]; cbn; constructor; auto.
Qed.

Lemma focus_nat_project i p :
  focus_nat (project_pool i p) =
  match tp_focus p with
  | Some j =>
      if side_eqb (tp_tags p $ j) i
      then Some (List.length (List.filter (owned_by i) (List.firstn (fin_nat j) (tp_slots p))))
      else None
  | None => None
  end.
Proof.
  unfold focus_nat, project_pool, proj_focus; cbn [tp_focus].
  destruct (tp_focus p) as [j|]; [|reflexivity].
  destruct (side_eq_dec (tp_tags p $ j) i) as [H|H].
  - rewrite (proj2 (side_eqb_spec _ _) H); cbn; unfold fin_nat at 1; rewrite Fin.to_nat_of_nat.
    reflexivity.
  - destruct (side_eqb (tp_tags p $ j) i) eqn:Hb; [apply side_eqb_spec in Hb; contradiction|reflexivity].
Qed.

Lemma tp_equ_project i p q : tp_equ p q -> tp_equ (project_pool i p) (project_pool i q).
Proof.
  intros Hpq; split.
  - rewrite !tp_slots_project, !proj_slots_filter; apply Forall2_slot_filter, Hpq.
  - rewrite !focus_nat_project; pose proof (proj1 Hpq) as Hs.
    destruct p as [n v g f], q as [n' w g' f'].
    pose proof (tp_equ_size _ _ Hpq) as Hn; cbn in Hn; subst n'.
    apply tp_equ_mk in Hpq as (_ & <- & <-); cbn [tp_focus tp_tags tp_size].
    destruct f as [j|]; [|reflexivity].
    destruct (side_eqb (g $ j) i); [|reflexivity].
    f_equal; apply (List.Forall2_length (R := slot_equ)), Forall2_slot_filter, Forall2_firstn, Hs.
Qed.

Lemma project_equ i c d : owned_equ c d -> owned_equ (project i c) (project i d).
Proof.
  intros (Ep & Ea & Eh & Ex & Eb & Ec).
  refine (conj (tp_equ_project _ _ _ Ep) (conj _ (conj _ (conj Ex (conj Eb _))))); intros j;
    cbn [project oc_anchor oc_heap oc_count]; unfold side_only; destruct (side_eqb j i);
    first [apply peq_refl|reflexivity|auto].
Qed.

Lemma managed_wf_peq m m' : m ≈ m' -> managed_wf m -> managed_wf m'.
Proof.
  destruct m as [h al], m' as [h' al']; intros [H1 H2] [W D]; cbn in *; split; cbn.
  - intros base size Hs; rewrite <- H2 in Hs; destruct (W _ _ Hs) as (Hb & Hz & C).
    split; [exact Hb|split; [exact Hz|]]; intros x Hx; rewrite <- H1; auto.
  - intros b1 n1 b2 n2 E1 E2; rewrite <- H2 in E1, E2; eauto.
Qed.

Lemma support_le_peq m m' r r' : m ≈ m' -> r ≈ r' -> support_le m r -> support_le m' r'.
Proof.
  destruct m as [h al], m' as [h' al'], r as [k bl], r' as [k' bl'].
  intros [H1 H2] [K1 K2] [S1 S2]; cbn in *; split; cbn; intros x Hx.
  - rewrite <- K1; apply S1; rewrite H1; exact Hx.
  - rewrite <- K2; apply S2; rewrite H2; exact Hx.
Qed.

Lemma owned_wf_equ c d : owned_equ c d -> owned_wf c -> owned_wf d.
Proof.
  intros (_ & Ea & Eh & _) (W1 & W2 & A1 & A2 & AD & S1 & S2 & D).
  refine (conj (managed_wf_peq _ _ (Eh Child) W1) (conj (managed_wf_peq _ _ (Eh Parent) W2)
    (conj (managed_wf_peq _ _ (Ea Child) A1) (conj (managed_wf_peq _ _ (Ea Parent) A2)
    (conj (pdef_resp _ _ _ _ (Ea Child) (Ea Parent) AD)
    (conj (support_le_peq _ _ _ _ (Eh Child) (Ea Child) S1)
    (conj (support_le_peq _ _ _ _ (Eh Parent) (Ea Parent) S2)
      (pdef_resp _ _ _ _ (Eh Child) (Eh Parent) D)))))))).
Qed.

(** ** Initial configurations *)

Lemma project_init_threads_child child parent h h' ctx base :
  owned_equ (project Child (init_owned_threads child parent h h' ctx base))
    (init_local_thread Child child h ctx base false).
Proof.
  split; [split|].
  - cbn [project oc_pool]; rewrite tp_slots_project; cbn; apply Forall2_slot_refl.
  - cbn [project oc_pool]; rewrite focus_nat_project; reflexivity.
  - refine (conj _ (conj _ (conj eq_refl (conj eq_refl _)))); intros [];
      first [apply peq_refl|reflexivity].
Qed.

Lemma project_init_threads_parent child parent h h' ctx base :
  owned_equ (project Parent (init_owned_threads child parent h h' ctx base))
    (init_local_thread Parent parent h' ctx base true).
Proof.
  split; [split|].
  - cbn [project oc_pool]; rewrite tp_slots_project; cbn; apply Forall2_slot_refl.
  - cbn [project oc_pool]; rewrite focus_nat_project; reflexivity.
  - refine (conj _ (conj _ (conj eq_refl (conj eq_refl _)))); intros [];
      first [apply peq_refl|reflexivity].
Qed.


Lemma support_le_refl m : support_le m m.
Proof. split; auto. Qed.

Lemma init_owned_threads_wf child parent h h' ctx base :
  managed_wf h -> managed_wf h' -> h # h' -> owned_wf (init_owned_threads child parent h h' ctx base).
Proof.
  intros W W' D.
  exact (conj W (conj W' (conj W (conj W' (conj D (conj (support_le_refl h)
    (conj (support_le_refl h') D))))))).
Qed.

(** ** Ownership preservation *)


Lemma support_le_trans m r s : support_le m r -> support_le r s -> support_le m s.
Proof. intros [A1 A2] [B1 B2]; split; auto. Qed.

Lemma support_le_disj m m0 m1 : support_le m m0 -> m0 # m1 -> m # m1.
Proof.
  destruct m as [h al], m0 as [h0 al0], m1 as [h1 al1].
  intros [S1 S2] [D1 D2]; cbn in *; split; cbn; intros x.
  - destruct (D1 x) as [Hx|Hx]; [left|right; exact Hx].
    destruct (h x) eqn:E; [|reflexivity]; exfalso; apply (S1 x); [rewrite E; discriminate|exact Hx].
  - destruct (D2 x) as [Hx|Hx]; [left|right; exact Hx].
    destruct (al x) eqn:E; [|reflexivity]; exfalso; apply (S2 x); [rewrite E; discriminate|exact Hx].
Qed.

Lemma owned_wf_heap c i : owned_wf c -> managed_wf (oc_heap c i).
Proof. intros (W1 & W2 & _); destruct i; assumption. Qed.

Lemma set_heap_wf c i m :
  owned_wf c -> managed_wf m -> support_le m (oc_heap c i) -> owned_wf (set_heap c i m).
Proof.
  intros (W1 & W2 & A1 & A2 & AD & S1 & S2 & D) Wm Sm; destruct i.
  - exact (conj Wm (conj W2 (conj A1 (conj A2 (conj AD (conj (support_le_trans _ _ _ Sm S1)
      (conj S2 (support_le_disj _ _ _ Sm D)))))))).
  - exact (conj W1 (conj Wm (conj A1 (conj A2 (conj AD (conj S1 (conj (support_le_trans _ _ _ Sm S2)
      (pdef_comm _ _ (support_le_disj _ _ _ Sm (pdef_comm _ _ D)))))))))).
Qed.

Lemma write_wf_support (m : ManagedHeap) a v v0 :
  managed_wf m -> fst m a = Some v0 ->
  managed_wf (upd (fst m) a v, snd m) /\ support_le (upd (fst m) a v, snd m) m.
Proof.
  destruct m as [h al]; cbn; intros W Ha; split; [apply managed_write_preserves_wf, W|].
  split; cbn; [|auto]; intros x Hx.
  exact (proj1 (upd_dom h a v x ltac:(rewrite Ha; discriminate)) Hx).
Qed.

Lemma free_wf_support (m m' : ManagedHeap) b :
  managed_wf m -> managed_free m b = Some m' -> managed_wf m' /\ support_le m' m.
Proof.
  intros W Hf; split; [eapply managed_free_preserves_wf; eassumption|].
  destruct m as [h al]; unfold managed_free in Hf; cbn [fst snd] in Hf.
  destruct (Nat.eqb b 0); [injection Hf as <-; apply support_le_refl|].
  destruct (al b) as [[|n]|]; try discriminate; injection Hf as <-.
  split; cbn; intros x Hx; unfold hfree_block, hfree in Hx;
    repeat match type of Hx with context [if ?c then _ else _] => destruct c end;
    first [exact Hx|exfalso; apply Hx; reflexivity].
Qed.



(** * Projection onto one lineage.

    [project i] keeps the slots tagged [i], in their original order, together
    with [i]'s reservation, heap and emission count. *)

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.
Local Open Scope list_scope.

(** ** Ordered slot views of the vector pool

    Lists below are only extensional views.  All updates and all transitions
    use the original vectors and finite indices. *)

Local Abbreviation slot := (thread sE Bn * side)%type.

Definition cfg_slots (c : OwnedCfg) : list slot := tp_slots (oc_pool c).
Definition cfg_focus (c : OwnedCfg) : option nat := focus_nat (oc_pool c).

Definition rank {A} (p : A -> bool) (l : list A) (k : nat) : nat :=
  length (filter p (firstn k l)).

Lemma fin_nat_FS {n} (j : Fin.t n) : fin_nat (Fin.FS j) = S (fin_nat j).
Proof. unfold fin_nat; cbn; destruct (Fin.to_nat j); reflexivity. Qed.

Lemma fin_nat_of_nat {n k} (H : k < n) : fin_nat (Fin.of_nat_lt H) = k.
Proof. unfold fin_nat; now rewrite Fin.to_nat_of_nat. Qed.

Lemma fin_nat_injective {n} (j k : Fin.t n) : fin_nat j = fin_nat k -> j = k.
Proof. apply Fin.to_nat_inj. Qed.

Lemma owned_by_other i s (t : thread sE Bn) : s <> i -> owned_by i (t, s) = false.
Proof. destruct i, s; cbn; congruence. Qed.

Lemma owned_by_true i x : owned_by i x = true -> snd x = i.
Proof. apply side_eqb_spec. Qed.

Lemma nth_error_rank {A} (p : A -> bool) l k y :
  nth_error l k = Some y -> p y = true ->
  nth_error (filter p l) (rank p l k) = Some y.
Proof.
  unfold rank; revert k; induction l as [|a l IH]; intros [|k] H Hy; cbn in *; try discriminate.
  - injection H as ->. now rewrite Hy.
  - destruct (p a); cbn; apply IH; auto.
Qed.

Lemma rank_inv {A} (p : A -> bool) l r y : nth_error (filter p l) r = Some y ->
  exists k, nth_error l k = Some y /\ p y = true /\ rank p l k = r.
Proof.
  unfold rank; revert r; induction l as [|a l IH]; intros r H; cbn in *.
  - destruct r; discriminate.
  - destruct (p a) eqn:Ha.
    + destruct r as [|r]; cbn in H.
      * injection H as <-. exists 0; cbn; auto.
      * destruct (IH r H) as (k & Hk & Hy & Hr).
        exists (S k); cbn; rewrite Ha; cbn; auto.
    + destruct (IH r H) as (k & Hk & Hy & Hr).
      exists (S k); cbn; rewrite Ha; auto.
Qed.

Lemma cfg_slots_project i c : cfg_slots (project i c) = filter (owned_by i) (cfg_slots c).
Proof. apply (eq_trans (tp_slots_project i (oc_pool c))), proj_slots_filter. Qed.

Lemma list_cut {A} (l : list A) k x : nth_error l k = Some x ->
  exists pre post, l = pre ++ x :: post /\ length pre = k.
Proof.
  revert k; induction l as [|a l IH]; intros [|k] H; cbn in H; try discriminate.
  - injection H as <-; exists List.nil, l; auto.
  - destruct (IH k H) as (pre & post & -> & Hlen).
    exists (a :: pre), post; cbn; auto.
Qed.

Lemma firstn_cut {A} (pre post : list A) : firstn (length pre) (pre ++ post) = pre.
Proof. induction pre; cbn; congruence. Qed.

Lemma pool_cut p (j : Fin.t (tp_size p)) :
  exists pre post, tp_slots p = pre ++ (tp_threads p $ j, tp_tags p $ j) :: post /\
    length pre = fin_nat j.
Proof. apply list_cut, tp_slots_nth_error. Qed.

(** The only replacement/removal equations are equations of vector views. *)
Lemma slots_replace_view n (v : pool sE Bn n) g j f f' t pre old post :
  tp_slots (mk_pool n v g f) = pre ++ old :: post -> fin_nat j = length pre ->
  tp_slots (mk_pool n (v @ j := t) g f') = pre ++ (t, snd old) :: post.
Proof.
  revert g j f f' t pre old post; induction v as [|a n v IH];
    intros g j f f' t pre old post H Hlen; [inversion j|];
    dependent destruction g; dependent destruction j.
  - destruct pre as [|b pre]; cbn in Hlen; [|lia].
    unfold tp_slots in H |- *; cbn [mk_pool tp_threads tp_tags] in H |- *.
    rewrite ?Vector.to_list_cons in H |- *; cbn in H |- *.
    injection H as <- <-; reflexivity.
  - rewrite fin_nat_FS in Hlen; destruct pre as [|b pre]; cbn in Hlen; [lia|].
    unfold tp_slots in H |- *; cbn [mk_pool tp_threads tp_tags] in H |- *.
    rewrite ?Vector.to_list_cons in H |- *; cbn in H |- *.
    injection H as <- H; f_equal.
    apply (IH g j None None t pre old post); [exact H|lia].
Qed.

Lemma slots_remove_view n (v : pool sE Bn (S n)) g j f f' pre old post :
  tp_slots (mk_pool (S n) v g f) = pre ++ old :: post -> fin_nat j = length pre ->
  tp_slots (mk_pool n (v -- j) (g -- j) f') = pre ++ post.
Proof.
  revert v g j f f' pre old post; induction n as [|n IH];
    intros v g j f f' pre old post H Hlen;
    dependent destruction v; dependent destruction g; dependent destruction j.
  - destruct pre as [|b pre]; cbn in Hlen; [|lia].
    rewrite !vector_remove_head; unfold tp_slots in H |- *;
      cbn [mk_pool tp_threads tp_tags] in H |- *.
    rewrite ?Vector.to_list_cons in H; cbn in H.
    dependent destruction v; dependent destruction g; cbn in H |- *.
    injection H as _ <-; reflexivity.
  - inversion j.
  - destruct pre as [|b pre]; cbn in Hlen; [|lia].
    rewrite !vector_remove_head; unfold tp_slots in H |- *;
      cbn [mk_pool tp_threads tp_tags] in H |- *.
    rewrite ?Vector.to_list_cons in H; cbn in H; now injection H as _ <-.
  - rewrite fin_nat_FS in Hlen; destruct pre as [|b pre]; cbn in Hlen; [lia|].
    rewrite !vector_remove_tail; unfold tp_slots in H |- *;
      cbn [mk_pool tp_threads tp_tags] in H |- *.
    rewrite ?Vector.to_list_cons in H |- *; cbn in H |- *.
    injection H as <- H; f_equal.
    apply (IH v g j None None pre old post); [exact H|lia].
Qed.

Lemma slots_cons n (v : pool sE Bn n) g x s f f' :
  tp_slots (mk_pool (S n) (x :: v)%vector (s :: g)%vector f) =
  (x,s) :: tp_slots (mk_pool n v g f').
Proof. unfold tp_slots; cbn [mk_pool tp_threads tp_tags]; now rewrite ?Vector.to_list_cons. Qed.

(** Every filtered rank has its original finite index, constructively. *)
Lemma project_index i p (j : Fin.t (tp_size p)) : (tp_tags p $ j) = i ->
  exists r : Fin.t (tp_size (project_pool i p)),
    fin_nat r = rank (owned_by i) (tp_slots p) (fin_nat j) /\
    (tp_threads (project_pool i p) $ r) = (tp_threads p $ j) /\
    (tp_tags (project_pool i p) $ r) = i.
Proof.
  intro Hj; exists (Fin.of_nat_lt (proj_pos_lt i p j Hj)).
  split; [apply fin_nat_of_nat|].
  pose proof (tp_slots_nth_error (project_pool i p)
    (Fin.of_nat_lt (proj_pos_lt i p j Hj))) as Hn.
  rewrite tp_slots_project in Hn.
  rewrite (proj_slots_filter i p) in Hn at 1.
  rewrite fin_nat_of_nat in Hn.
  pose proof (nth_error_rank (owned_by i) _ _ _ (tp_slots_nth_error p j)) as Hr.
  rewrite Hj in Hr; specialize (Hr (owned_by_self i _)); unfold rank in Hr.
  rewrite Hr in Hn; injection Hn as Ht Hg; split; symmetry; assumption.
Qed.

Lemma project_index_inv i p (r : Fin.t (tp_size (project_pool i p))) :
  exists j : Fin.t (tp_size p),
    (tp_tags p $ j) = i /\
    fin_nat r = rank (owned_by i) (tp_slots p) (fin_nat j) /\
    (tp_threads (project_pool i p) $ r) = (tp_threads p $ j) /\
    (tp_tags (project_pool i p) $ r) = i.
Proof.
  pose proof (tp_slots_nth_error (project_pool i p) r) as Hr.
  rewrite tp_slots_project, proj_slots_filter in Hr.
  destruct (rank_inv _ _ _ _ Hr) as (k & Hk & Ho & Hrank).
  assert (Hlt : k < tp_size p).
  { rewrite <- tp_slots_length; apply nth_error_Some; congruence. }
  exists (Fin.of_nat_lt Hlt); rewrite fin_nat_of_nat.
  pose proof (tp_slots_nth_error p (Fin.of_nat_lt Hlt)) as Hn.
  rewrite fin_nat_of_nat, Hk in Hn; injection Hn as Ht Hs.
  apply owned_by_true in Ho; change ((tp_tags (project_pool i p) $ r) = i) in Ho.
  split.
  - etransitivity; [symmetry; eassumption|exact Ho].
  - split; [symmetry; exact Hrank|split; assumption].
Qed.

Lemma project_focus_owned i p (j : Fin.t (tp_size p)) r :
  tp_focus p = Some j -> (tp_tags p $ j) = i ->
  fin_nat r = rank (owned_by i) (tp_slots p) (fin_nat j) ->
  tp_focus (project_pool i p) = Some r.
Proof.
  intros Hf Hj Hr; pose proof (focus_nat_project i p) as H.
  rewrite Hf, Hj, (proj2 (side_eqb_spec i i) eq_refl) in H.
  unfold focus_nat in H; destruct (tp_focus (project_pool i p)) as [r'|]; [|discriminate].
  change (Some (fin_nat r') = Some (rank (owned_by i) (tp_slots p) (fin_nat j))) in H.
  injection H as Hnat; f_equal; apply fin_nat_injective.
  exact (eq_trans Hnat (eq_sym Hr)).
Qed.

Lemma project_focus_foreign i p (j : Fin.t (tp_size p)) :
  tp_focus p = Some j -> (tp_tags p $ j) <> i -> tp_focus (project_pool i p) = None.
Proof.
  intros Hf Hj; unfold project_pool, proj_focus; cbn [tp_focus]; rewrite Hf.
  destruct (side_eq_dec (tp_tags p $ j) i); [contradiction|reflexivity].
Qed.

Lemma project_focus_none i p : tp_focus p = None -> tp_focus (project_pool i p) = None.
Proof. unfold project_pool, proj_focus; cbn [tp_focus]; now intros ->. Qed.

Lemma tp_equ_views p q : tp_slots p = tp_slots q -> focus_nat p = focus_nat q -> tp_equ p q.
Proof.
  intros Hs Hf; split; [rewrite Hs; apply Forall2_slot_refl|exact Hf].
Qed.

(** Filtering commutes with the existing vector operations.  The selected
    projected index is its finite ordered rank, not a second scheduler slot. *)
Lemma project_replace_equ i n m (v : pool sE Bn n) g (w : pool sE Bn m) h j r t (focused : bool) :
  tp_slots (mk_pool m w h None) = filter (owned_by i) (tp_slots (mk_pool n v g None)) ->
  (g $ j) = i -> fin_nat r = rank (owned_by i) (tp_slots (mk_pool n v g None)) (fin_nat j) ->
  tp_equ
    (project_pool i (mk_pool n (v @ j := t) g (if focused then Some j else None)))
    (mk_pool m (w @ r := t) h (if focused then Some r else None)).
Proof.
  intros Hq Hj Hr; destruct (pool_cut (mk_pool n v g None) j) as (pre & post & Hcut & Hlen).
  cbn [mk_pool tp_size tp_threads tp_tags] in Hcut.
  assert (Hr' : fin_nat r = length (filter (owned_by i) pre)).
  { rewrite Hr, Hcut.
    transitivity (rank (owned_by i) (pre ++ (v $ j, g $ j) :: post) (length pre)).
    - f_equal; symmetry; exact Hlen.
    - unfold rank; now rewrite firstn_cut. }
  assert (Hqcut : tp_slots (mk_pool m w h None) =
    filter (owned_by i) pre ++ (v $ j, i) :: filter (owned_by i) post).
  { rewrite Hq, Hcut, filter_app; cbn [filter]; now rewrite Hj, owned_by_self. }
  pose proof (slots_replace_view n v g j None None t pre (v $ j,g $ j) post Hcut (eq_sym Hlen)) as Hu.
  pose proof (slots_replace_view m w h r None None t _ _ _ Hqcut Hr') as Hu'.
  apply tp_equ_views.
  - rewrite tp_slots_project, proj_slots_filter.
    change (filter (owned_by i) (tp_slots (mk_pool n (v @ j := t) g None)) =
      tp_slots (mk_pool m (w @ r := t) h None)).
    rewrite Hu, Hu', filter_app; cbn [filter snd]; now rewrite Hj, owned_by_self.
  - rewrite focus_nat_project; destruct focused; cbn [mk_pool tp_focus tp_tags focus_nat].
    + assert (Heq : side_eqb (g $ j) i = true) by (apply side_eqb_spec; exact Hj).
      rewrite Heq at 1.
      change (Some (length (filter (owned_by i) (firstn (fin_nat j)
        (tp_slots (mk_pool n (v @ j := t) g None))))) = Some (fin_nat r)).
      f_equal.
      rewrite Hu; rewrite <- Hlen at 1.
      rewrite firstn_cut; symmetry; exact Hr'.
    + reflexivity.
Qed.

Lemma project_remove_equ i n m (v : pool sE Bn (S n)) g (w : pool sE Bn (S m)) h j r :
  tp_slots (mk_pool (S m) w h None) = filter (owned_by i) (tp_slots (mk_pool (S n) v g None)) ->
  (g $ j) = i -> fin_nat r = rank (owned_by i) (tp_slots (mk_pool (S n) v g None)) (fin_nat j) ->
  tp_equ (project_pool i (mk_pool n (v -- j) (g -- j) None))
    (mk_pool m (w -- r) (h -- r) None).
Proof.
  intros Hq Hj Hr; destruct (pool_cut (mk_pool (S n) v g None) j) as (pre & post & Hcut & Hlen).
  cbn [mk_pool tp_size tp_threads tp_tags] in Hcut.
  assert (Hr' : fin_nat r = length (filter (owned_by i) pre)).
  { rewrite Hr, Hcut.
    transitivity (rank (owned_by i) (pre ++ (v $ j, g $ j) :: post) (length pre)).
    - f_equal; symmetry; exact Hlen.
    - unfold rank; now rewrite firstn_cut. }
  assert (Hqcut : tp_slots (mk_pool (S m) w h None) =
    filter (owned_by i) pre ++ (v $ j,i) :: filter (owned_by i) post).
  { rewrite Hq, Hcut, filter_app; cbn [filter]; now rewrite Hj, owned_by_self. }
  apply tp_equ_views; [|reflexivity].
  rewrite tp_slots_project, proj_slots_filter.
  rewrite (slots_remove_view n v g j None None pre _ post Hcut (eq_sym Hlen)),
    (slots_remove_view m w h r None None _ _ _ Hqcut Hr'), filter_app; reflexivity.
Qed.

Lemma project_fork_equ i n m (v : pool sE Bn (S n)) g (w : pool sE Bn (S m)) h j r x y :
  tp_slots (mk_pool (S m) w h None) = filter (owned_by i) (tp_slots (mk_pool (S n) v g None)) ->
  (g $ j) = i -> (h $ r) = i ->
  fin_nat r = rank (owned_by i) (tp_slots (mk_pool (S n) v g None)) (fin_nat j) ->
  tp_equ
    (project_pool i (mk_pool (S (S n)) (x :: (v @ j := y))%vector ((g $ j) :: g)%vector (Some (Fin.FS j))))
    (mk_pool (S (S m)) (x :: (w @ r := y))%vector ((h $ r) :: h)%vector (Some (Fin.FS r))).
Proof.
  intros Hq Hj Hh Hr.
  pose proof (project_replace_equ i _ _ v g w h j r y true Hq Hj Hr) as [Hu _].
  destruct (pool_cut (mk_pool (S n) v g None) j) as (pre & post & Hcut & Hlen).
  cbn [mk_pool tp_size tp_threads tp_tags] in Hcut.
  pose proof (slots_replace_view _ v g j None None y pre _ post Hcut (eq_sym Hlen)) as Hupd.
  split.
  - rewrite tp_slots_project, proj_slots_filter, (slots_cons _ _ _ _ _ _ None),
      (slots_cons _ _ _ _ _ _ None), Hj, Hh; cbn [filter]; rewrite owned_by_self.
    constructor; [split; reflexivity|].
    rewrite tp_slots_project, proj_slots_filter in Hu; exact Hu.
  - rewrite focus_nat_project; cbn [tp_focus tp_tags mk_pool focus_nat].
    rewrite Hj, (slots_cons _ _ _ _ _ _ None), Hupd, Hj.
    change ((if side_eqb (g $ j) i then
      Some (length (filter (owned_by i)
        (firstn (fin_nat (Fin.FS j)) ((x, i) :: pre ++ (y, i) :: post))))
      else None) = Some (fin_nat (Fin.FS r))).
    assert (Heq : side_eqb (g $ j) i = true) by (apply side_eqb_spec; exact Hj).
    rewrite Heq at 1; rewrite (fin_nat_FS j) at 1; rewrite (fin_nat_FS r) at 1.
    cbn [firstn filter]; rewrite owned_by_self at 1; cbn [length]; f_equal; f_equal.
    rewrite <- Hlen at 1; rewrite firstn_cut; symmetry; unfold rank in Hr.
    rewrite Hcut in Hr; rewrite <- Hlen in Hr at 1; rewrite firstn_cut in Hr; exact Hr.
Qed.

(** Pool-free fields agree pointwise. *)
Definition fields_eq (c d : OwnedCfg) : Prop :=
  (forall j, oc_anchor c j = oc_anchor d j) /\ (forall j, oc_heap c j = oc_heap d j) /\
  oc_ctx c = oc_ctx d /\ oc_base c = oc_base d /\
  (forall j, oc_count c j = oc_count d j).

Lemma fields_eq_refl c : fields_eq c c.
Proof. repeat split. Qed.

Lemma fields_eq_sym c d : fields_eq c d -> fields_eq d c.
Proof. intros (?&?&?&?&?); repeat split; congruence. Qed.

Lemma fields_eq_trans c d e : fields_eq c d -> fields_eq d e -> fields_eq c e.
Proof. intros (?&?&?&?&?) (?&?&?&?&?); repeat split; congruence. Qed.

Lemma fields_eq_project i c d : fields_eq c d -> fields_eq (project i c) (project i d).
Proof.
  intros (Ha&Hh&?&?&Hc); unfold project, side_only; repeat split; cbn; auto;
    intro j; destruct (side_eqb j i); auto.
Qed.

Lemma owned_equ_pool_fields c d :
  tp_equ (oc_pool c) (oc_pool d) -> fields_eq c d -> owned_equ c d.
Proof.
  intros Hp (Ha&Hh&?&?&?); split; [exact Hp|].
  split; [intro j; rewrite Ha; apply peq_refl|].
  split; [intro j; rewrite Hh; apply peq_refl|]; auto.
Qed.

Lemma owned_equ_intro c d :
  cfg_slots c = cfg_slots d -> cfg_focus c = cfg_focus d -> fields_eq c d -> owned_equ c d.
Proof.
  intros Hs Hf Hfields; apply owned_equ_pool_fields; [apply tp_equ_views; assumption|exact Hfields].
Qed.

Lemma project_set_pool i c p :
  project i (set_pool c p) = set_pool (project i c) (project_pool i p).
Proof. reflexivity. Qed.

Lemma projection_slots i p n w h f :
  project_pool i p = mk_pool n w h f ->
  tp_slots (mk_pool n w h None) = filter (owned_by i) (tp_slots p).
Proof. intro H; rewrite <- (proj_slots_filter i p), <- (tp_slots_project i p), H; reflexivity. Qed.

Lemma projection_focus_none i p :
  tp_focus p = None -> focus_nat (project_pool i p) = None.
Proof. intro H; unfold focus_nat; now rewrite (project_focus_none i p H). Qed.


Lemma project_focused_index i p (j : Fin.t (tp_size p)) :
  tp_focus p = Some j -> (tp_tags p $ j) = i ->
  exists r : Fin.t (tp_size (project_pool i p)),
    fin_nat r = rank (owned_by i) (tp_slots p) (fin_nat j) /\
    (tp_threads (project_pool i p) $ r) = (tp_threads p $ j) /\
    (tp_tags (project_pool i p) $ r) = i /\ tp_focus (project_pool i p) = Some r.
Proof.
  intros Hf Hj; destruct (project_index i p j Hj) as (r & Hr & Ht & Hg).
  exists r; repeat split; auto; eapply project_focus_owned; eauto.
Qed.

Lemma project_select_equ i n m (v : pool sE Bn n) g (w : pool sE Bn m) h j r :
  tp_slots (mk_pool m w h None) = filter (owned_by i) (tp_slots (mk_pool n v g None)) ->
  (g $ j) = i -> fin_nat r = rank (owned_by i) (tp_slots (mk_pool n v g None)) (fin_nat j) ->
  tp_equ (project_pool i (mk_pool n v g (Some j))) (mk_pool m w h (Some r)).
Proof.
  intros Hq Hj Hr; apply tp_equ_views.
  - rewrite tp_slots_project, proj_slots_filter; symmetry; exact Hq.
  - rewrite focus_nat_project.
    change ((if side_eqb (g $ j) i then
      Some (rank (owned_by i) (tp_slots (mk_pool n v g None)) (fin_nat j))
      else None) = Some (fin_nat r)).
    assert (Heq : side_eqb (g $ j) i = true) by (apply side_eqb_spec; exact Hj).
    rewrite Heq at 1; f_equal; symmetry; exact Hr.
Qed.

Lemma foreign_replace_slots i n (v : pool sE Bn n) g j t : (g $ j) <> i ->
  filter (owned_by i) (tp_slots (mk_pool n (v @ j := t) g None)) =
  filter (owned_by i) (tp_slots (mk_pool n v g None)).
Proof.
  intro Hj; destruct (pool_cut (mk_pool n v g None) j) as (pre & post & Hcut & Hlen).
  cbn [mk_pool tp_size tp_threads tp_tags] in Hcut.
  rewrite (slots_replace_view _ _ _ _ _ _ _ _ _ _ Hcut (eq_sym Hlen)), Hcut, !filter_app.
  cbn [filter snd]; now rewrite !owned_by_other by exact Hj.
Qed.

Lemma foreign_remove_slots i n (v : pool sE Bn (S n)) g j : (g $ j) <> i ->
  filter (owned_by i) (tp_slots (mk_pool n (v -- j) (g -- j) None)) =
  filter (owned_by i) (tp_slots (mk_pool (S n) v g None)).
Proof.
  intro Hj; destruct (pool_cut (mk_pool (S n) v g None) j) as (pre & post & Hcut & Hlen).
  cbn [mk_pool tp_size tp_threads tp_tags] in Hcut.
  rewrite (slots_remove_view _ _ _ _ _ _ _ _ _ Hcut (eq_sym Hlen)), Hcut, !filter_app.
  cbn [filter]; now rewrite owned_by_other by exact Hj.
Qed.

Lemma project_foreign_select_equ i n (v : pool sE Bn n) g j : (g $ j) <> i ->
  tp_equ (project_pool i (mk_pool n v g (Some j))) (project_pool i (mk_pool n v g None)).
Proof.
  intro Hj; apply tp_equ_views; [reflexivity|].
  unfold focus_nat; rewrite (project_focus_foreign i (mk_pool n v g (Some j))
    j eq_refl Hj) at 1; reflexivity.
Qed.

Lemma project_foreign_replace_equ i n (v : pool sE Bn n) g j t (focused : bool) : (g $ j) <> i ->
  tp_equ (project_pool i (mk_pool n (v @ j := t) g (if focused then Some j else None)))
    (project_pool i (mk_pool n v g (Some j))).
Proof.
  intro Hj; apply tp_equ_views.
  - rewrite !tp_slots_project, !proj_slots_filter; apply foreign_replace_slots, Hj.
  - unfold focus_nat; rewrite (project_focus_foreign i (mk_pool n v g (Some j))
      j eq_refl Hj) at 1.
    destruct focused.
    + rewrite (project_focus_foreign i (mk_pool n (v @ j := t) g (Some j))
        j eq_refl Hj) at 1; reflexivity.
    + reflexivity.
Qed.

Lemma project_foreign_fork_equ i n (v : pool sE Bn (S n)) g j x y : (g $ j) <> i ->
  tp_equ
    (project_pool i (mk_pool (S (S n)) (x :: (v @ j := y))%vector ((g $ j) :: g)%vector (Some (Fin.FS j))))
    (project_pool i (mk_pool (S n) v g (Some j))).
Proof.
  intro Hj; apply tp_equ_views.
  - rewrite !tp_slots_project, !proj_slots_filter, (slots_cons _ _ _ _ _ _ None).
    cbn [filter]; rewrite owned_by_other by exact Hj; apply foreign_replace_slots, Hj.
  - unfold focus_nat; rewrite (project_focus_foreign i (mk_pool (S n) v g (Some j))
      j eq_refl Hj) at 1.
    rewrite (project_focus_foreign i (mk_pool (S (S n))
      (x :: (v @ j := y))%vector ((g $ j) :: g)%vector (Some (Fin.FS j)))
      (Fin.FS j) eq_refl Hj) at 1; reflexivity.
Qed.

Lemma project_foreign_remove_equ i n (v : pool sE Bn (S n)) g j : (g $ j) <> i ->
  tp_equ (project_pool i (mk_pool n (v -- j) (g -- j) None))
    (project_pool i (mk_pool (S n) v g (Some j))).
Proof.
  intro Hj; apply tp_equ_views.
  - rewrite !tp_slots_project, !proj_slots_filter; apply foreign_remove_slots, Hj.
  - unfold focus_nat; rewrite (project_focus_foreign i (mk_pool (S n) v g (Some j))
      j eq_refl Hj) at 1; reflexivity.
Qed.


Local Ltac fields_tac := unfold fields_eq; cbn; repeat split; try intros []; reflexivity.

Local Ltac destr_inner :=
  match goal with |- context [match ?x with _ => _ end] =>
    lazymatch x with
    | context [match _ with _ => _ end] => fail
    | _ => destruct x
    end
  end.



Lemma owned_wf_project i c : owned_wf c -> owned_wf (project i c).
Proof.
  intros (H1&H2&H3&H4&H5&H6&H7&H8); destruct i; unfold owned_wf;
    cbn [project oc_heap oc_anchor side_only side_eqb];
    repeat match goal with |- _ /\ _ => split end;
    first [assumption|apply managed_wf_empty|split; intros ? Hx; exact Hx
          |split; intro; first [left; reflexivity|right; reflexivity]].
Qed.

Lemma project_size_terminal i c :
  tp_size (oc_pool c) = 0 -> tp_size (oc_pool (project i c)) = 0.
Proof.
  intros H; change (length (proj_slots i (oc_pool c)) = 0); rewrite proj_slots_filter.
  pose proof (tp_slots_length (oc_pool c)) as Hl; rewrite H in Hl.
  destruct (tp_slots (oc_pool c)); [reflexivity|discriminate].
Qed.


Local Close Scope list_scope.

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

(** ** Confinement *)

Lemma confined_equ r t u : t ≅ u -> confined r t -> confined r u.
Proof. apply framable_equ. Qed.

Lemma confined_headed r t u : confined r t -> headed t u -> confined r u.
Proof. intros Ht [n Hn]; eapply framable_guards, framable_equ; eauto. Qed.

(** A pending primitive of a confined thread lies in its reservation. *)
Lemma confined_prim r t {Y} (e : sE Y) k :
  confined r t -> headed t (Vis (inr1 (inr1 e) : CEff Y) k) -> prim_addr_ok r e.
Proof.
  intros Ht Hh; exact (proj1 (framable_vis_inv _ _ _ (confined_headed _ _ _ Ht Hh))).
Qed.


(** * Erasable configurations and the canonical runner.

    [owned_interp] is [interp_schedule_nd sh] over the joined heap. *)

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.

(** The erasure invariant: ownership, admissible events, no hidden branches,
    and confinement of every slot to its owner's reservation. *)
Definition erasable (c : OwnedCfg) : Prop :=
  owned_wf c /\
  pool_framable component_event_ok (tp_threads (oc_pool c)) /\
  pool_branchfree (tp_threads (oc_pool c)) /\
  forall j, confined (oc_anchor c (tp_tags (oc_pool c) $ j)) (tp_threads (oc_pool c) $ j).

(** ** Exact canonical runner heads, guards kept *)

Definition owned_interp (c : OwnedCfg) : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) :=
  interp_schedule_nd sh (tp_size (oc_pool c)) (tp_threads (oc_pool c))
    (tp_focus (oc_pool c)) (joined_state c).


Local Abbreviation RHS := (interp_schedule_nd (@sh (nat * nat))).

Local Lemma rhs_empty (v : pool sE Bn 0) s : RHS 0 v None s ≅ Ret (s, tt).
Proof.
  unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule 0 v None)), schedule_empty_none.
  rewrite project_scheduled_ret, interp_state_ret; reflexivity.
Qed.

Local Lemma rhs_ret n (v : pool sE Bn (S n)) j s :
  observe (v $ j) = RetF tt -> RHS (S n) v (Some j) s ≅ Guard (RHS n (v -- j) None s).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_ret n v j H).
  rewrite project_scheduled_guard, interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_stuck n (v : pool sE Bn (S n)) j s :
  observe (v $ j) = StuckF -> RHS (S n) v (Some j) s ≅ Stuck.
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_stuck n v j H).
  rewrite project_scheduled_stuck, interp_state_stuck; reflexivity.
Qed.

Local Lemma rhs_step n (v : pool sE Bn (S n)) j t s :
  observe (v $ j) = StepF t ->
  RHS (S n) v (Some j) s ≅ Step (guards 2 (RHS (S n) (v @ j := t) (Some j) s)).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_step n v j t H).
  rewrite project_scheduled_step, interp_state_step, !interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_guard n (v : pool sE Bn (S n)) j t s :
  observe (v $ j) = GuardF t ->
  RHS (S n) v (Some j) s ≅ Guard (RHS (S n) (v @ j := t) (Some j) s).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_guard n v j t H).
  rewrite project_scheduled_guard, interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_yield n (v : pool sE Bn (S n)) j k s :
  observe (v $ j) = VisF (inl1 Yield) k ->
  RHS (S n) v (Some j) s ≅ Guard (RHS (S n) (v @ j := k tt) None s).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_yield n v j k H).
  rewrite project_scheduled_guard, interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_fork n (v : pool sE Bn (S n)) j k s :
  observe (v $ j) = VisF (inr1 (inl1 Fork)) k ->
  RHS (S n) v (Some j) s ≅
    Guard (RHS (S (S n)) (k true :: (v @ j := k false)) (Some (Fin.FS j)) s).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_fork n v j k H).
  rewrite project_scheduled_guard, interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_user n (v : pool sE Bn (S n)) j {Y} (e : sE Y) k s :
  observe (v $ j) = VisF (inr1 (inr1 e)) k ->
  RHS (S n) v (Some j) s ≅
    (sh _ e s >>= fun sx => guards 2 (RHS (S n) (v @ j := k (snd sx)) (Some j) (fst sx))).
Proof.
  intro H; unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v (Some j))), (schedule_focused_user_event n v j e k H).
  rewrite project_scheduled_user, interp_state_vis.
  apply equ_clo_bind_eq; intro sx; cbn [guards].
  rewrite !interp_state_guard; reflexivity.
Qed.

Local Lemma rhs_none n (v : pool sE Bn (S n)) s :
  RHS (S n) v None s ≅
    (match n as m return pool sE Bn (S m) -> ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) with
     | 0 => fun v => Step (guards 2 (RHS 1 v (Some Fin.F1) s))
     | S m => fun v => Br (branchn (S (S m)))
         (fun i => guards 2 (Step (guards 2 (RHS (S (S m)) v (Some i) s))))
     end) v.
Proof.
  unfold interp_schedule_nd.
  rewrite (ctree_eta (schedule (S n) v None)), schedule_no_focus_nonempty.
  destruct n as [|n].
  - rewrite project_scheduled_scheduled, interp_state_step, interp_state_guard; reflexivity.
  - rewrite project_scheduled_br, interp_state_br.
    change (Monad.bind (mbr ?c) ?f) with (CTree.bind (branch c : ctreeW (CSLObs (nat * nat)) Bn _) f).
    rewrite bind_branch; apply br_equ; intro i; cbn [guards].
    rewrite !interp_state_guard, project_scheduled_scheduled, interp_state_step, interp_state_guard.
    reflexivity.
Qed.

Local Lemma rhs_focus_guards c n v g j m u :
  (v $ j) ≅ guards m u ->
  owned_interp (set_pool c (mk_pool (S n) v g (Some j))) ≅
  guards m
    (owned_interp (set_pool c (mk_pool (S n) (v @ j := u) g (Some j)))).
Proof.
  revert c v; induction m as [|m IH]; intros c v H.
  - cbn [guards] in *; unfold owned_interp; cbn [set_pool oc_pool mk_pool tp_size tp_threads tp_focus].
    apply interp_schedule_nd_equ; intro k.
    destruct (Fin.eq_dec j k) as [->|Hjk].
    + rewrite Vector.nth_replace_eq; exact H.
    + rewrite Vector.nth_replace_neq by congruence; reflexivity.
  - assert (E : owned_interp (set_pool c (mk_pool (S n) v g (Some j))) ≅
        owned_interp (set_pool c (mk_pool (S n) (v @ j := guards (S m) u) g (Some j)))).
    { unfold owned_interp; cbn [set_pool oc_pool mk_pool tp_size tp_threads tp_focus].
      apply interp_schedule_nd_equ; intro k; destruct (Fin.eq_dec j k) as [->|Hjk].
      - rewrite Vector.nth_replace_eq; exact H.
      - rewrite Vector.nth_replace_neq by congruence; reflexivity. }
    rewrite E; unfold owned_interp at 1;
      cbn [set_pool oc_pool mk_pool tp_size tp_threads tp_focus].
    rewrite (rhs_guard n (v @ j := guards (S m) u) j (guards m u)
      (joined_state c) ltac:(rewrite Vector.nth_replace_eq; reflexivity)).
    rewrite Vector.replace_replace_eq.
    change (Guard (owned_interp
      (set_pool c (mk_pool (S n) (v @ j := guards m u) g (Some j)))) ≅
      Guard (guards m (owned_interp
        (set_pool c (mk_pool (S n) (v @ j := u) g (Some j)))))).
    apply guard_equ_node.
    rewrite (IH c (v @ j := guards m u) ltac:(rewrite Vector.nth_replace_eq; reflexivity)).
    rewrite Vector.replace_replace_eq; reflexivity.
Qed.

(** ** Primitive reflection on the joined heap *)

(** A cell or token inside its owner's reservation is looked up in the
    joined heap exactly as in the owner's heap. *)
Lemma joined_lookup c i a :
  owned_wf c -> fst (oc_anchor c i) a <> None -> fst (joined_heap c) a = fst (oc_heap c i) a.
Proof.
  intros (_ & _ & _ & _ & [Dr _] & [SC _] & [SP _] & _) Ha; cbn.
  unfold hunion; destruct i.
  - destruct (fst (oc_heap c Child) a) eqn:Ec; [reflexivity|].
    destruct (fst (oc_heap c Parent) a) eqn:Ep; [|reflexivity].
    exfalso; destruct (Dr a); [contradiction|].
    apply (SP a); congruence.
  - destruct (fst (oc_heap c Child) a) eqn:Ec; [|reflexivity].
    exfalso; destruct (Dr a); [|contradiction].
    apply (SC a); congruence.
Qed.

Lemma joined_token c i b :
  owned_wf c -> snd (oc_anchor c i) b <> None -> snd (joined_heap c) b = snd (oc_heap c i) b.
Proof.
  intros (_ & _ & _ & _ & [_ Dr] & [_ SC] & [_ SP] & _) Ha; cbn.
  unfold hunion; destruct i.
  - destruct (snd (oc_heap c Child) b) eqn:Ec; [reflexivity|].
    destruct (snd (oc_heap c Parent) b) eqn:Ep; [|reflexivity].
    exfalso; destruct (Dr b); [contradiction|].
    apply (SP b); congruence.
  - destruct (snd (oc_heap c Child) b) eqn:Ec; [|reflexivity].
    exfalso; destruct (Dr b); [|contradiction].
    apply (SC b); congruence.
Qed.

(** Writing an owned cell commutes with joining. *)
Lemma joined_write c i a v :
  owned_wf c -> fst (oc_heap c i) a <> None ->
  joined_heap (set_heap c i (upd (fst (oc_heap c i)) a v, snd (oc_heap c i))) ≈
    (upd (fst (joined_heap c)) a v, snd (joined_heap c)).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & [Dh _]) Ha.
  destruct i; split; intro x; cbn; unfold hunion, upd;
    destruct (Nat.eqb_spec x a) as [->|]; try reflexivity.
  destruct (fst (oc_heap c Child) a) eqn:Ec; [|reflexivity].
  exfalso; destruct (Dh a); congruence.
Qed.

Lemma global_count_emit c i : global_count (emit_cfg c i) = S (global_count c).
Proof. destruct i; unfold global_count, emit_cfg, side_upd; cbn; lia. Qed.

(** Freeing an owned block commutes with joining. *)
Lemma joined_free c i b m' :
  owned_wf c -> managed_free (oc_heap c i) b = Some m' ->
  exists J, managed_free (joined_heap c) b = Some J /\ J ≈ joined_heap (set_heap c i m').
Proof.
  intros (WC & WP & _ & _ & _ & _ & _ & Dh) Hf; destruct i.
  - destruct (managed_free_pop _ _ _ _ Dh WC Hf) as [(J & HJ & EJ) _].
    exists J; split; [exact HJ|exact EJ].
  - pose proof (pdef_comm _ _ Dh) as Dh'.
    destruct (managed_free_pop _ _ _ _ Dh' WP Hf) as [(J & HJ & EJ) D'].
    destruct (managed_free_peq _ _ _ _ (pop_comm _ _ Dh') HJ) as (J' & HJ' & EJ').
    exists J'; split; [exact HJ'|].
    eapply peq_trans; [apply peq_sym, EJ'|].
    eapply peq_trans; [exact EJ|apply pop_comm, D'].
Qed.

(** A free that faults in its owner's reservation faults in the joined heap. *)
Lemma joined_free_none c i b :
  owned_wf c -> snd (oc_anchor c i) b <> None -> managed_free (oc_heap c i) b = None ->
  managed_free (joined_heap c) b = None.
Proof.
  intros W Hb Hf; unfold managed_free in *.
  destruct (Nat.eqb b 0); [discriminate|].
  rewrite (joined_token c i b W Hb).
  destruct (snd (oc_heap c i) b) as [[|n]|]; congruence.
Qed.


(** ** Admissible slots *)

Local Definition thread_ok (t : thread sE Bn) : Prop :=
  Framable (okE_thread component_event_ok) t /\ BranchFree t.

Local Lemma thread_ok_equ t u : t ≅ u -> thread_ok t -> thread_ok u.
Proof.
  intros E [F Bf]; split.
  - exact (proj1 (framable_chain_equ _ (R := chain_gfp _) t u E) F).
  - rewrite <- E; exact Bf.
Qed.

Local Lemma thread_ok_guards n t u : t ≅ guards n u -> thread_ok t -> thread_ok u.
Proof.
  revert t; induction n as [|n IH]; intros t E H; cbn [guards] in E.
  - exact (thread_ok_equ _ _ E H).
  - apply thread_ok_equ with (u := Guard (guards n u)) in H; [|exact E].
    destruct H as [F Bf]; apply framable_unfold in F; apply branchfree_unfold in Bf.
    cbn in F, Bf; inversion F; inversion Bf; subst.
    apply (IH (guards n u)); [reflexivity|split; assumption].
Qed.

Local Lemma thread_ok_headed t u : headed t u -> thread_ok t -> thread_ok u.
Proof. intros [n E]; exact (thread_ok_guards n t u E). Qed.

Local Lemma thread_ok_step t : thread_ok (Step t) -> thread_ok t.
Proof.
  intros [F Bf]; apply framable_unfold in F; apply branchfree_unfold in Bf.
  cbn in F, Bf; inversion F; inversion Bf; subst; split; assumption.
Qed.

Local Lemma thread_ok_vis {Y} (e : CEff Y) k x : thread_ok (Vis e k) -> thread_ok (k x).
Proof.
  intros [F Bf]; apply framable_unfold in F; apply branchfree_unfold in Bf.
  cbn in F, Bf; dependent destruction F; dependent destruction Bf; split; auto.
Qed.

Local Lemma thread_ok_vis_ok {Y} (e : sE Y) k :
  thread_ok (Vis (inr1 (inr1 e) : CEff Y) k) -> component_event_ok Y e.
Proof.
  intros [F _]; apply framable_unfold in F; cbn in F; dependent destruction F; exact H.
Qed.

Local Definition pool_ok {n} (v : pool sE Bn n) : Prop :=
  pool_framable component_event_ok v /\ pool_branchfree v.

Local Lemma pool_ok_nth {n} (v : pool sE Bn n) j : pool_ok v -> thread_ok (v $ j).
Proof. intros [F Bf]; split; [apply F|apply Bf]. Qed.

Local Lemma pool_ok_replace {n} (v : pool sE Bn n) j t : pool_ok v -> thread_ok t -> pool_ok (v @ j := t).
Proof.
  intros [F Bf] [Ft Bt]; split;
    [apply pool_framable_replace|apply pool_branchfree_replace]; assumption.
Qed.

Local Lemma pool_ok_remove {n} (v : pool sE Bn (S n)) j : pool_ok v -> pool_ok (v -- j).
Proof.
  intros [F Bf]; split; [apply pool_framable_remove|apply pool_branchfree_remove]; assumption.
Qed.

Local Lemma pool_ok_cons {n} t (v : pool sE Bn n) : thread_ok t -> pool_ok v -> pool_ok (t :: v).
Proof.
  intros [Ft Bt] [F Bf]; split; [apply pool_framable_cons|apply pool_branchfree_cons]; assumption.
Qed.

Local Lemma set_pool_eta c : set_pool c (oc_pool c) = c.
Proof. destruct c; reflexivity. Qed.

(** One slot of an erasable pool, admitted by its owner's reservation. *)
Local Definition slot_ok (r : ManagedHeap) (t : thread sE Bn) : Prop :=
  thread_ok t /\ confined r t.

Local Lemma slot_ok_equ r t u : t ≅ u -> slot_ok r t -> slot_ok r u.
Proof. intros E [Ht Hc]; split; [exact (thread_ok_equ _ _ E Ht)|exact (confined_equ _ _ _ E Hc)]. Qed.

Local Lemma slot_ok_headed r t u : slot_ok r t -> headed t u -> slot_ok r u.
Proof.
  intros [Ht Hc] Hh; split; [exact (thread_ok_headed _ _ Hh Ht)|exact (confined_headed _ _ _ Hc Hh)].
Qed.

Local Lemma slot_ok_step r t : slot_ok r (Step t) -> slot_ok r t.
Proof. intros [Ht Hc]; split; [exact (thread_ok_step _ Ht)|exact (framable_step_inv _ _ Hc)]. Qed.

Local Lemma slot_ok_vis r {Y} (e : CEff Y) k x : slot_ok r (Vis e k) -> slot_ok r (k x).
Proof.
  intros [Ht Hc]; split; [exact (thread_ok_vis _ _ x Ht)|exact (proj2 (framable_vis_inv _ _ _ Hc) x)].
Qed.

Local Definition pool_slots_ok (an : side -> ManagedHeap) {n} (v : pool sE Bn n)
  (g : Vector.t side n) : Prop := forall j, slot_ok (an (g $ j)) (v $ j).

Local Lemma erasable_slots c :
  erasable c <-> owned_wf c /\ pool_slots_ok (oc_anchor c) (tp_threads (oc_pool c)) (tp_tags (oc_pool c)).
Proof.
  split.
  - intros (W & F & Bf & Cf); split; [exact W|intro j; split; [split; [apply F|apply Bf]|apply Cf]].
  - intros [W Hv]; refine (conj W (conj _ (conj _ _))); intro j; apply (Hv j).
Qed.

Local Lemma pool_slots_replace an {n} (v : pool sE Bn n) g j t :
  pool_slots_ok an v g -> slot_ok (an (g $ j)) t -> pool_slots_ok an (v @ j := t) g.
Proof.
  intros Hv Ht k; destruct (Fin.eq_dec j k) as [<-|Hjk].
  - rewrite Vector.nth_replace_eq; exact Ht.
  - rewrite Vector.nth_replace_neq by congruence; apply Hv.
Qed.

Local Lemma pool_slots_remove an {n} (v : pool sE Bn (S n)) g j :
  pool_slots_ok an v g -> pool_slots_ok an (v -- j) (g -- j).
Proof. intro H; exact (vector_remove_pointwise (fun t s => slot_ok (an s) t) v g j (fun k _ => H k)). Qed.

Local Lemma pool_slots_cons an {n} (v : pool sE Bn n) g t s :
  slot_ok (an s) t -> pool_slots_ok an v g -> pool_slots_ok an (t :: v) (s :: g).
Proof. intros Ht Hv k; dependent destruction k; [exact Ht|apply Hv]. Qed.

Local Lemma vector_remove_replace {A n} (v : Vector.t A (S n)) j x :
  vector_remove (Vector.replace v j x) j = vector_remove v j.
Proof.
  revert v j; induction n as [|n IH]; intros v j;
    dependent destruction v; dependent destruction j; cbn [Vector.replace Vector.caseS' Vector.caseS].
  - rewrite !vector_remove_head; reflexivity.
  - inversion j.
  - rewrite !vector_remove_head; reflexivity.
  - rewrite !vector_remove_tail, IH; reflexivity.
Qed.


(** ** Erasure *)

Local Lemma headed_obs t ot : observe t = ot -> headed t (go ot).
Proof. intro H; exists 0; exact (observe_equ_go _ _ H). Qed.


Local Lemma Forall2_nth_error_r {A B} (P : A -> B -> Prop) l1 l2 k y :
  List.Forall2 P l1 l2 -> List.nth_error l2 k = Some y ->
  exists x, List.nth_error l1 k = Some x /\ P x y.
Proof.
  intro H; revert k; induction H as [|x0 y0 l1 l2 Hxy _ IH]; intros [|k] Hk; cbn in *;
    try discriminate; [injection Hk as <-; eauto|eauto].
Qed.

(** Every slot of [q] has an equivalent slot at the same position in [p]. *)
Lemma tp_equ_slot p q (j : Fin.t (tp_size q)) :
  tp_equ p q ->
  exists j0 : Fin.t (tp_size p), fin_nat j0 = fin_nat j /\
    (tp_threads p $ j0) ≅ (tp_threads q $ j) /\ (tp_tags p $ j0) = (tp_tags q $ j).
Proof.
  intros [HF _].
  destruct (Forall2_nth_error_r _ _ _ _ _ HF (tp_slots_nth_error q j)) as ([t s] & Hn & [Ht Hs]).
  assert (Hlt : fin_nat j < tp_size p).
  { rewrite <- tp_slots_length; apply List.nth_error_Some; congruence. }
  assert (Hj0 : fin_nat (Fin.of_nat_lt Hlt) = fin_nat j).
  { unfold fin_nat; rewrite Fin.to_nat_of_nat; reflexivity. }
  exists (Fin.of_nat_lt Hlt); split; [exact Hj0|].
  pose proof (tp_slots_nth_error p (Fin.of_nat_lt Hlt)) as Hp; rewrite Hj0, Hn in Hp.
  injection Hp as -> ->; split; assumption.
Qed.

Lemma erasable_equ c d : owned_equ c d -> erasable c -> erasable d.
Proof.
  intros E He; apply erasable_slots in He as [W Hv]; apply erasable_slots.
  split; [exact (owned_wf_equ c d E W)|intro j].
  destruct (tp_equ_slot _ _ j (proj1 E)) as (j0 & _ & Et & Eg).
  pose proof E as (_ & Ea & _).
  rewrite <- Eg, <- (managed_heap_ext _ _ (Ea (tp_tags (oc_pool c) $ j0))).
  exact (slot_ok_equ _ _ _ Et (Hv j0)).
Qed.

(** A projection keeps its lineage's slots and reservation. *)
Lemma erasable_project i c : erasable c -> erasable (project i c).
Proof.
  intro He; apply erasable_slots in He as [W Hv]; apply erasable_slots.
  split; [exact (owned_wf_project i c W)|intro r].
  destruct (project_index_inv i (oc_pool c) r) as (j & Hj & _ & Et & Eg).
  change (slot_ok (side_only (oc_anchor c) i managed_empty
    (tp_tags (project_pool i (oc_pool c)) $ r)) (tp_threads (project_pool i (oc_pool c)) $ r)).
  rewrite Eg, Et; unfold side_only; rewrite (proj2 (side_eqb_spec i i) eq_refl), <- Hj; apply Hv.
Qed.


(** ** Canonical runner and lineage operational support *)

Import Kripke.


(** Selection contributes one raw step; finite erased actions contribute none. *)
Lemma owned_interp_select c n v g :
  owned_interp (set_pool c (mk_pool (S n) v g None)) ~
  brS (branchn (S n))
    (fun j => owned_interp (set_pool c (mk_pool (S n) v g (Some j)))).
Proof.
  change (RHS (S n) v None (joined_state c) ~
    brS (branchn (S n)) (fun j => RHS (S n) v (Some j) (joined_state c))).
  apply interp_schedule_nd_select.
Qed.

Lemma owned_interp_equ_equ c d : owned_equ c d -> owned_interp c ≅ owned_interp d.
Proof.
  intro E.
  assert (Hs : joined_state c = joined_state d).
  { unfold joined_state, global_count.
    pose proof E as (_ & _ & _ & Hctx & Hb & Hn).
    rewrite (joined_heap_equ c d E), Hctx, Hb, (Hn Child), (Hn Parent).
    reflexivity. }
  unfold owned_interp; rewrite Hs.
  destruct (oc_pool c) as [n v g f] eqn:Hc;
    destruct (oc_pool d) as [m w h k] eqn:Hd.
  pose proof (proj1 E) as Ep; rewrite Hc, Hd in Ep.
  pose proof (tp_equ_size _ _ Ep) as En; cbn in En; subst m.
  apply tp_equ_mk in Ep as (Hp & _ & <-).
  cbn [tp_size tp_threads tp_focus].
  apply interp_schedule_nd_equ; exact Hp.
Qed.

Lemma owned_interp_equ c d : owned_equ c d -> owned_interp c ~ owned_interp d.
Proof.
  intro E; apply equ_sbisim_subrelation; [typeclasses eauto|exact (owned_interp_equ_equ c d E)].
Qed.

Definition owned_side_ready (i : side) (c : OwnedCfg) : Prop :=
  tp_focus (oc_pool c) = None \/
  exists j, tp_focus (oc_pool c) = Some j /\ Vector.nth (tp_tags (oc_pool c)) j = i.



Lemma owned_interp_terminal c :
  erasable c -> tp_size (oc_pool c) = 0 ->
  owned_interp c ~ (Ret (joined_state c,tt) : (ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).
Proof.
  intros _ Hz; unfold owned_interp.
  destruct (oc_pool c) as [n v g f]; cbn in Hz; subst n.
  destruct f as [j|]; [inversion j|].
  apply equ_sbisim_subrelation; [typeclasses eauto|apply rhs_empty].
Qed.


(** Projected canonical results expose exactly one lineage's state. *)
Lemma owned_joined_state_project i c :
  joined_state (project i c) = local_state i c.
Proof.
  unfold joined_state, local_state, joined_heap, global_count.
  destruct i; cbn [project side_only side_eqb oc_heap oc_ctx oc_base oc_count];
    rewrite ?Nat.add_0_r; f_equal; apply managed_heap_ext.
  - apply (@Pcm.pop_emp_r ManagedHeap
      (@Pcm.ProductPCM Heap Heap HeapModel.HeapPCM HeapModel.HeapPCM)).
    apply Pcm.pdef_emp_r.
  - apply (@Pcm.pop_emp ManagedHeap
      (@Pcm.ProductPCM Heap Heap HeapModel.HeapPCM HeapModel.HeapPCM)).
Qed.

(** * Raw-transition interface

    A raw transition of the shared runner is either a stutter, which keeps
    the state and both lineage runners up to bisimilarity, or a move of one
    lineage, whose state effect and global and local labels are fixed by
    [owned_effect]. *)

(** ** Primitive responses on the split state *)

Definition heap_resp (i : side) (c : OwnedCfg) {Y} (e : heapE Y)
  : option (option (CSLObs (nat * nat)) * Y * OwnedCfg) :=
  let m := oc_heap c i in
  let logged (d : OwnedCfg) := Some (CSLHeap (joined_heap d) : CSLObs (nat * nat)) in
  match e in heapE Y return option (option (CSLObs (nat * nat)) * Y * OwnedCfg) with
  | HRead a => match fst m a with Some v => Some (None, v, c) | None => None end
  | HWrite a v =>
      match fst m a with
      | Some _ => let d := set_heap c i (upd (fst m) a v, snd m) in Some (logged d, tt, d)
      | None => None
      end
  | HAlloc _ => None
  | HFree b =>
      match managed_free m b with
      | Some m' => let d := set_heap c i m' in
          Some (match b with 0 => None | S _ => logged d end, tt, d)
      | None => None
      end
  | HCAS a expected desired =>
      match fst m a with
      | None => None
      | Some current =>
          if Nat.eqb current expected
          then let d := set_heap c i (upd (fst m) a desired, snd m) in Some (logged d, true, d)
          else Some (None, false, c)
      end
  end.

Definition ctx_resp (c : OwnedCfg) {Y} (e : stateE Ctx.Ctx Y)
  : option (option (CSLObs (nat * nat)) * Y * OwnedCfg) :=
  match e in stateE _ Y return option (option (CSLObs (nat * nat)) * Y * OwnedCfg) with
  | Get => Some (None, oc_ctx c, c)
  | Put _ => None
  end.

Definition emit_resp (i : side) (c : OwnedCfg) {Y} (e : writerE (nat * nat) Y)
  : option (option (CSLObs (nat * nat)) * Y * OwnedCfg) :=
  match e in writerE _ Y return option (option (CSLObs (nat * nat)) * Y * OwnedCfg) with
  | Log p => Some (Some (CSLEmit (stamp p (global_count c))), tt, emit_cfg c i)
  end.

(** One primitive of lineage [i]: its logged observation ([None] when
    silent), its answer, and the successor state.  Allocation and context
    writes have no rule; failed primitives have no response. *)
Definition prim_resp (i : side) (c : OwnedCfg) {Y} (e : sE Y)
  : option (option (CSLObs (nat * nat)) * Y * OwnedCfg) :=
  match e with
  | inl1 he => heap_resp i c he
  | inr1 (inl1 se) => ctx_resp c se
  | inr1 (inr1 we) => emit_resp i c we
  end.

Lemma prim_resp_wf i c {Y} (e : sE Y) o y c1 :
  owned_wf c -> prim_resp i c e = Some (o, y, c1) -> owned_wf c1.
Proof.
  intros W H.
  destruct e as [he|[se|we]]; [destruct he as [a|a v|sz|b|a ex de]|destruct se|destruct we as [p]];
    cbn in H.
  - destruct (fst (oc_heap c i) a); inversion H; subst; exact W.
  - destruct (fst (oc_heap c i) a) eqn:Ha; inversion H; subst.
    destruct (write_wf_support _ a v _ (owned_wf_heap _ i W) Ha) as [Wm Sm].
    apply set_heap_wf; assumption.
  - discriminate.
  - destruct (managed_free (oc_heap c i) b) eqn:Hf; inversion H; subst.
    destruct (free_wf_support _ _ _ (owned_wf_heap _ i W) Hf) as [Wm Sm].
    apply set_heap_wf; assumption.
  - destruct (fst (oc_heap c i) a) eqn:Ha; [|discriminate].
    destruct (Nat.eqb n ex); inversion H; subst; [|exact W].
    destruct (write_wf_support _ a de _ (owned_wf_heap _ i W) Ha) as [Wm Sm].
    apply set_heap_wf; assumption.
  - inversion H; subst; exact W.
  - discriminate.
  - inversion H; subst; exact W.
Qed.

(** Primitives never change reservations. *)
Lemma prim_resp_frozen i c {Y} (e : sE Y) o y c1 :
  prim_resp i c e = Some (o, y, c1) -> forall s, oc_anchor c1 s = oc_anchor c s.
Proof.
  revert o y c1; destruct e as [[a|a v|sz|b|a ex de]|[[|x]|[p]]]; cbn;
    repeat destr_inner; intros o y c1 H; try discriminate; injection H as <- <- <-; reflexivity.
Qed.

(** A primitive of one lineage leaves the other projection unchanged. *)
Lemma prim_resp_foreign s i c {Y} (e : sE Y) o y c1 :
  s <> i -> prim_resp s c e = Some (o, y, c1) -> fields_eq (project i c1) (project i c).
Proof.
  intros Hs; revert o y c1; destruct s, i; try congruence;
    destruct e as [[a|a v|sz|b|a ex de]|[[|x]|[p]]]; cbn;
    repeat destr_inner; intros o y c1 H; try discriminate; injection H as <- <- <-; fields_tac.
Qed.

(** The runner's handler agrees with [prim_resp] on success and on fault. *)
Lemma prim_reflect_joined i c {Y} (e : sE Y) :
  owned_wf c -> component_event_ok Y e -> prim_addr_ok (oc_anchor c i) e ->
  match prim_resp i c e with
  | Some (o, y, d) =>
      sh _ e (joined_state c) ≅ emit_list (step_logs o) (Ret (joined_state d, y))
  | None => sh _ e (joined_state c) ≅ Stuck
  end.
Proof.
  intros W Hok Ha.
  destruct e as [he|[se|we]]; [destruct he as [a|a v|size|b|a ex de]|destruct se|destruct we as [p]];
    cbn [prim_resp heap_resp ctx_resp emit_resp component_event_ok prim_addr_ok sh h_sum]
      in Hok, Ha |- *; try contradiction.
  - pose proof (joined_lookup c i a W Ha) as El.
    destruct (fst (oc_heap c i) a) eqn:Ea; cbn [step_logs emit_list List.fold_right].
    + now apply heap_handlerW_rd_some.
    + now apply heap_handlerW_rd_none.
  - pose proof (joined_lookup c i a W Ha) as El.
    destruct (fst (oc_heap c i) a) eqn:Ea; [|now apply heap_handlerW_wr_none].
    pose proof (managed_heap_ext _ _ (joined_write c i a v W ltac:(congruence))) as Ep.
    cbn [step_logs emit_list List.fold_right].
    unfold joined_state; cbn [set_heap oc_ctx global_count oc_base oc_count].
    rewrite Ep; eapply heap_handlerW_wr_some; exact El.
  - unfold joined_state.
    destruct b as [|b].
    + cbn [managed_free Nat.eqb step_logs emit_list List.fold_right].
      erewrite heap_handlerW_free by reflexivity.
      destruct i; reflexivity.
    + destruct Ha as [Hb|Hb]; [discriminate|].
      destruct (managed_free (oc_heap c i) (S b)) as [m'|] eqn:Hf.
      * destruct (joined_free c i (S b) m' W Hf) as (J & HJ & EJ).
        cbn [step_logs emit_list List.fold_right].
        erewrite heap_handlerW_free by exact HJ.
        rewrite (managed_heap_ext _ _ EJ); reflexivity.
      * apply heap_handlerW_free_invalid; exact (joined_free_none c i (S b) W Hb Hf).
  - pose proof (joined_lookup c i a W Ha) as El.
    destruct (fst (oc_heap c i) a) as [cur|] eqn:Ea; [|now apply heap_handlerW_cas_missing].
    destruct (Nat.eqb_spec cur ex) as [->|Hne].
    + pose proof (managed_heap_ext _ _ (joined_write c i a de W ltac:(congruence))) as Ep.
      cbn [step_logs emit_list List.fold_right].
      unfold joined_state; cbn [set_heap oc_ctx global_count oc_base oc_count].
      rewrite Ep; now apply heap_handlerW_cas_success.
    + cbn [step_logs emit_list List.fold_right].
      now apply heap_handlerW_cas_failure with (current:=cur).
  - reflexivity.
  - cbn [step_logs emit_list List.fold_right].
    unfold joined_state; rewrite global_count_emit; reflexivity.
Qed.

(** ** Pool-free state *)

Lemma fields_eq_set_pool c p : fields_eq c (set_pool c p).
Proof. fields_tac. Qed.

Lemma joined_heap_fields c d : fields_eq c d -> joined_heap c = joined_heap d.
Proof. intros (_ & Hh & _); unfold joined_heap; rewrite (Hh Child), (Hh Parent); reflexivity. Qed.

Lemma global_count_fields c d : fields_eq c d -> global_count c = global_count d.
Proof.
  intros (_ & _ & _ & Hb & Hn); unfold global_count; rewrite Hb, (Hn Child), (Hn Parent).
  reflexivity.
Qed.

Lemma joined_state_fields c d : fields_eq c d -> joined_state c = joined_state d.
Proof.
  intro F; pose proof F as (_ & _ & Hx & _).
  unfold joined_state; rewrite (joined_heap_fields c d F), (global_count_fields c d F), Hx.
  reflexivity.
Qed.

Lemma owned_equ_fields c d : owned_equ c d -> fields_eq c d.
Proof.
  intros (_ & Ea & Eh & Ex & Eb & Ec); repeat split; auto;
    intro j; apply managed_heap_ext; auto.
Qed.

Lemma joined_state_equ c d : owned_equ c d -> joined_state c = joined_state d.
Proof. intro E; exact (joined_state_fields c d (owned_equ_fields c d E)). Qed.

Local Lemma set_heap_fields c d i m : fields_eq c d -> fields_eq (set_heap c i m) (set_heap d i m).
Proof.
  intros (Ha & Hh & Hx & Hb & Hc); unfold fields_eq; cbn; unfold side_upd.
  repeat split; auto; intro j; destruct (side_eqb j i); auto.
Qed.

Local Lemma emit_cfg_fields c d i : fields_eq c d -> fields_eq (emit_cfg c i) (emit_cfg d i).
Proof.
  intros (Ha & Hh & Hx & Hb & Hc); unfold fields_eq; cbn; unfold side_upd.
  repeat split; auto; intro j; destruct (side_eqb j i); auto; rewrite ?Hb, ?Hc; reflexivity.
Qed.

(** ** Stutters and moves *)

(** Effect of one retained raw step of lineage [i]: global observation, local
    observation, successor state.  [None] is τ. *)
Variant owned_effect (i : side) (c : OwnedCfg)
  : option (CSLObs (nat * nat)) -> option (CSLObs (nat * nat)) -> OwnedCfg -> Prop :=
| OeTau c' : fields_eq c c' -> owned_effect i c None None c'
| OeHeap m c' : fields_eq (set_heap c i m) c' ->
    owned_effect i c (Some (CSLHeap (joined_heap c')))
      (Some (CSLHeap (joined_heap (project i c')))) c'
| OeEmit x c' : fields_eq (emit_cfg c i) c' ->
    owned_effect i c (Some (CSLEmit (stamp x (global_count c))))
      (Some (CSLEmit (stamp x (oc_base c + oc_count c i)))) c'.

(** Same state, bisimilar shared and projected runners. *)
Definition owned_stutter (c c' : OwnedCfg) : Prop :=
  fields_eq c c' /\ erasable c' /\
  owned_interp c ~ owned_interp c' /\
  forall i, owned_interp (project i c) ~ owned_interp (project i c').

(** One retained raw transition of the shared runner, performed by lineage [i]:
    the same transition of [i]'s projection, and none of the other one's. *)
Definition owned_move (i : side) (c : OwnedCfg)
    (og ol : option (CSLObs (nat * nat))) (c' : OwnedCfg) : Prop :=
  owned_effect i c og ol c' /\ erasable c' /\ owned_side_ready i c' /\
  (exists T, trans (step_label og) (owned_interp c) T /\ T ~ owned_interp c') /\
  (exists U, trans (step_label ol) (owned_interp (project i c)) U /\
     U ~ owned_interp (project i c')) /\
  owned_interp (project (other i) c') ~ owned_interp (project (other i) c).

Lemma owned_stutter_refl c : erasable c -> owned_stutter c c.
Proof.
  intro He; split; [apply fields_eq_refl|split; [exact He|split; [reflexivity|intro; reflexivity]]].
Qed.

Lemma owned_stutter_trans c d e : owned_stutter c d -> owned_stutter d e -> owned_stutter c e.
Proof.
  intros (F1 & _ & G1 & L1) (F2 & He & G2 & L2).
  split; [exact (fields_eq_trans _ _ _ F1 F2)|split; [exact He|split]].
  - etransitivity; eassumption.
  - intro i; etransitivity; [apply L1|apply L2].
Qed.

Lemma owned_stutter_equ c d : erasable c -> owned_equ c d -> owned_stutter c d.
Proof.
  intros He E; split; [exact (owned_equ_fields _ _ E)|split; [exact (erasable_equ _ _ E He)|]].
  split; [exact (owned_interp_equ _ _ E)|intro i; apply owned_interp_equ, project_equ, E].
Qed.

Local Lemma owned_effect_fields_l i c d og ol c' :
  fields_eq c d -> owned_effect i d og ol c' -> owned_effect i c og ol c'.
Proof.
  intros F [c0 F0|m c0 F0|x c0 F0].
  - exact (OeTau i c c0 (fields_eq_trans _ _ _ F F0)).
  - exact (OeHeap i c m c0 (fields_eq_trans _ _ _ (set_heap_fields _ _ i m F) F0)).
  - pose proof F as (_ & _ & _ & Hb & Hn).
    rewrite <- (global_count_fields c d F), <- Hb, <- Hn.
    exact (OeEmit i c x c0 (fields_eq_trans _ _ _ (emit_cfg_fields _ _ i F) F0)).
Qed.

Local Lemma owned_effect_fields_r i c og ol c' d :
  owned_effect i c og ol c' -> fields_eq c' d -> owned_effect i c og ol d.
Proof.
  intros [c0 F0|m c0 F0|x c0 F0] F.
  - exact (OeTau i c d (fields_eq_trans _ _ _ F0 F)).
  - rewrite (joined_heap_fields _ _ F), (joined_heap_fields _ _ (fields_eq_project i _ _ F)).
    exact (OeHeap i c m d (fields_eq_trans _ _ _ F0 F)).
  - exact (OeEmit i c x d (fields_eq_trans _ _ _ F0 F)).
Qed.

Lemma owned_move_stutter_l i c d og ol c' :
  owned_stutter c d -> owned_move i d og ol c' -> owned_move i c og ol c'.
Proof.
  intros (F & _ & G & L) (Hef & He & Hr & (T & HT & ET) & (U & HU & EU) & Ho).
  split; [exact (owned_effect_fields_l _ _ _ _ _ _ F Hef)|split; [exact He|split; [exact Hr|]]].
  split; [|split].
  - destruct (sbisim_trans_l _ _ _ _ (symmetry G) HT) as (T' & HT' & ET').
    exists T'; split; [exact HT'|etransitivity; [symmetry; exact ET'|exact ET]].
  - destruct (sbisim_trans_l _ _ _ _ (symmetry (L i)) HU) as (U' & HU' & EU').
    exists U'; split; [exact HU'|etransitivity; [symmetry; exact EU'|exact EU]].
  - etransitivity; [exact Ho|symmetry; apply L].
Qed.

Lemma owned_move_stutter_r i c og ol c' d :
  owned_move i c og ol c' -> owned_stutter c' d -> owned_side_ready i d ->
  owned_move i c og ol d.
Proof.
  intros (Hef & _ & _ & (T & HT & ET) & (U & HU & EU) & Ho) (F & He & G & L) Hr.
  split; [exact (owned_effect_fields_r _ _ _ _ _ _ Hef F)|split; [exact He|split; [exact Hr|]]].
  split; [exists T; split; [exact HT|etransitivity; eassumption]|split].
  - exists U; split; [exact HU|etransitivity; [exact EU|apply L]].
  - etransitivity; [symmetry; apply L|exact Ho].
Qed.

Lemma owned_effect_frozen i c og ol c' : owned_effect i c og ol c' ->
  (forall j, oc_anchor c' j = oc_anchor c j) /\ oc_ctx c' = oc_ctx c /\ oc_base c' = oc_base c /\
  oc_heap c' (other i) = oc_heap c (other i) /\ oc_count c' (other i) = oc_count c (other i).
Proof.
  intros [c0 F|m c0 F|x c0 F]; destruct F as (Ha & Hh & Hx & Hb & Hc);
    cbn [set_heap emit_cfg oc_anchor oc_heap oc_ctx oc_base oc_count] in Ha, Hh, Hx, Hb, Hc;
    unfold side_upd in Hh, Hc.
  all: split; [intro j; symmetry; apply Ha|]; split; [symmetry; exact Hx|];
    split; [symmetry; exact Hb|]; split; [rewrite <- Hh|rewrite <- Hc]; destruct i; reflexivity.
Qed.

(** ** Primitive responses of a projection *)

(** A primitive of lineage [i] answers identically on its projection, with
    the same silent or observable shape and the projected effect. *)
Lemma prim_resp_project i c {Y} (e : sE Y) :
  match prim_resp i c e, prim_resp i (project i c) e with
  | Some (o, y, c1), Some (o', y', c1') =>
      y = y' /\ fields_eq c1' (project i c1) /\
      match o, o' with
      | None, None => fields_eq c c1
      | Some x, Some x' => owned_effect i c (Some x) (Some x') c1
      | _, _ => False
      end
  | None, None => True
  | _, _ => False
  end.
Proof.
  destruct i, e as [[a|a v|sz|[|b]|a ex de]|[[|x]|[p]]];
    cbn [prim_resp heap_resp ctx_resp emit_resp project oc_heap side_only side_eqb
      managed_free Nat.eqb];
    repeat destr_inner; try exact I;
    (split; [reflexivity|split; [fields_tac|]]);
    match goal with
    | |- fields_eq _ _ => fields_tac
    | |- owned_effect ?s ?c (Some (CSLHeap _)) _ ?d =>
        exact (OeHeap s c (oc_heap d s) d ltac:(fields_tac))
    | |- owned_effect ?s ?c (Some (CSLEmit _)) _ ?d =>
        unfold global_count; cbn [oc_base oc_count side_only side_eqb project];
        rewrite ?Nat.add_0_r; exact (OeEmit s c _ d ltac:(fields_tac))
    end.
Qed.

(** ** Exact heads of a focused slot

    One case analysis of the focused head gives the head of the shared runner,
    the head of the owner's projection, and the other projection's successor. *)

Local Lemma side_other_neq i : i <> other i.
Proof. destruct i; discriminate. Qed.

Local Lemma side_cases i s : s = i \/ s = other i.
Proof. destruct i, s; auto. Qed.

Local Lemma owned_interp_eta c n v g f :
  oc_pool c = mk_pool n v g f -> owned_interp c = owned_interp (set_pool c (mk_pool n v g f)).
Proof. intro Hp; rewrite <- Hp, set_pool_eta; reflexivity. Qed.

Local Lemma owned_interp_project_pool i c p n w h f :
  project_pool i p = mk_pool n w h f ->
  owned_interp (project i (set_pool c p)) = RHS n w f (joined_state (project i c)).
Proof. intro Hq; rewrite project_set_pool, Hq; reflexivity. Qed.

Local Lemma owned_interp_local i c c' p q :
  tp_equ (project_pool i p) q -> fields_eq c' (project i c) ->
  owned_interp (project i (set_pool c p)) ≅ owned_interp (set_pool c' q).
Proof.
  intros Hp F; apply owned_interp_equ_equ, owned_equ_pool_fields; [exact Hp|].
  exact (fields_eq_sym _ _ F).
Qed.

Local Lemma owned_equ_foreign i c c' p :
  tp_equ (project_pool i p) (project_pool i (oc_pool c)) ->
  fields_eq (project i c') (project i c) ->
  owned_equ (project i (set_pool c' p)) (project i c).
Proof. intros Hp F; apply owned_equ_pool_fields; [exact Hp|exact F]. Qed.

Local Lemma erasable_pool c n v g f : erasable c -> oc_pool c = mk_pool n v g f ->
  owned_wf c /\ pool_slots_ok (oc_anchor c) v g.
Proof. intros He Hp; apply erasable_slots in He as [W Hv]; rewrite Hp in Hv; split; [exact W|exact Hv]. Qed.

Local Lemma erasable_repool c n v g f : owned_wf c -> pool_slots_ok (oc_anchor c) v g ->
  erasable (set_pool c (mk_pool n v g f)).
Proof. intros W Hv; apply erasable_slots; split; [exact W|exact Hv]. Qed.

Local Lemma pool_slots_anchor an an' {n} (v : pool sE Bn n) g :
  (forall s, an s = an' s) -> pool_slots_ok an v g -> pool_slots_ok an' v g.
Proof. intros E Hv k; rewrite <- E; apply Hv. Qed.

(** The owner's projection of a focused pool, and its successors. *)
Local Lemma pool_local_view n (v : pool sE Bn (S n)) g j :
  exists m w h r,
    project_pool (g $ j) (mk_pool (S n) v g (Some j)) = mk_pool (S m) w h (Some r) /\
    (w $ r) = (v $ j) /\ (h $ r) = (g $ j) /\
    (forall t (b : bool), tp_equ
      (project_pool (g $ j) (mk_pool (S n) (v @ j := t) g (if b then Some j else None)))
      (mk_pool (S m) (w @ r := t) h (if b then Some r else None))) /\
    tp_equ (project_pool (g $ j) (mk_pool n (v -- j) (g -- j) None))
      (mk_pool m (w -- r) (h -- r) None) /\
    (forall x y, tp_equ
      (project_pool (g $ j)
        (mk_pool (S (S n)) (x :: (v @ j := y)) ((g $ j) :: g) (Some (Fin.FS j))))
      (mk_pool (S (S m)) (x :: (w @ r := y)) ((h $ r) :: h) (Some (Fin.FS r)))).
Proof.
  pose proof (project_focused_index (g $ j) (mk_pool (S n) v g (Some j)) j eq_refl eq_refl) as Hi.
  destruct (project_pool (g $ j) (mk_pool (S n) v g (Some j))) as [m w h fq] eqn:Hq in Hi.
  cbn [tp_size tp_threads tp_tags tp_focus] in Hi.
  destruct Hi as (r & Hr & Ht & Hg & Hf); subst fq; destruct m as [|m]; [inversion r|].
  pose proof (projection_slots _ _ _ _ _ _ Hq) as Hslots.
  exists m, w, h, r; split; [exact Hq|split; [exact Ht|split; [exact Hg|split; [|split]]]].
  - intros t b; exact (project_replace_equ _ _ _ v g w h j r t b Hslots eq_refl Hr).
  - exact (project_remove_equ _ _ _ v g w h j r Hslots eq_refl Hr).
  - intros x y; exact (project_fork_equ _ _ _ v g w h j r x y Hslots eq_refl Hg Hr).
Qed.

Local Definition vis_node (o : option (CSLObs (nat * nat)))
    (T : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) :=
  match o with None => Step T | Some x => Vis (Log x) (fun _ => T) end.

Local Lemma vis_node_trans o T : trans (step_label o) (vis_node o T) T.
Proof. destruct o; cbn [vis_node step_label]; [apply (trans_vis (Log c) tt (fun _ => T))|apply trans_step]. Qed.

Local Lemma vis_node_trans_inv o T l U : trans l (vis_node o T) U -> l = step_label o /\ U ≅ T.
Proof.
  destruct o; cbn [vis_node]; intro H.
  - apply trans_vis_inv in H as [[] [E ->]]; split; [reflexivity|exact E].
  - apply trans_step_inv in H as [E ->]; split; [reflexivity|exact E].
Qed.

Local Lemma vis_node_equ o T U : T ≅ U -> vis_node o T ≅ vis_node o U.
Proof.
  intro E; destruct o; cbn [vis_node]; [apply vis_equ_node; intros _; exact E|step; constructor; exact E].
Qed.

(** A silent head: a positive guard prefix on both runners. *)
Local Definition silent_head i c d (k kl : nat) : Prop :=
  owned_stutter c d /\ owned_side_ready i d /\
  owned_interp c ≅ guards (S k) (owned_interp d) /\
  owned_interp (project i c) ≅ guards (S kl) (owned_interp (project i d)) /\
  owned_equ (project (other i) d) (project (other i) c).

(** A retained head: one transition of each runner. *)
Local Definition visible_head i c og ol d : Prop :=
  owned_move i c og ol d /\
  owned_interp c ≅ vis_node og (guards 2 (owned_interp d)) /\
  owned_interp (project i c) ≅ vis_node ol (guards 2 (owned_interp (project i d))).

Local Lemma silent_head_intro i c d k kl :
  fields_eq c d -> erasable d -> owned_side_ready i d ->
  owned_interp c ≅ guards (S k) (owned_interp d) ->
  owned_interp (project i c) ≅ guards (S kl) (owned_interp (project i d)) ->
  owned_equ (project (other i) d) (project (other i) c) -> silent_head i c d k kl.
Proof.
  intros F He Hr G L O; split; [|split; [exact Hr|split; [exact G|split; [exact L|exact O]]]].
  split; [exact F|split; [exact He|split]].
  - rewrite G, guards_sbisim; reflexivity.
  - intro s; destruct (side_cases i s) as [->| ->].
    + rewrite L, guards_sbisim; reflexivity.
    + symmetry; apply owned_interp_equ, O.
Qed.

Local Lemma visible_head_intro i c og ol d :
  owned_effect i c og ol d -> erasable d -> owned_side_ready i d ->
  owned_interp c ≅ vis_node og (guards 2 (owned_interp d)) ->
  owned_interp (project i c) ≅ vis_node ol (guards 2 (owned_interp (project i d))) ->
  owned_equ (project (other i) d) (project (other i) c) -> visible_head i c og ol d.
Proof.
  intros F He Hr G L O; split; [|split; [exact G|exact L]].
  split; [exact F|split; [exact He|split; [exact Hr|split; [|split]]]].
  - exists (guards 2 (owned_interp d)); split; [rewrite G; apply vis_node_trans|apply guards_sbisim].
  - exists (guards 2 (owned_interp (project i d))); split;
      [rewrite L; apply vis_node_trans|apply guards_sbisim].
  - apply owned_interp_equ, O.
Qed.

Local Lemma head_ret c n v g j :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) -> observe (v $ j) = RetF tt ->
  silent_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))
    (set_pool c (mk_pool n (v -- j) (g -- j) None)) 0 0.
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & _ & Hrem & _).
  apply silent_head_intro; [fields_tac|exact (erasable_repool _ _ _ _ _ W (pool_slots_remove _ _ _ _ Hv))
    |left; reflexivity|exact (rhs_ret n v j _ H)| |].
  - rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq).
    rewrite (rhs_ret m w r _ ltac:(rewrite Hw; exact H)); cbn [guards]; apply guard_equ_node.
    symmetry; exact (owned_interp_local _ _ _ _ _ Hrem (fields_eq_refl _)).
  - apply owned_equ_foreign; [exact (project_foreign_remove_equ _ _ v g j (side_other_neq _))|fields_tac].
Qed.

Local Lemma head_stuck c n v g j : observe (v $ j) = StuckF ->
  owned_interp (set_pool c (mk_pool (S n) v g (Some j))) ≅ Stuck /\
  owned_interp (project (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))) ≅ Stuck.
Proof.
  intro H; destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _).
  split; [exact (rhs_stuck n v j _ H)|].
  rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq).
  exact (rhs_stuck m w r _ ltac:(rewrite Hw; exact H)).
Qed.

Local Lemma head_step c n v g j t :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) -> observe (v $ j) = StepF t ->
  visible_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j))) None None
    (set_pool c (mk_pool (S n) (v @ j := t) g (Some j))).
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & Hrep & _).
  apply visible_head_intro.
  - apply OeTau; fields_tac.
  - apply erasable_repool; [exact W|apply pool_slots_replace; [exact Hv|]].
    exact (slot_ok_step _ _ (slot_ok_headed _ _ _ (Hv j) (headed_obs _ _ H))).
  - right; exists j; split; reflexivity.
  - exact (rhs_step n v j t _ H).
  - rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq), (rhs_step m w r t _ ltac:(rewrite Hw; exact H)).
    apply (vis_node_equ None), guards_equ; symmetry.
    exact (owned_interp_local _ _ _ _ _ (Hrep t true) (fields_eq_refl _)).
  - apply owned_equ_foreign;
      [exact (project_foreign_replace_equ _ _ v g j t true (side_other_neq _))|fields_tac].
Qed.

Local Lemma head_guard c n v g j t :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) -> observe (v $ j) = GuardF t ->
  silent_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))
    (set_pool c (mk_pool (S n) (v @ j := t) g (Some j))) 0 0.
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & Hrep & _).
  apply silent_head_intro;
    [fields_tac| |right; exists j; split; reflexivity|exact (rhs_guard n v j t _ H)| |].
  - apply erasable_repool; [exact W|apply pool_slots_replace; [exact Hv|]].
    exact (slot_ok_headed _ _ _ (Hv j) (ex_intro _ 1 (observe_equ_go _ _ H))).
  - rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq), (rhs_guard m w r t _ ltac:(rewrite Hw; exact H)).
    cbn [guards]; apply guard_equ_node; symmetry.
    exact (owned_interp_local _ _ _ _ _ (Hrep t true) (fields_eq_refl _)).
  - apply owned_equ_foreign;
      [exact (project_foreign_replace_equ _ _ v g j t true (side_other_neq _))|fields_tac].
Qed.

Local Lemma head_yield c n v g j k :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) ->
  observe (v $ j) = VisF (inl1 Yield : CEff unit) k ->
  silent_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))
    (set_pool c (mk_pool (S n) (v @ j := k tt) g None)) 0 0.
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & Hrep & _).
  apply silent_head_intro; [fields_tac| |left; reflexivity|exact (rhs_yield n v j k _ H)| |].
  - apply erasable_repool; [exact W|apply pool_slots_replace; [exact Hv|]].
    exact (slot_ok_vis _ _ _ tt (slot_ok_headed _ _ _ (Hv j) (headed_obs _ _ H))).
  - rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq), (rhs_yield m w r k _ ltac:(rewrite Hw; exact H)).
    cbn [guards]; apply guard_equ_node; symmetry.
    exact (owned_interp_local _ _ _ _ _ (Hrep (k tt) false) (fields_eq_refl _)).
  - apply owned_equ_foreign;
      [exact (project_foreign_replace_equ _ _ v g j (k tt) false (side_other_neq _))|fields_tac].
Qed.

Local Lemma head_fork c n v g j k :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) ->
  observe (v $ j) = VisF (inr1 (inl1 Fork) : CEff bool) k ->
  silent_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))
    (set_pool c (mk_pool (S (S n)) (k true :: (v @ j := k false)) ((g $ j) :: g)
      (Some (Fin.FS j)))) 0 0.
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & _ & _ & Hfork).
  pose proof (slot_ok_headed _ _ _ (Hv j) (headed_obs _ _ H)) as Hs.
  apply silent_head_intro; [fields_tac| |right; exists (Fin.FS j); split; reflexivity
    |exact (rhs_fork n v j k _ H)| |].
  - apply erasable_repool; [exact W|].
    apply pool_slots_cons; [exact (slot_ok_vis _ _ _ true Hs)|].
    apply pool_slots_replace; [exact Hv|exact (slot_ok_vis _ _ _ false Hs)].
  - rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq), (rhs_fork m w r k _ ltac:(rewrite Hw; exact H)).
    cbn [guards]; apply guard_equ_node; symmetry.
    exact (owned_interp_local _ _ _ _ _ (Hfork (k true) (k false)) (fields_eq_refl _)).
  - apply owned_equ_foreign;
      [exact (project_foreign_fork_equ _ _ v g j (k true) (k false) (side_other_neq _))|fields_tac].
Qed.

Local Lemma head_prim c n v g j {Y} (e : sE Y) k :
  erasable (set_pool c (mk_pool (S n) v g (Some j))) ->
  observe (v $ j) = VisF (inr1 (inr1 e)) k ->
  match prim_resp (g $ j) c e with
  | None => owned_interp (set_pool c (mk_pool (S n) v g (Some j))) ≅ Stuck /\
      owned_interp (project (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))) ≅ Stuck
  | Some (None, y, c1) => silent_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))
      (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j))) 1 1
  | Some (Some o, y, c1) => exists ol,
      visible_head (g $ j) (set_pool c (mk_pool (S n) v g (Some j))) (Some o) (Some ol)
        (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j)))
  end.
Proof.
  intros He H; destruct (erasable_pool _ _ _ _ _ He eq_refl) as [W Hv].
  destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & Hrep & _).
  pose proof (slot_ok_headed _ _ _ (Hv j) (headed_obs _ _ H)) as Hs.
  assert (Hok : component_event_ok Y e) by exact (thread_ok_vis_ok e k (proj1 Hs)).
  assert (Ha : prim_addr_ok (oc_anchor c (g $ j)) e)
    by exact (confined_prim _ _ e k (proj2 (Hv j)) (headed_obs _ _ H)).
  assert (Ha' : prim_addr_ok (oc_anchor (project (g $ j) c) (g $ j)) e).
  { cbn [project oc_anchor]; unfold side_only; rewrite (proj2 (side_eqb_spec _ _) eq_refl); exact Ha. }
  pose proof (prim_reflect_joined (g $ j) c e W Hok Ha) as Rg.
  pose proof (prim_reflect_joined (g $ j) (project (g $ j) c) e (owned_wf_project _ _ W) Hok Ha') as Rl.
  pose proof (prim_resp_project (g $ j) c e) as P.
  assert (EG : owned_interp (set_pool c (mk_pool (S n) v g (Some j))) ≅
    (sh _ e (joined_state c) >>= fun sx =>
      guards 2 (RHS (S n) (v @ j := k (snd sx)) (Some j) (fst sx))))
    by exact (rhs_user n v j e k _ H).
  assert (EL : owned_interp (project (g $ j) (set_pool c (mk_pool (S n) v g (Some j)))) ≅
    (sh _ e (joined_state (project (g $ j) c)) >>= fun sx =>
      guards 2 (RHS (S m) (w @ r := k (snd sx)) (Some r) (fst sx)))).
  { rewrite (owned_interp_project_pool _ _ _ _ _ _ _ Hq).
    exact (rhs_user m w r e k _ ltac:(rewrite Hw; exact H)). }
  destruct (prim_resp (g $ j) c e) as [[[o y] c1]|] eqn:Pg;
    destruct (prim_resp (g $ j) (project (g $ j) c) e) as [[[o' y'] c1']|] eqn:Pl;
    try contradiction.
  - destruct P as (<- & F1 & Ho).
    rewrite Rg, emit_list_ret_bind in EG; rewrite Rl, emit_list_ret_bind in EL.
    cbn [fst snd] in EG, EL.
    assert (Hd : erasable (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j)))).
    { apply erasable_repool; [exact (prim_resp_wf (g $ j) c e _ _ _ W Pg)|].
      apply (pool_slots_anchor (oc_anchor c));
        [intro s; symmetry; exact (prim_resp_frozen _ _ _ _ _ _ Pg s)|].
      apply pool_slots_replace; [exact Hv|exact (slot_ok_vis _ _ _ y Hs)]. }
    assert (Ho' : owned_equ
      (project (other (g $ j)) (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j))))
      (project (other (g $ j)) (set_pool c (mk_pool (S n) v g (Some j))))).
    { apply owned_equ_foreign;
        [exact (project_foreign_replace_equ _ _ v g j (k y) true (side_other_neq _))|].
      exact (prim_resp_foreign _ _ _ e _ _ _ (side_other_neq _) Pg). }
    assert (Hloc : owned_interp (project (g $ j) (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j)))) ≅
      RHS (S m) (w @ r := k y) (Some r) (joined_state c1'))
      by exact (owned_interp_local _ _ _ _ _ (Hrep (k y) true) F1).
    destruct o as [x|], o' as [x'|]; try contradiction.
    + exists x'; apply visible_head_intro.
      * apply (owned_effect_fields_l _ _ c); [fields_tac|].
        apply (owned_effect_fields_r _ _ _ _ c1); [exact Ho|fields_tac].
      * exact Hd.
      * right; exists j; split; reflexivity.
      * rewrite EG; cbn [step_logs vis_node]; rewrite emit_list_cons; reflexivity.
      * rewrite EL; cbn [step_logs vis_node]; rewrite emit_list_cons.
        apply vis_equ_node; intros _; apply guards_equ; symmetry; exact Hloc.
      * exact Ho'.
    + apply silent_head_intro; [exact Ho|exact Hd|right; exists j; split; reflexivity| | |exact Ho'].
      * rewrite EG; reflexivity.
      * rewrite EL; apply guards_equ; symmetry; exact Hloc.
  - rewrite Rg, bind_stuck in EG; rewrite Rl, bind_stuck in EL; split; assumption.
Qed.

Local Definition owned_head (i : side) (c : OwnedCfg) : Prop :=
  (owned_interp c ≅ Stuck /\ owned_interp (project i c) ≅ Stuck) \/
  (exists d k kl, silent_head i c d k kl) \/
  (exists og ol d, visible_head i c og ol d).

Local Lemma owned_head_focused c n v g j :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) -> owned_head (g $ j) c.
Proof.
  intros He Hp.
  replace c with (set_pool c (mk_pool (S n) v g (Some j))) in He |- *
    by (rewrite <- Hp; apply set_pool_eta).
  destruct (erasable_pool _ _ _ _ _ He eq_refl) as [_ Hv].
  destruct (observe (v $ j)) as [[]| |t|t|Y e k|Y b k] eqn:H.
  - right; left; do 3 eexists; exact (head_ret c n v g j He H).
  - left; exact (head_stuck c n v g j H).
  - right; right; do 3 eexists; exact (head_step c n v g j t He H).
  - right; left; do 3 eexists; exact (head_guard c n v g j t He H).
  - revert k H; destruct e as [[]|[[]|e]]; intros k H.
    + right; left; do 3 eexists; exact (head_yield c n v g j k He H).
    + right; left; do 3 eexists; exact (head_fork c n v g j k He H).
    + pose proof (head_prim c n v g j e k He H) as P.
      destruct (prim_resp (g $ j) c e) as [[[[o|] y] c1]|].
      * destruct P as (ol & P); right; right; do 3 eexists; exact P.
      * right; left; do 3 eexists; exact P.
      * left; exact P.
  - exfalso; destruct (Hv j) as [[_ Bf] _]; apply branchfree_unfold in Bf.
    rewrite H in Bf; inversion Bf.
Qed.

(** Selecting a slot of an unfocused pool is one move of its owner. *)
Lemma owned_move_select c n v g (j : Fin.t (S n)) :
  erasable c -> oc_pool c = mk_pool (S n) v g None ->
  owned_move (g $ j) c None None (set_pool c (mk_pool (S n) v g (Some j))).
Proof.
  intros He Hp; destruct (erasable_pool _ _ _ _ _ He Hp) as [W Hv].
  pose proof (project_index (g $ j) (mk_pool (S n) v g None) j eq_refl) as Hi.
  pose proof (project_focus_none (g $ j) (mk_pool (S n) v g None) eq_refl) as Hnone.
  destruct (project_pool (g $ j) (mk_pool (S n) v g None)) as [m w h fq] eqn:Hq in Hi, Hnone.
  cbn [tp_size tp_threads tp_tags tp_focus] in Hi, Hnone; subst fq.
  destruct Hi as (r & Hr & _ & _); destruct m as [|m]; [inversion r|].
  assert (Hl : oc_pool (project (g $ j) c) = mk_pool (S m) w h None)
    by (change (project_pool (g $ j) (oc_pool c) = mk_pool (S m) w h None); rewrite Hp; exact Hq).
  split; [apply OeTau; fields_tac|split; [exact (erasable_repool _ _ _ _ _ W Hv)|split]].
  { right; exists j; split; reflexivity. }
  split; [|split].
  - rewrite (owned_interp_eta _ _ _ _ _ Hp).
    destruct (sbisim_trans_l _ _ _ _ (symmetry (owned_interp_select c n v g))
      (trans_brS _ _ j)) as (T & HT & ET).
    exists T; split; [exact HT|symmetry; exact ET].
  - rewrite (owned_interp_eta _ _ _ _ _ Hl).
    destruct (sbisim_trans_l _ _ _ _ (symmetry (owned_interp_select (project (g $ j) c) m w h))
      (trans_brS _ _ r)) as (U & HU & EU).
    exists U; split; [exact HU|].
    symmetry in EU; etransitivity; [exact EU|].
    apply owned_interp_equ; symmetry; apply owned_equ_pool_fields; [|fields_tac].
    exact (project_select_equ _ _ _ v g w h j r (projection_slots _ _ _ _ _ _ Hq) eq_refl Hr).
  - apply owned_interp_equ, owned_equ_foreign; [|fields_tac].
    rewrite Hp; exact (project_foreign_select_equ _ _ v g j (side_other_neq _)).
Qed.

(** ** Decomposition of raw transitions *)

Local Definition forward_result c l (T : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) : Prop :=
  (exists d i og ol c', owned_stutter c d /\ owned_side_ready i d /\
      owned_move i d og ol c' /\ l = step_label og /\ T ~ owned_interp c') \/
  (exists d, owned_stutter c d /\ tp_size (oc_pool d) = 0 /\
      l = val (joined_state d, tt) /\
      T ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).

Local Lemma forward_result_stutter c d l T :
  owned_stutter c d -> forward_result d l T -> forward_result c l T.
Proof.
  intros S [(d' & i & og & ol & c' & S' & R)|(d' & S' & R)]; [left|right].
  - exists d', i, og, ol, c'; split; [exact (owned_stutter_trans _ _ _ S S')|exact R].
  - exists d'; split; [exact (owned_stutter_trans _ _ _ S S')|exact R].
Qed.

Local Lemma forward_result_move c i og ol c' T :
  erasable c -> owned_side_ready i c -> owned_move i c og ol c' -> T ~ owned_interp c' ->
  forward_result c (step_label og) T.
Proof.
  intros He Hr M E; left; exists c, i, og, ol, c'.
  split; [exact (owned_stutter_refl c He)|split; [exact Hr|split; [exact M|split; [reflexivity|exact E]]]].
Qed.

Local Lemma owned_global_head c : erasable c ->
  (forall l T, trans l (owned_interp c) T -> forward_result c l T) \/
  exists d k, owned_interp c ≅ guards (S k) (owned_interp d) /\ owned_stutter c d.
Proof.
  intro He; destruct (oc_pool c) as [[|n] v g [j|]] eqn:Hp.
  - inversion j.
  - left; intros l T HT; rewrite (owned_interp_eta _ _ _ _ _ Hp) in HT.
    change (trans l (RHS 0 v None (joined_state c)) T) in HT.
    rewrite rhs_empty in HT; apply trans_ret_inv in HT as [ET ->].
    right; exists c; split; [exact (owned_stutter_refl c He)|].
    split; [rewrite Hp; reflexivity|split; [reflexivity|rewrite ET; reflexivity]].
  - destruct (owned_head_focused c n v g j He Hp) as [[Eg _]|[(d & k & kl & Hs)|(og & ol & d & Hs)]].
    + left; intros l T HT; rewrite Eg in HT; exfalso; exact (trans_stuck_inv HT).
    + right; exists d, k; destruct Hs as (S & _ & G & _); split; assumption.
    + left; intros l T HT; destruct Hs as (M & G & _).
      rewrite G in HT; apply vis_node_trans_inv in HT as [-> ET].
      apply (forward_result_move c (g $ j) og ol d); [exact He| |exact M|].
      * unfold owned_side_ready; rewrite Hp; right; exists j; split; reflexivity.
      * rewrite ET; apply guards_sbisim.
  - left; intros l T HT; rewrite (owned_interp_eta _ _ _ _ _ Hp) in HT.
    destruct (sbisim_trans_l _ _ _ _ (owned_interp_select c n v g) HT) as (u & Hu & Eu).
    apply trans_brS_inv in Hu as (j & Eu' & ->).
    apply (forward_result_move c (g $ j) None None (set_pool c (mk_pool (S n) v g (Some j))) T He);
      [unfold owned_side_ready; rewrite Hp; left; reflexivity|exact (owned_move_select c n v g j He Hp)|].
    etransitivity; [exact Eu|rewrite Eu'; reflexivity].
Qed.

Local Lemma owned_trans_aux l ot oT :
  trans_ l ot oT ->
  forall n c, erasable c -> go ot ≅ guards n (owned_interp c) -> forward_result c l (go oT).
Proof.
  intro HT; pose proof HT as Horiginal; induction HT; intros n cfg He Et;
    destruct n as [|n].
  all: try solve
    [pose proof Et as Eg; cbn [guards] in Eg; __step_in_equ Eg;
     lazy [observe _observe] in Eg; inversion Eg].
  all: try solve
    [pose proof Et as Eg; cbn [guards] in Eg; __step_in_equ Eg;
     lazy [observe _observe] in Eg; inversion Eg; subst;
     eapply (IHHT HT n cfg He);
     transitivity t; [symmetry; apply ctree_eta|assumption]].
  all: cbn [guards] in Et;
    destruct (owned_global_head cfg He) as [Hnow|(d & pad & Ehead & Hst)].
  all: try solve [apply Hnow; rewrite <- Et; exact Horiginal].
  all: pose proof Et as Eg; rewrite Ehead in Eg; cbn [guards] in Eg;
    __step_in_equ Eg; lazy [observe _observe] in Eg;
    try solve [inversion Eg].
  inversion Eg; subst; apply (forward_result_stutter _ _ _ _ Hst).
  eapply (IHHT HT pad d (proj1 (proj2 Hst))).
  transitivity t; [symmetry; apply ctree_eta|exact REL].
Qed.

Theorem owned_trans_forward c l T :
  erasable c -> trans l (owned_interp c) T ->
  (exists d i og ol c', owned_stutter c d /\ owned_side_ready i d /\
      owned_move i d og ol c' /\ l = step_label og /\ T ~ owned_interp c') \/
  (exists d, owned_stutter c d /\ tp_size (oc_pool d) = 0 /\
      l = val (joined_state d, tt) /\
      T ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).
Proof.
  intros He HT.
  destruct (owned_trans_aux _ _ _ HT 0 c He ltac:(rewrite <- ctree_eta; reflexivity))
    as [(d & i & og & ol & c' & S & R & M & Hl & ET)|(d & S & Hz & Hl & ET)]; [left|right].
  - exists d, i, og, ol, c'; split; [exact S|split; [exact R|split; [exact M|split; [exact Hl|]]]].
    transitivity (go (observe T));
      [apply equ_sbisim_subrelation; [typeclasses eauto|apply ctree_eta]|exact ET].
  - exists d; split; [exact S|split; [exact Hz|split; [exact Hl|]]].
    transitivity (go (observe T));
      [apply equ_sbisim_subrelation; [typeclasses eauto|apply ctree_eta]|exact ET].
Qed.

Local Definition local_result i c l (U : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)) : Prop :=
  (exists og ol c', owned_move i c og ol c' /\ l = step_label ol /\
      U ~ owned_interp (project i c')) \/
  (exists d, owned_stutter c d /\ tp_size (oc_pool (project i d)) = 0 /\
      tp_focus (oc_pool d) = None /\
      owned_equ (project (other i) d) (project (other i) c) /\
      l = val (local_state i d, tt) /\
      U ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).

Local Lemma local_result_stutter i c d l U :
  owned_stutter c d -> owned_equ (project (other i) d) (project (other i) c) ->
  local_result i d l U -> local_result i c l U.
Proof.
  intros S O [(og & ol & c' & M & R)|(d' & S' & Hz & Hf & O' & R)]; [left|right].
  - exists og, ol, c'; split; [exact (owned_move_stutter_l _ _ _ _ _ _ S M)|exact R].
  - exists d'; split; [exact (owned_stutter_trans _ _ _ S S')|].
    split; [exact Hz|split; [exact Hf|split; [etransitivity; eassumption|exact R]]].
Qed.

Local Lemma owned_local_head i c : erasable c -> owned_side_ready i c ->
  (forall l U, trans l (owned_interp (project i c)) U -> local_result i c l U) \/
  exists d k, owned_interp (project i c) ≅ guards (S k) (owned_interp (project i d)) /\
    owned_stutter c d /\ owned_side_ready i d /\
    owned_equ (project (other i) d) (project (other i) c).
Proof.
  intros He [Hf|(j & Hf & Hj)].
  - left; intros l U HU.
    destruct (oc_pool c) as [n v g f] eqn:Hp; cbn in Hf; subst f.
    pose proof (project_focus_none i (mk_pool n v g None) eq_refl) as Hnone.
    pose proof (project_index_inv i (mk_pool n v g None)) as Hinv.
    destruct (project_pool i (mk_pool n v g None)) as [m w h fq] eqn:Hq in Hnone, Hinv.
    cbn [tp_size tp_threads tp_tags tp_focus] in Hnone, Hinv; subst fq.
    assert (Hl : oc_pool (project i c) = mk_pool m w h None)
      by (change (project_pool i (oc_pool c) = mk_pool m w h None); rewrite Hp; exact Hq).
    destruct m as [|m].
    + destruct (sbisim_trans_l _ _ _ _ (owned_interp_terminal _ (erasable_project i c He)
        ltac:(rewrite Hl; reflexivity)) HU) as (u & Hu & Eu).
      apply trans_ret_inv in Hu as [Eu' ->].
      right; exists c; split; [exact (owned_stutter_refl c He)|].
      split; [rewrite Hl; reflexivity|split; [rewrite Hp; reflexivity|split; [reflexivity|split]]].
      * rewrite owned_joined_state_project; reflexivity.
      * rewrite Eu, Eu'; reflexivity.
    + rewrite (owned_interp_eta _ _ _ _ _ Hl) in HU.
      destruct (sbisim_trans_l _ _ _ _ (owned_interp_select _ m w h) HU) as (u & Hu & Eu).
      apply trans_brS_inv in Hu as (r & Eu' & ->).
      destruct (Hinv r) as (j & Hj & Hr & _ & _).
      destruct n as [|n]; [inversion j|].
      left; exists None, None, (set_pool c (mk_pool (S n) v g (Some j))).
      split; [rewrite <- Hj; exact (owned_move_select c n v g j He Hp)|split; [reflexivity|]].
      etransitivity; [exact Eu|rewrite Eu'].
      apply owned_interp_equ; symmetry; apply owned_equ_pool_fields; [|fields_tac].
      exact (project_select_equ i _ _ v g w h j r (projection_slots _ _ _ _ _ _ Hq) Hj Hr).
  - revert j Hf Hj; destruct (oc_pool c) as [[|n] v g f] eqn:Hp; intros j Hf Hj;
      [inversion j|]; change (Fin.t (S n)) in j; cbn in Hf, Hj; subst f i.
    destruct (owned_head_focused c n v g j He Hp)
      as [[_ L]|[(d & k & kl & Hs)|(og & ol & d & Hs)]].
    + left; intros l U HU; rewrite L in HU; exfalso; exact (trans_stuck_inv HU).
    + right; exists d, kl; destruct Hs as (S & Hr & _ & L & O); auto.
    + left; intros l U HU; destruct Hs as (M & _ & L).
      rewrite L in HU; apply vis_node_trans_inv in HU as [-> EU].
      left; exists og, ol, d; split; [exact M|split; [reflexivity|rewrite EU; apply guards_sbisim]].
Qed.

Local Lemma owned_local_aux i l ot oT :
  trans_ l ot oT ->
  forall n c, erasable c -> owned_side_ready i c ->
  go ot ≅ guards n (owned_interp (project i c)) -> local_result i c l (go oT).
Proof.
  intro HT; pose proof HT as Horiginal; induction HT; intros n cfg He Hr Et;
    destruct n as [|n].
  all: try solve
    [pose proof Et as Eg; cbn [guards] in Eg; __step_in_equ Eg;
     lazy [observe _observe] in Eg; inversion Eg].
  all: try solve
    [pose proof Et as Eg; cbn [guards] in Eg; __step_in_equ Eg;
     lazy [observe _observe] in Eg; inversion Eg; subst;
     eapply (IHHT HT n cfg He Hr);
     transitivity t; [symmetry; apply ctree_eta|assumption]].
  all: cbn [guards] in Et;
    destruct (owned_local_head i cfg He Hr) as [Hnow|(d & pad & Ehead & Hst & Hrd & Ho)].
  all: try solve [apply Hnow; rewrite <- Et; exact Horiginal].
  all: pose proof Et as Eg; rewrite Ehead in Eg; cbn [guards] in Eg;
    __step_in_equ Eg; lazy [observe _observe] in Eg;
    try solve [inversion Eg].
  inversion Eg; subst; apply (local_result_stutter _ _ _ _ _ Hst Ho).
  eapply (IHHT HT pad d (proj1 (proj2 Hst)) Hrd).
  transitivity t; [symmetry; apply ctree_eta|exact REL].
Qed.

Theorem owned_local_lift i c l U :
  erasable c -> owned_side_ready i c -> trans l (owned_interp (project i c)) U ->
  (exists og ol c', owned_move i c og ol c' /\ l = step_label ol /\
      U ~ owned_interp (project i c')) \/
  (exists d, owned_stutter c d /\ tp_size (oc_pool (project i d)) = 0 /\
      tp_focus (oc_pool d) = None /\
      owned_equ (project (other i) d) (project (other i) c) /\
      l = val (local_state i d, tt) /\
      U ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).
Proof.
  intros He Hr HT.
  destruct (owned_local_aux i _ _ _ HT 0 c He Hr ltac:(rewrite <- ctree_eta; reflexivity))
    as [(og & ol & c' & M & Hl & EU)|(d & S & Hz & Hf & O & Hl & EU)]; [left|right].
  - exists og, ol, c'; split; [exact M|split; [exact Hl|]].
    transitivity (go (observe U));
      [apply equ_sbisim_subrelation; [typeclasses eauto|apply ctree_eta]|exact EU].
  - exists d; split; [exact S|split; [exact Hz|split; [exact Hf|split; [exact O|split; [exact Hl|]]]]].
    transitivity (go (observe U));
      [apply equ_sbisim_subrelation; [typeclasses eauto|apply ctree_eta]|exact EU].
Qed.

(** ** Unfocused pools *)

Lemma owned_unfocused_tau c l T :
  tp_focus (oc_pool c) = None -> 0 < tp_size (oc_pool c) ->
  trans l (owned_interp c) T -> l = τ.
Proof.
  intros Hf Hn HT; rewrite <- (set_pool_eta c) in HT.
  destruct (oc_pool c) as [[|n] v g f]; cbn in Hf, Hn; [lia|subst f].
  destruct (sbisim_trans_l _ _ _ _ (owned_interp_select c n v g) HT) as (u & Hu & _).
  apply trans_brS_inv in Hu as (? & _ & Hl); exact Hl.
Qed.

Lemma owned_unfocused_live c w :
  tp_focus (oc_pool c) = None -> 0 < tp_size (oc_pool c) -> not_done w ->
  exists u, ktrans (owned_interp c) w u w.
Proof.
  intros Hf Hn Hw; rewrite <- (set_pool_eta c).
  destruct (oc_pool c) as [[|n] v g f]; cbn in Hf, Hn; [lia|subst f].
  destruct (sbisim_trans_l _ _ _ _ (symmetry (owned_interp_select c n v g))
    (trans_brS _ _ Fin.F1)) as (u & Hu & _).
  exists u; apply KtransTau; assumption.
Qed.

(** ** Pool-shape introduction *)

Local Lemma project_focused_view i c n v g j :
  oc_pool c = mk_pool (S n) v g (Some j) -> (g $ j) = i ->
  exists m w h r, oc_pool (project i c) = mk_pool (S m) w h (Some r) /\ (w $ r) = (v $ j) /\
    forall t, owned_equ (project i (set_pool c (mk_pool (S n) (v @ j := t) g (Some j))))
      (set_pool (project i c) (mk_pool (S m) (w @ r := t) h (Some r))).
Proof.
  intros Hp <-; destruct (pool_local_view n v g j) as (m & w & h & r & Hq & Hw & _ & Hrep & _).
  exists m, w, h, r; split;
    [change (project_pool (g $ j) (oc_pool c) = mk_pool (S m) w h (Some r)); rewrite Hp; exact Hq|].
  split; [exact Hw|intro t].
  apply owned_equ_pool_fields; [exact (Hrep t true)|fields_tac].
Qed.

Lemma owned_stutter_headed c n v g j u :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) -> headed (v $ j) u ->
  owned_stutter c (set_pool c (mk_pool (S n) (v @ j := u) g (Some j))).
Proof.
  intros He Hp [m Hm].
  split; [apply fields_eq_set_pool|split].
  { apply erasable_slots in He as [W Hv]; apply erasable_slots; split; [exact W|].
    rewrite Hp in Hv; cbn in Hv |- *; apply pool_slots_replace; [exact Hv|].
    exact (slot_ok_headed _ _ _ (Hv j) (ex_intro _ m Hm)). }
  split.
  { rewrite <- (set_pool_eta c) at 1; rewrite Hp, (rhs_focus_guards c n v g j m u Hm).
    apply guards_sbisim. }
  intro i; destruct (side_eq_dec (g $ j) i) as [Hj|Hj].
  - destruct (project_focused_view i c n v g j Hp Hj) as (m' & w & h & r & Hq & Hw & E).
    rewrite (owned_interp_equ _ _ (E u)).
    rewrite <- (set_pool_eta (project i c)) at 1; rewrite Hq.
    assert (Hm' : (w $ r) ≅ guards m u) by (rewrite Hw; exact Hm).
    rewrite (rhs_focus_guards (project i c) m' w h r m u Hm').
    apply guards_sbisim.
  - apply owned_interp_equ; symmetry.
    rewrite project_set_pool; apply owned_equ_pool_fields; [|fields_tac].
    cbn [oc_pool set_pool project]; rewrite Hp.
    exact (project_foreign_replace_equ i (S n) v g j u true Hj).
Qed.

Lemma owned_stutter_yield c n v g j k :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inl1 Yield : CEff unit) k) ->
  owned_stutter c (set_pool c (mk_pool (S n) (v @ j := k tt) g None)).
Proof.
  intros He Hp Hh; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_yield c n _ g j k (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite Vector.replace_replace_eq in H; exact (owned_stutter_trans _ _ _ S (proj1 H)).
Qed.

Lemma owned_stutter_fork c n v g j k :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inl1 Fork) : CEff bool) k) ->
  owned_stutter c (set_pool c (mk_pool (S (S n)) (k true :: (v @ j := k false))
    ((g $ j) :: g) (Some (Fin.FS j)))).
Proof.
  intros He Hp Hh; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_fork c n _ g j k (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite Vector.replace_replace_eq in H; exact (owned_stutter_trans _ _ _ S (proj1 H)).
Qed.

Lemma owned_stutter_ret c n v g j :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) -> headed (v $ j) (Ret tt) ->
  owned_stutter c (set_pool c (mk_pool n (v -- j) (g -- j) None)).
Proof.
  intros He Hp Hh; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_ret c n _ g j (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite vector_remove_replace in H; exact (owned_stutter_trans _ _ _ S (proj1 H)).
Qed.

Lemma owned_stutter_prim c n v g j {Y} (e : sE Y) k y c1 :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = Some (None, y, c1) ->
  owned_stutter c (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j))).
Proof.
  intros He Hp Hh Hr; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_prim c n _ g j e k (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite Hr, Vector.replace_replace_eq in H; exact (owned_stutter_trans _ _ _ S (proj1 H)).
Qed.

Lemma owned_move_step c n v g j t :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) -> headed (v $ j) (Step t) ->
  owned_move (g $ j) c None None (set_pool c (mk_pool (S n) (v @ j := t) g (Some j))).
Proof.
  intros He Hp Hh; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_step c n _ g j t (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite Vector.replace_replace_eq in H; exact (owned_move_stutter_l _ _ _ _ _ _ S (proj1 H)).
Qed.

Lemma owned_move_heap c n v g j {Y} (e : sE Y) k y c1 :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = Some (Some (CSLHeap (joined_heap c1)), y, c1) ->
  owned_move (g $ j) c (Some (CSLHeap (joined_heap c1)))
    (Some (CSLHeap (joined_heap (project (g $ j)
      (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j)))))))
    (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j))).
Proof.
  intros He Hp Hh Hr; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_prim c n _ g j e k (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  rewrite Hr, Vector.replace_replace_eq in H; destruct H as (ol & M & _).
  pose proof (owned_move_stutter_l _ _ _ _ _ _ S M) as M'.
  pose proof (proj1 M') as Hef; inversion Hef; subst; exact M'.
Qed.

Lemma owned_move_emit c n v g j x k :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 (inr1 (inr1 (Log x)))) : CEff unit) k) ->
  owned_move (g $ j) c (Some (CSLEmit (stamp x (global_count c))))
    (Some (CSLEmit (stamp x (oc_base c + oc_count c (g $ j)))))
    (set_pool (emit_cfg c (g $ j)) (mk_pool (S n) (v @ j := k tt) g (Some j))).
Proof.
  intros He Hp Hh; pose proof (owned_stutter_headed c n v g j _ He Hp Hh) as S.
  pose proof (head_prim c n _ g j (inr1 (inr1 (Log x))) k (proj1 (proj2 S))
    ltac:(rewrite Vector.nth_replace_eq; reflexivity)) as H.
  cbn [prim_resp emit_resp] in H; rewrite Vector.replace_replace_eq in H.
  destruct H as (ol & M & _).
  pose proof (owned_move_stutter_l _ _ _ _ _ _ S M) as M'.
  pose proof (proj1 M') as Hef; inversion Hef; subst; exact M'.
Qed.

(** ** Exact runner heads *)

Lemma owned_interp_guard c n v g j t :
  oc_pool c = mk_pool (S n) v g (Some j) -> observe (v $ j) = GuardF t ->
  owned_interp c ≅ Guard (owned_interp (set_pool c (mk_pool (S n) (v @ j := t) g (Some j)))).
Proof. intros Hp H; unfold owned_interp at 1; rewrite Hp; exact (rhs_guard n v j t _ H). Qed.

Local Lemma focus_prim_ok c n v g j {Y} (e : sE Y) k :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  owned_wf c /\ component_event_ok Y e /\ prim_addr_ok (oc_anchor c (g $ j)) e.
Proof.
  intros He Hp Hh; apply erasable_slots in He as [W Hv]; rewrite Hp in Hv; cbn in Hv.
  destruct (Hv j) as [Ht Hc]; split; [exact W|split].
  - exact (thread_ok_vis_ok e k (thread_ok_headed _ _ Hh Ht)).
  - exact (confined_prim _ _ e k Hc Hh).
Qed.

Lemma owned_interp_prim c n v g j {Y} (e : sE Y) k o y c1 :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = Some (o, y, c1) ->
  exists m, owned_interp c ≅ guards m (emit_list (step_logs o) (guards 2
    (owned_interp (set_pool c1 (mk_pool (S n) (v @ j := k y) g (Some j)))))).
Proof.
  intros He Hp Hh Hr.
  destruct (focus_prim_ok c n v g j e k He Hp Hh) as (W & Hok & Ha).
  pose proof (prim_reflect_joined (g $ j) c e W Hok Ha) as Hsh; rewrite Hr in Hsh.
  destruct Hh as [m Hm]; exists m.
  rewrite <- (set_pool_eta c) at 1; rewrite Hp, (rhs_focus_guards c n v g j m _ Hm).
  apply guards_equ.
  change (RHS (S n) (v @ j := Vis (inr1 (inr1 e)) k) (Some j) (joined_state c) ≅
    emit_list (step_logs o) (guards 2 (RHS (S n) (v @ j := k y) (Some j) (joined_state c1)))).
  rewrite (rhs_user n (v @ j := Vis (inr1 (inr1 e)) k) j e k (joined_state c))
    by (rewrite Vector.nth_replace_eq; reflexivity).
  rewrite Hsh, emit_list_ret_bind, Vector.replace_replace_eq; reflexivity.
Qed.

Lemma owned_interp_fault c n v g j {Y} (e : sE Y) k :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = None ->
  owned_interp c ~ (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  intros He Hp Hh Hr.
  destruct (focus_prim_ok c n v g j e k He Hp Hh) as (W & Hok & Ha).
  pose proof (prim_reflect_joined (g $ j) c e W Hok Ha) as Hsh; rewrite Hr in Hsh.
  destruct Hh as [m Hm].
  rewrite <- (set_pool_eta c) at 1; rewrite Hp, (rhs_focus_guards c n v g j m _ Hm), guards_sbisim.
  change (RHS (S n) (v @ j := Vis (inr1 (inr1 e)) k) (Some j) (joined_state c) ~
    (Stuck : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).
  rewrite (rhs_user n (v @ j := Vis (inr1 (inr1 e)) k) j e k (joined_state c))
    by (rewrite Vector.nth_replace_eq; reflexivity).
  rewrite Hsh, bind_stuck; reflexivity.
Qed.

(** ** Inverting raw transitions

    Where the runner has only one transition, every move is that transition
    up to a stutter. *)

Lemma owned_stutter_sym c d : erasable c -> owned_stutter c d -> owned_stutter d c.
Proof.
  intros He (F & _ & G & L); split; [exact (fields_eq_sym _ _ F)|split; [exact He|split]].
  - symmetry; exact G.
  - intro i; symmetry; apply L.
Qed.

(** The fields an effect leaves, read off its global observation. *)
Local Lemma owned_effect_spec i c og ol d : owned_effect i c og ol d ->
  match og with
  | None => fields_eq c d
  | Some (CSLHeap _) =>
      fields_eq (set_heap c i (oc_heap d i)) d /\ ol = Some (CSLHeap (oc_heap d i))
  | Some (CSLEmit e) => fields_eq (emit_cfg c i) d
  | Some (CSLCtx _) => False
  end.
Proof.
  intro E; destruct E as [d F|m d F|x d F]; [exact F| |exact F].
  split.
  - replace (oc_heap d i) with m; [exact F|].
    destruct F as (_ & Hh & _); rewrite <- (Hh i); cbn [set_heap oc_heap]; unfold side_upd.
    now rewrite (proj2 (side_eqb_spec i i) eq_refl).
  - exact (f_equal (fun h => Some (CSLHeap h)) (f_equal fst (owned_joined_state_project i d))).
Qed.

Lemma owned_effect_det i c og ol d d' :
  owned_effect i c og ol d -> owned_effect i c og ol d' -> fields_eq d d'.
Proof.
  intros E1 E2; pose proof (owned_effect_spec _ _ _ _ _ E1) as S1.
  pose proof (owned_effect_spec _ _ _ _ _ E2) as S2.
  destruct og as [[h|x|x]|].
  - destruct S1 as [F1 ->], S2 as [F2 E]; injection E as E; rewrite E in F1.
    exact (fields_eq_trans _ _ _ (fields_eq_sym _ _ F1) F2).
  - contradiction.
  - exact (fields_eq_trans _ _ _ (fields_eq_sym _ _ S1) S2).
  - exact (fields_eq_trans _ _ _ (fields_eq_sym _ _ S1) S2).
Qed.

(** Two moves of one lineage from a configuration whose global and local
    runners are deterministic coincide up to a stutter. *)
Lemma owned_move_unique i c og0 ol0 d og ol c' :
  owned_move i c og0 ol0 d -> owned_move i c og ol c' ->
  trans_det (owned_interp c) -> trans_det (owned_interp (project i c)) ->
  og = og0 /\ ol = ol0 /\ owned_stutter d c'.
Proof.
  intros (F0 & _ & _ & (T0 & HT0 & ET0) & (U0 & HU0 & EU0) & O0)
    (F & He & _ & (T & HT & ET) & (U & HU & EU) & O) DG DL.
  destruct (DG _ _ _ _ HT HT0) as [Hg ET']; apply step_label_inj in Hg; subst og.
  destruct (DL _ _ _ _ HU HU0) as [Hl EU']; apply step_label_inj in Hl; subst ol.
  split; [reflexivity|split; [reflexivity|]].
  split; [exact (owned_effect_det _ _ _ _ _ _ F0 F)|split; [exact He|split]].
  - rewrite <- ET0, <- ET'; exact ET.
  - intro k; destruct (side_eq_dec k i) as [->|Hk].
    + rewrite <- EU0, <- EU'; exact EU.
    + replace k with (other i) by (destruct k, i; cbn; congruence).
      rewrite O0; symmetry; exact O.
Qed.

(** An unfocused runner only selects or returns. *)
Lemma owned_unfocused_trans c l T :
  erasable c -> tp_focus (oc_pool c) = None -> trans l (owned_interp c) T ->
  l = τ \/ exists x : SSig * unit, l = val x.
Proof.
  intros He Hf HT; destruct (Nat.eq_dec (tp_size (oc_pool c)) 0) as [Hz|Hz].
  - right; destruct (sbisim_trans_l _ _ _ _ (owned_interp_terminal c He Hz) HT) as (u & Hu & _).
    apply trans_ret_inv in Hu as [_ ->]; eauto.
  - left; exact (owned_unfocused_tau c l T Hf ltac:(lia) HT).
Qed.

(** An empty pool has no moves. *)
Lemma owned_move_terminal c i og ol c' :
  erasable c -> tp_size (oc_pool c) = 0 -> ~ owned_move i c og ol c'.
Proof.
  intros He Hz (_ & _ & _ & (T & HT & _) & _).
  destruct (sbisim_trans_l _ _ _ _ (owned_interp_terminal c He Hz) HT) as (u & Hu & _).
  apply trans_ret_inv in Hu as [_ Hu]; destruct og; discriminate.
Qed.

(** An observable move belongs to the focused lineage. *)
Lemma owned_move_focused_owner c n v g j i og ol c' :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) -> og <> None ->
  owned_move i c og ol c' -> i = (g $ j).
Proof.
  intros He Hp Hog (Hef & _ & _ & _ & (U & HU & _) & _).
  destruct (side_eq_dec i (g $ j)) as [|Hne]; [assumption|exfalso].
  assert (Hol : ol <> None) by (inversion Hef; subst; congruence).
  assert (Hf : tp_focus (oc_pool (project i c)) = None).
  { change (tp_focus (project_pool i (oc_pool c)) = None); rewrite Hp.
    exact (project_focus_foreign i (mk_pool (S n) v g (Some j)) j eq_refl (not_eq_sym Hne)). }
  destruct (owned_unfocused_trans _ _ _ (erasable_project i c He) Hf HU) as [Hl|(x & Hl)];
    destruct ol as [o|]; try congruence; discriminate.
Qed.

(** An observable focused primitive is the runner's only transition. *)
Lemma owned_prim_det c n v g j {Y} (e : sE Y) k o y c1 :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 e) : CEff Y) k) ->
  prim_resp (g $ j) c e = Some (Some o, y, c1) ->
  trans_det (owned_interp c).
Proof.
  intros He Hp Hh Hr; destruct (owned_interp_prim c n v g j e k _ y c1 He Hp Hh Hr) as [m Hm].
  eapply trans_det_sbisim; [rewrite Hm; reflexivity|exact (trans_det_guards_log m o _)].
Qed.

(** Every move from a focused emission is that emission. *)
Theorem owned_move_emit_inv c n v g j x k i og ol c' :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  headed (v $ j) (Vis (inr1 (inr1 (inr1 (inr1 (Log x)))) : CEff unit) k) ->
  owned_move i c og ol c' ->
  i = (g $ j) /\ og = Some (CSLEmit (stamp x (global_count c))) /\
  ol = Some (CSLEmit (stamp x (oc_base c + oc_count c (g $ j)))) /\
  owned_stutter (set_pool (emit_cfg c (g $ j)) (mk_pool (S n) (v @ j := k tt) g (Some j))) c'.
Proof.
  intros He Hp Hh M.
  pose proof (owned_move_emit c n v g j x k He Hp Hh) as M0.
  assert (DG : trans_det (owned_interp c))
    by exact (owned_prim_det c n v g j (inr1 (inr1 (Log x))) k _ tt _ He Hp Hh eq_refl).
  assert (Hi : i = (g $ j)).
  { apply (owned_move_focused_owner c n v g j i og ol c' He Hp); [|exact M].
    destruct M as (_ & _ & _ & (T & HT & _) & _), M0 as (_ & _ & _ & (T0 & HT0 & _) & _).
    destruct (DG _ _ _ _ HT HT0) as [El _]; apply step_label_inj in El; congruence. }
  subst i.
  destruct (project_focused_view (g $ j) c n v g j Hp eq_refl) as (m & w & h & r & Hq & Hw & _).
  assert (DL : trans_det (owned_interp (project (g $ j) c))).
  { refine (owned_prim_det _ m w h r (inr1 (inr1 (Log x))) k _ tt _
      (erasable_project _ _ He) Hq _ eq_refl).
    rewrite Hw; exact Hh. }
  destruct (owned_move_unique _ _ _ _ _ _ _ _ M0 M DG DL) as (-> & -> & S).
  auto.
Qed.

(** Selecting the only slot is the runner's only transition. *)
Local Lemma owned_select_single_det c v g :
  trans_det (owned_interp (set_pool c (mk_pool 1 v g None))).
Proof.
  eapply trans_det_sbisim; [symmetry; apply (owned_interp_select c 0 v g)|].
  intros l l' u u' H H'.
  apply trans_brS_inv in H as (x & Hu & ->), H' as (x' & Hu' & ->).
  dependent destruction x; [|inversion x]; dependent destruction x'; [|inversion x'].
  split; [reflexivity|rewrite Hu, Hu'; reflexivity].
Qed.

(** Every move from an unfocused single slot selects it. *)
Theorem owned_move_select_single_inv c v g i og ol c' :
  erasable c -> oc_pool c = mk_pool 1 v g None -> owned_move i c og ol c' ->
  i = (g $ Fin.F1) /\ og = None /\ ol = None /\
  owned_stutter (set_pool c (mk_pool 1 v g (Some Fin.F1))) c'.
Proof.
  intros He Hp M.
  pose proof (owned_move_select c 0 v g Fin.F1 He Hp) as M0.
  assert (DG : trans_det (owned_interp c)).
  { rewrite <- (set_pool_eta c), Hp; apply owned_select_single_det. }
  assert (Hog : og = None).
  { destruct M as (_ & _ & _ & (T & HT & _) & _), M0 as (_ & _ & _ & (T0 & HT0 & _) & _).
    destruct (DG _ _ _ _ HT HT0) as [Hl _]; exact (step_label_inj _ _ Hl). }
  subst og.
  assert (Hol : ol = None) by (destruct M as (Hef & _); inversion Hef; reflexivity).
  subst ol.
  pose proof (project_size_partition c) as Hpart; rewrite Hp in Hpart.
  change (tp_size (mk_pool 1 v g None)) with 1 in Hpart.
  assert (Hle : (forall s, tp_size (oc_pool (project s c)) <= 1)%nat).
  { intros []; [exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Nat.eq_le_incl _ _ Hpart))
    |exact (Nat.le_trans _ _ _ (Nat.le_add_l _ _) (Nat.eq_le_incl _ _ Hpart))]. }
  assert (Hown : 0 < tp_size (oc_pool (project (g $ Fin.F1) c))).
  { change (0 < tp_size (project_pool (g $ Fin.F1) (oc_pool c))); rewrite Hp.
    destruct (project_index (g $ Fin.F1) (mk_pool 1 v g None) Fin.F1 eq_refl) as (r & _).
    destruct (Fin.to_nat r) as [x Hx]; exact (Nat.le_lt_trans _ _ _ (Nat.le_0_l x) Hx). }
  assert (Hi : i = (g $ Fin.F1)).
  { destruct (side_eq_dec i (g $ Fin.F1)) as [|Hne]; [assumption|exfalso].
    assert (Hsum : forall a b, a + b = 1 -> 0 < a -> b = 0) by lia.
    assert (Hz : tp_size (oc_pool (project i c)) = 0).
    { revert Hown Hne; generalize (g $ Fin.F1); intros s Hown Hne.
      destruct i, s; try congruence.
      - rewrite Nat.add_comm in Hpart; exact (Hsum _ _ Hpart Hown).
      - exact (Hsum _ _ Hpart Hown). }
    destruct M as (_ & _ & _ & _ & (U & HU & _) & _).
    destruct (sbisim_trans_l _ _ _ _
      (owned_interp_terminal _ (erasable_project i c He) Hz) HU) as (u & Hu & _).
    apply trans_ret_inv in Hu as [_ Hu]; discriminate. }
  subst i.
  assert (DL : trans_det (owned_interp (project (g $ Fin.F1) c))).
  { assert (Hf : tp_focus (oc_pool (project (g $ Fin.F1) c)) = None).
    { change (tp_focus (project_pool (g $ Fin.F1) (oc_pool c)) = None).
      apply project_focus_none; rewrite Hp; reflexivity. }
    assert (H1 : tp_size (oc_pool (project (g $ Fin.F1) c)) = 1)
      by exact (Nat.le_antisymm _ _ (Hle _) Hown).
    rewrite <- (set_pool_eta (project (g $ Fin.F1) c)).
    destruct (oc_pool (project (g $ Fin.F1) c)) as [n w h f]; cbn in Hf, H1; subst n f.
    apply owned_select_single_det. }
  destruct (owned_move_unique _ _ _ _ _ _ _ _ M0 M DG DL) as (_ & _ & S).
  auto.
Qed.
