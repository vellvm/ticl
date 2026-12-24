From Stdlib Require Import Fin Vector.
From TICL Require Import
  CTree.Core
  CTree.Events.Writer
  CTree.Events.State
  CTree.Events.Yield
  CTree.Interp.State.Mod
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.Pool
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.EG
  CTree.Logic.Bind
  CTree.Logic.State
  Logic.Core
  Utils.Vectors.

Generalizable All Variables.

Import CTreeNotations TiclNotations VectorNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.

(** * A choice among [S m] alternatives, each taking one silent step *)
Section Alts.
  Context {E B : Type -> Type} {HB : Bn -< B} {X : Type}.

  Lemma an_alts {b} m (k : Fin.t (S m) -> ctree E B X) w
      (φ : ticll E) (ψ : ticl E (opt X b)) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (forall a, <( {k a}, w |= ψ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |= φ AN ψ )>.
  Proof.
    intros Hφ Hk; pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply an_step; split; auto.
    - apply an_br; auto.
      + exists Fin.F1; now apply can_step_step.
      + intros y t' w' TR; apply ktrans_step in TR as (-> & <- & _); apply Hk.
  Qed.

  Lemma en_alts {b} m (k : Fin.t (S m) -> ctree E B X) w
      (φ : ticll E) (ψ : ticl E (opt X b)) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (exists a, <( {k a}, w |= ψ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |= φ EN ψ )>.
  Proof.
    intros Hφ (a & Hk); pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply en_step; split; auto; now rewrite (fin1_eq a) in Hk.
    - apply en_br; split; auto.
      exists a, (k a), w; split; auto.
      apply ktrans_step; split3; auto; reflexivity.
  Qed.

  Lemma au_alts {b} m (k : Fin.t (S m) -> ctree E B X) w
      (φ : ticll E) (ψ : ticl E (opt X b)) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (forall a, <( {k a}, w |= φ AU ψ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |= φ AU ψ )>.
  Proof.
    intros Hφ Hk; pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply au_step; right; split; auto.
    - apply au_br; auto.
      + exists Fin.F1; now apply can_step_step.
      + intros y t' w' TR; apply ktrans_step in TR as (-> & <- & _); apply Hk.
  Qed.

  Lemma eu_alts {b} m (k : Fin.t (S m) -> ctree E B X) w
      (φ : ticll E) (ψ : ticl E (opt X b)) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (exists a, <( {k a}, w |= φ EU ψ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |= φ EU ψ )>.
  Proof.
    intros Hφ (a & Hk); pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply eu_step; right; split; auto; now rewrite (fin1_eq a) in Hk.
    - apply eu_br; auto.
      exists a, (k a), w; split; auto.
      apply ktrans_step; split3; auto; reflexivity.
  Qed.

  Lemma ag_alts m (k : Fin.t (S m) -> ctree E B X) w (φ : ticll E) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (forall a, <( {k a}, w |=L AG φ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |=L AG φ )>.
  Proof.
    intros Hφ Hk; pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply (proj1 (ag_step _ _ _)); split; auto.
    - apply ag_br; auto.
      + exists Fin.F1; now apply can_step_step.
      + intros y t' w' TR; apply ktrans_step in TR as (-> & <- & _); apply Hk.
  Qed.

  Lemma eg_alts m (k : Fin.t (S m) -> ctree E B X) w (φ : ticll E) :
    <( {br_alts m (fun a => Step (k a))}, w |=L φ )> ->
    (exists a, <( {k a}, w |=L EG φ )>) ->
    <( {br_alts m (fun a => Step (k a))}, w |=L EG φ )>.
  Proof.
    intros Hφ (a & Hk); pose proof (ticl_is_live _ _ _ _ _ Hφ) as Hl.
    destruct m as [|m]; cbn [br_alts] in *.
    - apply (proj1 (eg_step _ _ _)); split; auto; now rewrite (fin1_eq a) in Hk.
    - apply eg_br; auto.
      exists a, (k a), w; split; auto.
      apply ktrans_step; split3; auto; reflexivity.
  Qed.
End Alts.

(** * Scheduling points of an instrumented pool *)
Section PoolSelect.
  Context {Σ : Type} {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation P := (pool (stateE Σ) B).
  (** The pool after the policy takes alternative [a]. *)
  Local Abbreviation picked n v st σ a :=
    (instr_pool sch (S n) v (Some (fst (sched_pick sch n st a)))
       (snd (sched_pick sch n st a)) σ).

  Lemma an_pool_select {b} n (v : P (S n)) st σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (forall a, <( {picked n v st σ a}, w |= ψ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |= φ AN ψ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply an_alts. Qed.

  Lemma en_pool_select {b} n (v : P (S n)) st σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (exists a, <( {picked n v st σ a}, w |= ψ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |= φ EN ψ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply en_alts. Qed.

  Lemma au_pool_select {b} n (v : P (S n)) st σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (forall a, <( {picked n v st σ a}, w |= φ AU ψ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |= φ AU ψ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply au_alts. Qed.

  Lemma eu_pool_select {b} n (v : P (S n)) st σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (exists a, <( {picked n v st σ a}, w |= φ EU ψ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |= φ EU ψ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply eu_alts. Qed.

  Lemma ag_pool_select n (v : P (S n)) st σ w (φ : ticllW Σ) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (forall a, <( {picked n v st σ a}, w |=L AG φ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |=L AG φ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply ag_alts. Qed.

  Lemma eg_pool_select n (v : P (S n)) st σ w (φ : ticllW Σ) :
    <( {instr_pool sch (S n) v None st σ}, w |=L φ )> ->
    (exists a, <( {picked n v st σ a}, w |=L EG φ )>) ->
    <( {instr_pool sch (S n) v None st σ}, w |=L EG φ )>.
  Proof. intros Hφ Hk; rewrite instr_pool_select in Hφ |- *; now apply eg_alts. Qed.
End PoolSelect.

(** * The two policies *)
(** Nondeterministic selection: every slot is an alternative. *)
Section PoolSelectND.
  Context {Σ : Type} {B : Type -> Type} {HB : Bn -< B}.
  Local Abbreviation P := (pool (stateE Σ) B).

  Lemma an_pool_select_nd {b} n (v : P (S n)) σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (forall i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |= ψ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |= φ AN ψ )>.
  Proof. intros Hφ Hk; apply an_pool_select; auto. Qed.

  Lemma en_pool_select_nd {b} n (v : P (S n)) σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (exists i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |= ψ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |= φ EN ψ )>.
  Proof. intros Hφ Hk; apply en_pool_select; auto. Qed.

  Lemma au_pool_select_nd {b} n (v : P (S n)) σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (forall i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |= φ AU ψ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |= φ AU ψ )>.
  Proof. intros Hφ Hk; apply au_pool_select; auto. Qed.

  Lemma eu_pool_select_nd {b} n (v : P (S n)) σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (exists i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |= φ EU ψ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |= φ EU ψ )>.
  Proof. intros Hφ Hk; apply eu_pool_select; auto. Qed.

  Lemma ag_pool_select_nd n (v : P (S n)) σ w
      (φ : ticllW Σ) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (forall i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |=L AG φ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L AG φ )>.
  Proof. intros Hφ Hk; apply ag_pool_select; auto. Qed.

  Lemma eg_pool_select_nd n (v : P (S n)) σ w
      (φ : ticllW Σ) :
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L φ )> ->
    (exists i, <( {instr_pool nd_scheduler (S n) v (Some i) tt σ}, w |=L EG φ )>) ->
    <( {instr_pool nd_scheduler (S n) v None tt σ}, w |=L EG φ )>.
  Proof. intros Hφ Hk; apply eg_pool_select; auto. Qed.

End PoolSelectND.

(** Round robin: the cursor picks the slot, then advances. *)
Section PoolSelectRR.
  Context {Σ : Type} {B : Type -> Type} {HB : Bn -< B}.
  Local Abbreviation P := (pool (stateE Σ) B).

  Lemma an_pool_select_rr {b} n (v : P (S n)) m σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |= ψ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |= φ AN ψ )>.
  Proof. intros Hφ Hk; apply an_pool_select; auto. Qed.

  Lemma en_pool_select_rr {b} n (v : P (S n)) m σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |= ψ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |= φ EN ψ )>.
  Proof. intros Hφ Hk; apply en_pool_select; auto; now exists Fin.F1. Qed.

  Lemma au_pool_select_rr {b} n (v : P (S n)) m σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |= φ AU ψ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |= φ AU ψ )>.
  Proof. intros Hφ Hk; apply au_pool_select; auto. Qed.

  Lemma eu_pool_select_rr {b} n (v : P (S n)) m σ w
      (φ : ticllW Σ) (ψ : ticl (writerE Σ) (opt (Σ * unit) b)) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |= φ EU ψ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |= φ EU ψ )>.
  Proof. intros Hφ Hk; apply eu_pool_select; auto; now exists Fin.F1. Qed.

  Lemma ag_pool_select_rr n (v : P (S n)) m σ w
      (φ : ticllW Σ) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |=L AG φ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L AG φ )>.
  Proof. intros Hφ Hk; apply ag_pool_select; auto. Qed.

  Lemma eg_pool_select_rr n (v : P (S n)) m σ w
      (φ : ticllW Σ) :
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L φ )> ->
    <( {instr_pool rr_scheduler (S n) v (Some (rr_pick n m)) (S m) σ}, w |=L EG φ )> ->
    <( {instr_pool rr_scheduler (S n) v None m σ}, w |=L EG φ )>.
  Proof. intros Hφ Hk; apply eg_pool_select; auto; now exists Fin.F1. Qed.

End PoolSelectRR.
