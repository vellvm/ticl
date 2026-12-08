From Stdlib Require Import List Relations Arith.PeanoNat Lia Classes.Morphisms
  Program.Equality.
From Coinduction Require Import all.
From TICL Require Import CTree.Interp.CSL.Owned
  CTree.Interp.Yield.SBisim CTree.Interp.Yield.Nondeterministic
  CTree.Interp.State.Mod CTree.Interp.Yield.Mod CTree.Logic.Trans CTree.Trace CTree.Logic.Trace
  CTree.Logic.CanStep CTree.Logic.EG
  Logic.World Logic.Setoid Logic.Semantics Utils.Pcm Utils.Execution Utils.Relations.

Import CTreeNotations ListNotations Kripke.
Local Open Scope ctree_scope.
Local Open Scope pcm_scope.
Local Open Scope nat_scope.

Definition AsepWorld := World (writerE (CSLObs (nat * nat))).
Definition AsepTree := ctreeW (CSLObs (nat * nat)) Bn (SSig * unit).
Definition AsepPred := AsepTree -> AsepWorld -> Prop.
Definition AsepRet := SSig * unit -> AsepWorld -> Prop.

Definition state_sat (I : OwnedCfg -> assn ManagedHeap) : OwnedCfg -> Prop :=
  fun c => owned_wf c /\ I c (joined_heap c).

Definition state_obligation (i : side) (P : OwnedCfg -> Prop) (c : OwnedCfg)
  : assn ManagedHeap := fun h => h ≈ oc_heap c i /\ P (project i c).

Lemma state_split_iff (P Q : OwnedCfg -> Prop) c :
  state_sat (fun d => asep (state_obligation Child P d)
                          (state_obligation Parent Q d)) c <->
  owned_wf c /\ P (project Child c) /\ Q (project Parent c).
Proof.
  split; intros (Hwf & Hsplit); split; [exact Hwf| |exact Hwf|].
  - pose proof Hwf as (_ & _ & _ & _ & _ & _ & _ & Hd).
    unfold state_obligation, joined_heap in Hsplit.
    exact (proj1 (asep_pinned _ _ _ _ Hd) Hsplit).
  - pose proof Hwf as (_ & _ & _ & _ & _ & _ & _ & Hd).
    unfold state_obligation, joined_heap.
    exact (proj2 (asep_pinned _ _ _ _ Hd) Hsplit).
Qed.

Lemma state_split_proper (P Q : OwnedCfg -> Prop) :
  Proper (owned_equ ==> iff) P -> Proper (owned_equ ==> iff) Q ->
  Proper (owned_equ ==> iff)
    (state_sat (fun c => asep (state_obligation Child P c) (state_obligation Parent Q c))).
Proof.
  intros HP HQ c d E.
  assert (Hwf : owned_wf c <-> owned_wf d).
  { split; [exact (owned_wf_equ c d E)|exact (owned_wf_equ d c (symmetry E))]. }
  rewrite (state_split_iff P Q c), (state_split_iff P Q d), Hwf,
    (HP _ _ (project_equ Child c d E)),
    (HQ _ _ (project_equ Parent c d E)).
  reflexivity.
Qed.

Lemma state_split_forget (A B : assn ManagedHeap) c :
  AProper A -> AProper B ->
  state_sat (fun d => asep
    (state_obligation Child (fun e => A (csl_memory (joined_state e))) d)
    (state_obligation Parent (fun e => B (csl_memory (joined_state e))) d)) c ->
  asep A B (csl_memory (joined_state c)).
Proof.
  intros HA HB HI.
  destruct (proj1 (state_split_iff _ _ c) HI) as (Hwf & HC & HP).
  rewrite !owned_joined_state_project in HC, HP.
  change (A (oc_heap c Child)) in HC; change (B (oc_heap c Parent)) in HP.
  exists (oc_heap c Child), (oc_heap c Parent).
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & Hd).
  split; [exact Hd|]; split; [apply peq_refl|]; split; assumption.
Qed.

Record AsepState := {
  as_cfg : OwnedCfg;
  as_global : AsepWorld;
  as_local : side -> AsepWorld
}.

Definition asep_state_ok (s : AsepState) : Prop :=
  erasable (as_cfg s) /\ not_done (as_global s) /\
  forall i, not_done (as_local s i).

(** Same configuration up to a stutter, same worlds. *)
Definition asep_stutter (s s' : AsepState) : Prop :=
  owned_stutter (as_cfg s) (as_cfg s') /\
  as_global s' = as_global s /\ forall i, as_local s' i = as_local s i.

(** One retained raw transition of lineage [i], with the worlds it observes. *)
Definition asep_move (i : side) (s s' : AsepState) : Prop :=
  exists og ol, owned_move i (as_cfg s) og ol (as_cfg s') /\
    as_global s' = after_logs (step_logs og) (as_global s) /\
    as_local s' i = after_logs (step_logs ol) (as_local s i) /\
    as_local s' (other i) = as_local s (other i).

Definition asep_frontier (s s' : AsepState) : Prop := exists i, asep_move i s s'.

Definition asep_closed (I : AsepState -> Prop) : Prop :=
  forall s s', asep_state_ok s -> I s -> asep_stutter s s' \/ asep_frontier s s' -> I s'.

Definition asep_advance (s : AsepState) (i : side)
    (og ol : option (CSLObs (nat * nat))) (d : OwnedCfg) : AsepState :=
  {| as_cfg := d; as_global := after_logs (step_logs og) (as_global s);
     as_local := fun j => if side_eqb i j
       then after_logs (step_logs ol) (as_local s j) else as_local s j |}.

Definition asep_restate (s : AsepState) (d : OwnedCfg) : AsepState :=
  {| as_cfg := d; as_global := as_global s; as_local := as_local s |}.

(** Scheduler-free run steps: [None] stutters, [Some i] moves lineage [i]. *)
Definition asep_run_step (a : option side) (s : AsepState) (_ : unit) (s' : AsepState) : Prop :=
  match a with Some i => asep_move i s s' | None => asep_stutter s s' end.

Definition local_obligation (i : side) (P : AsepPred)
    (s : AsepState) : assn ManagedHeap :=
  state_obligation i
    (fun c => P (owned_interp c) (as_local s i)) (as_cfg s).

Definition asep_at (I : AsepState -> Prop) (P Q : AsepPred)
    (s : AsepState) : Prop :=
  asep_state_ok s /\ I s /\
  asep (local_obligation Child P s) (local_obligation Parent Q s)
    (joined_heap (as_cfg s)).

Definition asep_sat (I : AsepState -> Prop) (P Q : AsepPred) : AsepPred :=
  fun t w => exists s,
    t ~ owned_interp (as_cfg s) /\ w = as_global s /\ asep_at I P Q s.

Definition asep_pred_ok (P : AsepPred) : Prop :=
  (forall t w, P t w -> not_done w) /\
  Proper (sbisim eq ==> eq ==> iff) P.

Lemma asep_advance_self s i og ol d :
  as_local (asep_advance s i og ol d) i = after_logs (step_logs ol) (as_local s i).
Proof. cbn; rewrite (proj2 (side_eqb_spec i i) eq_refl); reflexivity. Qed.

Lemma asep_advance_other s i og ol d :
  as_local (asep_advance s i og ol d) (other i) = as_local s (other i).
Proof. destruct i; reflexivity. Qed.

Lemma asep_move_advance i s og ol d :
  owned_move i (as_cfg s) og ol d -> asep_move i s (asep_advance s i og ol d).
Proof.
  intro H; exists og, ol; split; [exact H|split; [reflexivity|]].
  split; [apply asep_advance_self|apply asep_advance_other].
Qed.

Lemma asep_stutter_restate s d :
  owned_stutter (as_cfg s) d -> asep_stutter s (asep_restate s d).
Proof. intro H; split; [exact H|split; [reflexivity|intro; reflexivity]]. Qed.

Lemma asep_stutter_refl s : erasable (as_cfg s) -> asep_stutter s s.
Proof.
  intro He; split; [apply owned_stutter_refl, He|split; [reflexivity|intro; reflexivity]].
Qed.

Lemma asep_stutter_trans s s' s'' :
  asep_stutter s s' -> asep_stutter s' s'' -> asep_stutter s s''.
Proof.
  intros (H1 & G1 & L1) (H2 & G2 & L2).
  split; [exact (owned_stutter_trans _ _ _ H1 H2)|].
  split; [congruence|intro i; rewrite L2; apply L1].
Qed.

Lemma asep_stutter_global s s' :
  asep_stutter s s' -> owned_interp (as_cfg s) ~ owned_interp (as_cfg s').
Proof. intros ((_ & _ & G & _) & _); exact G. Qed.

Lemma asep_stutter_local s s' i :
  asep_stutter s s' ->
  owned_interp (project i (as_cfg s)) ~ owned_interp (project i (as_cfg s')).
Proof. intros ((_ & _ & _ & L) & _); apply L. Qed.

Lemma asep_state_ok_stutter s s' : asep_state_ok s -> asep_stutter s s' -> asep_state_ok s'.
Proof.
  intros (_ & Hw & Hl) ((_ & He & _) & Eg & El); split; [exact He|].
  rewrite Eg; split; [exact Hw|intro i; rewrite El; apply Hl].
Qed.

Lemma asep_state_ok_frontier s s' : asep_state_ok s -> asep_frontier s s' -> asep_state_ok s'.
Proof.
  intros (_ & Hw & Hl) (i & og & ol & (_ & He & _) & Eg & Ei & Eo); split; [exact He|].
  rewrite Eg; split; [apply after_logs_not_done, Hw|].
  intro j; destruct (side_eq_dec j i) as [->|Hj].
  - rewrite Ei; apply after_logs_not_done, Hl.
  - replace j with (other i) by (destruct i, j; cbn; congruence); rewrite Eo; apply Hl.
Qed.

Lemma asep_closed_true : asep_closed (fun _ => True).
Proof. intros s s' _ _ _; constructor. Qed.

Lemma local_obligation_proper (i : side) (P : AsepPred) (s : AsepState) :
  AProper (local_obligation i P s).
Proof.
  intros h h' E (Hpin & HP); split;
    [eapply peq_trans; [apply peq_sym; exact E|exact Hpin]|exact HP].
Qed.

Lemma asep_local_pinned (s : AsepState) (P Q : AsepPred) :
  owned_wf (as_cfg s) ->
  (asep (local_obligation Child P s) (local_obligation Parent Q s)
     (joined_heap (as_cfg s)) <->
   P (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
   Q (owned_interp (project Parent (as_cfg s))) (as_local s Parent)).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Hd).
  unfold local_obligation, state_obligation, joined_heap; apply asep_pinned, Hd.
Qed.

Lemma asep_at_intro (I : AsepState -> Prop) (P Q : AsepPred) (s : AsepState) :
  asep_state_ok s -> I s ->
  P (owned_interp (project Child (as_cfg s))) (as_local s Child) ->
  Q (owned_interp (project Parent (as_cfg s))) (as_local s Parent) ->
  asep_at I P Q s.
Proof.
  intros Hok HI HC HP; split; [exact Hok|]; split; [exact HI|].
  apply (proj2 (asep_local_pinned s P Q (proj1 (proj1 Hok)))); auto.
Qed.

Lemma asep_at_inv (I : AsepState -> Prop) (P Q : AsepPred) (s : AsepState) :
  asep_at I P Q s ->
  asep_state_ok s /\ owned_wf (as_cfg s) /\ I s /\
  P (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  Q (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros (Hok & HI & Hsep).
  pose proof (proj1 (proj1 Hok)) as Hwf.
  apply (proj1 (asep_local_pinned s P Q Hwf)) in Hsep.
  exact (conj Hok (conj Hwf (conj HI Hsep))).
Qed.

Lemma asep_sat_intro (I : AsepState -> Prop) (P Q : AsepPred) (s : AsepState) :
  asep_at I P Q s ->
  asep_sat I P Q (owned_interp (as_cfg s)) (as_global s).
Proof. intro H; exists s; split; [reflexivity|auto]. Qed.

Lemma asep_sat_inv (I : AsepState -> Prop) (P Q : AsepPred) t w :
  asep_sat I P Q t w -> exists s,
  t ~ owned_interp (as_cfg s) /\ w = as_global s /\
  asep_state_ok s /\ owned_wf (as_cfg s) /\ I s /\
  P (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  Q (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros (s & Et & Ew & H); exists s; split; [exact Et|].
  split; [exact Ew|apply asep_at_inv, H].
Qed.

Lemma asep_sat_pred_ok (I : AsepState -> Prop) (P Q : AsepPred) :
  asep_pred_ok (asep_sat I P Q).
Proof.
  split.
  - intros t w (s & Et & -> & Hok & HI & Hsep); exact (proj1 (proj2 Hok)).
  - intros t u E w v <-; split; intros (s & Et & Ew & H); exists s;
      split; [etransitivity; [symmetry; exact E|exact Et]|auto|
              etransitivity; [exact E|exact Et]|auto].
Qed.

Lemma asep_sat_mono (I J : AsepState -> Prop) (P P' Q Q' : AsepPred) :
  (forall s, I s -> J s) ->
  (forall t w, P t w -> P' t w) ->
  (forall t w, Q t w -> Q' t w) ->
  forall t w, asep_sat I P Q t w -> asep_sat J P' Q' t w.
Proof.
  intros HI HP HQ t w H.
  apply asep_sat_inv in H as (s & Et & Ew & Hok & Hwf & Hinv & HC & HPar).
  exists s; split; [exact Et|]; split; [exact Ew|].
  apply asep_at_intro; auto.
Qed.

Lemma asep_pred_ok_entails {b : bool}
  (p : ticl_at (writerE (CSLObs (nat * nat))) (SSig * unit) b) :
  asep_pred_ok (entails (SSig * unit) b p).
Proof.
  split.
  - intros t w H; eapply ticl_not_done; exact H.
  - intros t u E w v Ew.
    exact (@proper_entails_meq ctree (writerE (CSLObs (nat * nat))) Bn _ (SSig * unit)
      (sbisim eq) _ _ b p t u E w v Ew).
Qed.

Lemma asep_pred_transport P : asep_pred_ok P -> forall t u w,
  t ~ u -> P t w -> P u w.
Proof. intros [_ HP] t u w E H; exact (proj1 (HP t u E w w eq_refl) H). Qed.

Lemma asep_pred_ok_anc P Q :
  asep_pred_ok P -> asep_pred_ok Q -> asep_pred_ok (anc P Q).
Proof.
  intros [HP EP] [HQ EQ]; split.
  - intros t w [H _]; eauto.
  - intros t u E w v <-; exact (proper_ax_equ (meq := sbisim eq)
      (HP := EP) (HQ := EQ) t u E w w eq_refl).
Qed.

Lemma asep_pred_ok_enc P Q :
  asep_pred_ok P -> asep_pred_ok Q -> asep_pred_ok (enc P Q).
Proof.
  intros [HP EP] [HQ EQ]; split.
  - intros t w [H _]; eauto.
  - intros t u E w v <-; exact (proper_ex_equ (meq := sbisim eq)
      (HP := EP) (HQ := EQ) t u E w w eq_refl).
Qed.

Lemma asep_pred_ok_agc P : asep_pred_ok P -> asep_pred_ok (agc P).
Proof.
  intros [HP EP]; split.
  - intros t w H; step in H; exact (HP t w (proj1 H)).
  - intros t u E w v <-; exact (proper_ag_equ (meq := sbisim eq)
      (HP := EP) t u E w w eq_refl).
Qed.

Lemma asep_closed_silent (I : AsepState -> Prop) (s s' : AsepState) :
  asep_closed I -> asep_state_ok s -> I s ->
  asep_stutter s s' -> asep_state_ok s' /\ I s'.
Proof.
  intros Hclosed Hok HI H; split; [exact (asep_state_ok_stutter _ _ Hok H)|].
  exact (Hclosed s s' Hok HI (or_introl H)).
Qed.

Lemma asep_closed_frontier (I : AsepState -> Prop) (s s' : AsepState) :
  asep_closed I -> asep_state_ok s -> I s ->
  asep_frontier s s' -> asep_state_ok s' /\ I s'.
Proof.
  intros Hclosed Hok HI H; split; [exact (asep_state_ok_frontier _ _ Hok H)|].
  exact (Hclosed s s' Hok HI (or_intror H)).
Qed.

Lemma asep_move_local (s s' : AsepState) i :
  asep_state_ok s -> asep_move i s s' ->
  exists u, ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u (as_local s' i) /\
    u ~ owned_interp (project i (as_cfg s')).
Proof.
  intros (_ & _ & Hl) (og & ol & (_ & _ & _ & _ & (U & HU & EU) & _) & _ & Ei & _).
  exists U; split; [rewrite Ei; exact (step_label_ktrans _ _ _ _ HU (Hl i))|exact EU].
Qed.

Lemma asep_move_global (s s' : AsepState) i :
  asep_state_ok s -> asep_move i s s' ->
  exists u, ktrans (owned_interp (as_cfg s)) (as_global s) u (as_global s') /\
    u ~ owned_interp (as_cfg s').
Proof.
  intros (_ & Hw & _) (og & ol & (_ & _ & _ & (T & HT & ET) & _) & Eg & _).
  exists T; split; [rewrite Eg; exact (step_label_ktrans _ _ _ _ HT Hw)|exact ET].
Qed.

Lemma asep_move_foreign (s s' : AsepState) i :
  asep_move i s s' ->
  owned_interp (project (other i) (as_cfg s)) ~ owned_interp (project (other i) (as_cfg s')) /\
  as_local s' (other i) = as_local s (other i).
Proof.
  intros (og & ol & (_ & _ & _ & _ & _ & Ho) & _ & _ & Eo); split; [symmetry; exact Ho|exact Eo].
Qed.

Lemma asep_local_step_inv (s s' : AsepState) (i : side) :
  asep_state_ok s -> asep_stutter s s' \/ asep_frontier s s' ->
  (owned_interp (project i (as_cfg s)) ~ owned_interp (project i (as_cfg s')) /\
   as_local s' i = as_local s i) \/
  exists u,
    ktrans (owned_interp (project i (as_cfg s))) (as_local s i)
      u (as_local s' i) /\
    u ~ owned_interp (project i (as_cfg s')).
Proof.
  intros Hok [Hs|(j & Hm)].
  - left; split; [exact (asep_stutter_local _ _ i Hs)|apply (proj2 (proj2 Hs))].
  - destruct (side_eq_dec j i) as [<-|Hj]; [right; exact (asep_move_local _ _ j Hok Hm)|left].
    replace i with (other j) by (destruct i, j; cbn; congruence).
    exact (asep_move_foreign _ _ j Hm).
Qed.

(** A live shared transition is a stutter followed by one move of a ready lineage. *)
Lemma asep_visible_forward_ready (s : AsepState) t' w' :
  asep_state_ok s ->
  ktrans (owned_interp (as_cfg s)) (as_global s) t' w' -> not_done w' ->
  exists d s' i, asep_stutter s d /\ owned_side_ready i (as_cfg d) /\
    asep_move i d s' /\ t' ~ owned_interp (as_cfg s') /\ w' = as_global s'.
Proof.
  intros Hok HT Hw'.
  destruct (ktrans_step_label _ _ _ _ HT Hw') as (o & Ho & ->).
  destruct (owned_trans_forward _ _ _ (proj1 Hok) Ho)
    as [(d & i & og & ol & c' & Hst & Hr & Hm & Hl & ET)|(d & _ & _ & Hl & _)];
    [|exfalso; exact (step_label_not_val _ _ Hl)].
  apply step_label_inj in Hl; subst o.
  exists (asep_restate s d), (asep_advance (asep_restate s d) i og ol c'), i.
  split; [exact (asep_stutter_restate _ _ Hst)|split; [exact Hr|]].
  split; [exact (asep_move_advance i (asep_restate s d) og ol c' Hm)|split; [exact ET|reflexivity]].
Qed.

Lemma asep_visible_forward_owner (s : AsepState) t' w' :
  asep_state_ok s ->
  ktrans (owned_interp (as_cfg s)) (as_global s) t' w' -> not_done w' ->
  exists s' u i, asep_frontier s s' /\ t' ~ owned_interp (as_cfg s') /\
    w' = as_global s' /\
    ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u (as_local s' i) /\
    u ~ owned_interp (project i (as_cfg s')) /\
    owned_interp (project (other i) (as_cfg s')) ~
      owned_interp (project (other i) (as_cfg s)) /\
    as_local s' (other i) = as_local s (other i).
Proof.
  intros Hok HT Hw'.
  destruct (asep_visible_forward_ready s t' w' Hok HT Hw')
    as (d & s' & i & Hst & _ & Hm & Et & Ew).
  pose proof (asep_state_ok_stutter _ _ Hok Hst) as Hokd.
  destruct (asep_move_local _ _ i Hokd Hm) as (u & Hu & Eu).
  destruct (asep_move_foreign _ _ i Hm) as [Ef Ewo].
  destruct Hst as (Hcs & Eg & El).
  destruct (ktrans_semiproper _ _ _ _ _ (symmetry (proj2 (proj2 (proj2 Hcs)) i)) Hu)
    as (v & Hv & Euv).
  exists s', v, i; split.
  - destruct Hm as (og & ol & Hmo & Eg' & Ei & Eo).
    exists i, og, ol; split; [exact (owned_move_stutter_l _ _ _ _ _ _ Hcs Hmo)|].
    rewrite Eg', Ei, Eo, Eg, !El; repeat split.
  - split; [exact Et|split; [exact Ew|]].
    split; [rewrite <- El; exact Hv|].
    split; [etransitivity; [symmetry; exact Euv|exact Eu]|].
    split; [etransitivity; [symmetry; exact Ef|symmetry; apply (proj2 (proj2 (proj2 Hcs)))]|].
    rewrite Ewo; apply El.
Qed.

Lemma asep_local_lift (s : AsepState) i u v :
  asep_state_ok s -> owned_side_ready i (as_cfg s) ->
  ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u v -> not_done v ->
  exists s' t' w', asep_frontier s s' /\ owned_side_ready i (as_cfg s') /\
    ktrans (owned_interp (as_cfg s)) (as_global s) t' w' /\
    t' ~ owned_interp (as_cfg s') /\ u ~ owned_interp (project i (as_cfg s')) /\
    w' = as_global s' /\ v = as_local s' i /\
    owned_interp (project (other i) (as_cfg s')) ~
      owned_interp (project (other i) (as_cfg s)) /\
    as_local s' (other i) = as_local s (other i).
Proof.
  intros Hok Hready HT Hlive; pose proof Hok as (He & Hw & Hl).
  destruct (ktrans_step_label _ _ _ _ HT Hlive) as (o & Ho & ->).
  destruct (owned_local_lift i _ _ _ He Hready Ho)
    as [(og & ol & c' & Hm & Hlab & EU)|(d & _ & _ & _ & _ & Hlab & _)];
    [|exfalso; exact (step_label_not_val _ _ Hlab)].
  apply step_label_inj in Hlab; subst o.
  pose proof Hm as (_ & _ & Hr' & (T & HT' & ET) & _ & Ho').
  exists (asep_advance s i og ol c'), T, (after_logs (step_logs og) (as_global s)).
  split; [exists i; exact (asep_move_advance _ _ _ _ _ Hm)|].
  split; [exact Hr'|split; [exact (step_label_ktrans _ _ _ _ HT' Hw)|]].
  split; [exact ET|split; [exact EU|split; [reflexivity|]]].
  split; [symmetry; apply asep_advance_self|].
  split; [exact Ho'|apply asep_advance_other].
Qed.

Lemma asep_terminal_forward (s : AsepState) t' w' :
  asep_state_ok s ->
  ktrans (owned_interp (as_cfg s)) (as_global s) t' w' -> ~ not_done w' ->
  exists s', asep_stutter s s' /\
    as_global s' = as_global s /\ (forall i, as_local s' i = as_local s i) /\
    tp_size (oc_pool (as_cfg s')) = 0 /\ t' ~ (Stuck : AsepTree) /\
    done_with (fun r predecessor => r = (joined_state (as_cfg s'), tt) /\
      predecessor = as_global s) w'.
Proof.
  intros Hok HT Hnd.
  destruct (ktrans_dead _ _ _ _ HT Hnd) as (x & Hx & Hd).
  destruct (owned_trans_forward _ _ _ (proj1 Hok) Hx)
    as [(d & i & og & ol & c' & _ & _ & _ & Hl & _)|(d & Hst & Hz & Hl & ET)];
    [exfalso; exact (step_label_not_val _ _ (eq_sym Hl))|].
  apply val_eq_inv in Hl; subst x.
  exists (asep_restate s d); split; [exact (asep_stutter_restate _ _ Hst)|].
  split; [reflexivity|split; [intro; reflexivity|]].
  split; [exact Hz|split; [exact ET|exact Hd]].
Qed.

Lemma asep_auc_live P R : asep_pred_ok P -> asep_pred_ok R ->
  forall t w, auc P R t w -> not_done w.
Proof.
  intros HP HR t w H; destruct H as [t w H|t w (H & _)];
    [exact (proj1 HR _ _ H)|exact (proj1 HP _ _ H)].
Qed.

Lemma asep_euc_live P R : asep_pred_ok P -> asep_pred_ok R ->
  forall t w, euc P R t w -> not_done w.
Proof.
  intros HP HR t w H; destruct H as [t w H|t w (H & _)];
    [exact (proj1 HR _ _ H)|exact (proj1 HP _ _ H)].
Qed.

Lemma asep_pred_ok_auc P R :
  asep_pred_ok P -> asep_pred_ok R -> asep_pred_ok (auc P R).
Proof.
  intros HP HR; split; [apply asep_auc_live; assumption|].
  intros t u E w v <-.
  exact (proper_au_equ (meq := sbisim eq) (HP := proj2 HP)
    (HQ := proj2 HR) t u E w w eq_refl).
Qed.

Lemma asep_pred_ok_euc P R :
  asep_pred_ok P -> asep_pred_ok R -> asep_pred_ok (euc P R).
Proof.
  intros HP HR; split; [apply asep_euc_live; assumption|].
  intros t u E w v <-.
  exact (proper_eu_equ (meq := sbisim eq) (HP := proj2 HP)
    (HQ := proj2 HR) t u E w w eq_refl).
Qed.

(** A step is either live or returns a value. *)
Lemma asep_can_step_frontier (t : AsepTree) w :
  can_step t w ->
  (exists u v, ktrans t w u v /\ not_done v) \/
  exists (r : SSig * unit) u, trans (val r) t u.
Proof.
  intros (u & v & HT).
  assert (Hv : not_done v \/ ~ not_done v).
  { destruct v; [left; constructor|left; constructor|right; intro H; inversion H|
      right; intro H; inversion H]. }
  destruct Hv as [Hv|Hv]; [left; exists u, v; auto|right].
  destruct (ktrans_dead _ _ _ _ HT Hv) as (r & Hr & _); exists r, u; exact Hr.
Qed.

Lemma asep_local_terminal_lift (s : AsepState) i (r : SSig * unit) (U : AsepTree) :
  asep_state_ok s -> owned_side_ready i (as_cfg s) ->
  trans (val r) (owned_interp (project i (as_cfg s))) U ->
  exists s', asep_stutter s s' /\
    as_global s' = as_global s /\ (forall j, as_local s' j = as_local s j) /\
    tp_size (oc_pool (project i (as_cfg s'))) = 0 /\
    tp_focus (oc_pool (as_cfg s')) = None /\
    owned_equ (project (other i) (as_cfg s')) (project (other i) (as_cfg s)).
Proof.
  intros Hok Hr HT.
  destruct (owned_local_lift i _ _ _ (proj1 Hok) Hr HT)
    as [(og & ol & c' & _ & Hl & _)|(d & Hst & Hz & Hf & Ef & _)];
    [exfalso; exact (step_label_not_val _ _ (eq_sym Hl))|].
  exists (asep_restate s d); split; [exact (asep_stutter_restate _ _ Hst)|].
  split; [reflexivity|split; [intro; reflexivity|]].
  split; [exact Hz|split; [exact Hf|exact Ef]].
Qed.

Lemma asep_empty_can_step c w :
  erasable c -> not_done w -> tp_size (oc_pool c) = 0 -> can_step (owned_interp c) w.
Proof.
  intros He Hw H0; rewrite (owned_interp_terminal c He H0); destruct Hw as [|Y e v].
  - exists Stuck, (Done (joined_state c,tt)); apply KtransDone, trans_ret.
  - exists Stuck, (Finish e v (joined_state c,tt)); apply KtransFinish, trans_ret.
Qed.

Lemma asep_progress_ready (s : AsepState) i :
  asep_state_ok s -> owned_side_ready i (as_cfg s) ->
  can_step (owned_interp (project i (as_cfg s))) (as_local s i) ->
  can_step (owned_interp (project (other i) (as_cfg s))) (as_local s (other i)) ->
  can_step (owned_interp (as_cfg s)) (as_global s).
Proof.
  intros Hok Hr Hi Ho.
  destruct (asep_can_step_frontier _ _ Hi) as [(u & v & HT & Hlive)|(r & U & HT)].
  - destruct (asep_local_lift s i u v Hok Hr HT Hlive)
      as (s' & t' & w' & _ & _ & Ht & _); exists t', w'; exact Ht.
  - destruct (asep_local_terminal_lift s i r U Hok Hr HT)
      as (mid & Hsil & Eg & El & Hempty & Hfocus & Eforeign).
    rewrite (asep_stutter_global _ _ Hsil), <- Eg.
    pose proof (proj1 (asep_closed_silent _ _ _ asep_closed_true Hok I Hsil)) as Hokm.
    assert (Hother : can_step (owned_interp (project (other i) (as_cfg mid)))
      (as_local mid (other i))).
    { rewrite (owned_interp_equ _ _ Eforeign), El; exact Ho. }
    destruct (asep_can_step_frontier _ _ Hother)
      as [(u & v & HT' & Hlive)|(r' & U' & HT')].
    + destruct (asep_local_lift mid (other i) u v Hokm (or_introl Hfocus) HT' Hlive)
        as (s' & t' & w' & _ & _ & Ht & _); exists t', w'; exact Ht.
    + destruct (asep_local_terminal_lift mid (other i) r' U' Hokm (or_introl Hfocus) HT')
        as (s' & Hsil' & Eg' & El' & Hempty' & Hfocus' & Eforeign').
      rewrite (asep_stutter_global _ _ Hsil'), <- Eg'.
      pose proof (proj1 (asep_closed_silent _ _ _ asep_closed_true Hokm I Hsil')) as Hok'.
      apply asep_empty_can_step; [exact (proj1 Hok')|exact (proj1 (proj2 Hok'))|].
      assert (Hi' : tp_size (oc_pool (project i (as_cfg s'))) = 0).
      { assert (Hii : other (other i) = i) by (destruct i; reflexivity).
        rewrite Hii in Eforeign'; rewrite (tp_equ_size _ _ (proj1 Eforeign')); exact Hempty. }
      pose proof (project_size_partition (as_cfg s')) as Hpart.
      destruct i; cbn [other] in Hempty'; rewrite Hi', Hempty' in Hpart;
        symmetry; exact Hpart.
Qed.

Lemma asep_progress (s : AsepState) :
  asep_state_ok s ->
  can_step (owned_interp (project Child (as_cfg s))) (as_local s Child) ->
  can_step (owned_interp (project Parent (as_cfg s))) (as_local s Parent) ->
  can_step (owned_interp (as_cfg s)) (as_global s).
Proof.
  intros Hok HC HP.
  destruct (tp_focus (oc_pool (as_cfg s))) as [j|] eqn:Hfocus.
  - remember (Vector.nth (tp_tags (oc_pool (as_cfg s))) j) as i eqn:Hi.
    assert (Hr : owned_side_ready i (as_cfg s)).
    { right; exists j; split; [exact Hfocus|symmetry; exact Hi]. }
    apply (asep_progress_ready s i Hok Hr); destruct i; cbn [other]; assumption.
  - apply (asep_progress_ready s Child Hok (or_introl Hfocus)); assumption.
Qed.

Lemma asep_anc_live (s : AsepState) i P R (u : AsepTree) (v : AsepWorld) :
  asep_state_ok s ->
  anc P R (owned_interp (project i (as_cfg s))) (as_local s i) ->
  (forall t w, R t w -> not_done w) ->
  ktrans (owned_interp (as_cfg s)) (as_global s) u v -> not_done v.
Proof.
  intros Hok HC HR HT.
  assert (Hcontra : ~ not_done v -> False).
  { intro Hdead.
    destruct (asep_terminal_forward s u v Hok HT Hdead)
      as (s' & Hsil & Eg & El & Hempty & _).
    pose proof (proj1 (asep_closed_silent _ _ _ asep_closed_true Hok I Hsil)) as Hok'.
    assert (E : owned_interp (project i (as_cfg s)) ~
      (Ret (joined_state (project i (as_cfg s')),tt) : AsepTree)).
    { etransitivity; [exact (asep_stutter_local _ _ i Hsil)|apply owned_interp_terminal;
        [eapply erasable_project; exact (proj1 Hok')|apply project_size_terminal, Hempty]]. }
    destruct HC as (_ & _ & Hnext).
    assert (Hret : exists t' w', ktrans
      (Ret (joined_state (project i (as_cfg s')),tt) : AsepTree) (as_local s i) t' w' /\
      ~ not_done w').
    { destruct (proj2 (proj2 Hok) i) as [|Y e x].
      - exists Stuck, (Done (joined_state (project i (as_cfg s')),tt));
          split; [apply KtransDone, trans_ret|intro H; inversion H].
      - exists Stuck, (Finish e x (joined_state (project i (as_cfg s')),tt));
          split; [apply KtransFinish, trans_ret|intro H; inversion H]. }
    destruct Hret as (t' & w' & Ht & Hdead').
    destruct (ktrans_semiproper _ _ _ _ _ (symmetry E) Ht) as (q & Hq & _).
    exact (Hdead' (HR q w' (Hnext q w' Hq))). }
  destruct v; try constructor; exfalso; apply Hcontra; intro H; inversion H.
Qed.

Theorem asep_anc_compose (I : AsepState -> Prop) (P P' Q Q' : AsepPred) t w :
  asep_closed I ->
  asep_pred_ok P -> asep_pred_ok P' -> asep_pred_ok Q -> asep_pred_ok Q' ->
  asep_sat I (anc P P') (anc Q Q') t w ->
  anc (asep_sat I P Q)
    (fun u v => asep_sat I P' Q u v \/ asep_sat I P Q' u v) t w.
Proof.
  intros Hclosed HP HP' HQ HQ' H.
  apply asep_sat_inv in H as (s & Et & -> & Hok & Hwf & HI & HC & HPar).
  split.
  - exists s; split; [exact Et|]; split; [reflexivity|].
    apply asep_at_intro; [exact Hok|exact HI|exact (proj1 HC)|exact (proj1 HPar)].
  - split.
    + rewrite Et; eapply asep_progress;
        [exact Hok|exact (proj1 (proj2 HC))|exact (proj1 (proj2 HPar))].
    + intros u v HT.
      destruct (ktrans_semiproper _ _ _ _ _ Et HT) as (q & Hq & Eu).
      pose proof (asep_anc_live s Child P P' q v Hok HC (proj1 HP') Hq) as Hv.
      destruct (asep_visible_forward_owner s q v Hok Hq Hv)
        as (s' & r & i & Hfront & Eq & Ev & Hlocal & Er & Ef & Ew).
      destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
      destruct i; [left|right]; exists s'; split;
        [etransitivity; [exact Eu|exact Eq]| |etransitivity; [exact Eu|exact Eq]|];
        split; [exact Ev| |exact Ev|]; apply asep_at_intro;
        try exact Hok'; try exact HI'; cbn [other] in Ef, Ew.
      * eapply asep_pred_transport; [exact HP'|exact Er|apply (proj2 (proj2 HC)), Hlocal].
      * rewrite Ew; eapply asep_pred_transport; [exact HQ|symmetry; exact Ef|exact (proj1 HPar)].
      * rewrite Ew; eapply asep_pred_transport; [exact HP|symmetry; exact Ef|exact (proj1 HC)].
      * eapply asep_pred_transport; [exact HQ'|exact Er|apply (proj2 (proj2 HPar)), Hlocal].
Qed.

Lemma asep_enc_ready (s : AsepState) i (P R : AsepPred) :
  asep_state_ok s -> owned_side_ready i (as_cfg s) -> asep_pred_ok R ->
  enc P R (owned_interp (project i (as_cfg s))) (as_local s i) ->
  exists s' q, asep_frontier s s' /\
    ktrans (owned_interp (as_cfg s)) (as_global s) q (as_global s') /\
    q ~ owned_interp (as_cfg s') /\
    R (owned_interp (project i (as_cfg s'))) (as_local s' i) /\
    owned_interp (project (other i) (as_cfg s')) ~
      owned_interp (project (other i) (as_cfg s)) /\
    as_local s' (other i) = as_local s (other i).
Proof.
  intros Hok Hready HR (_ & r & v & HT & Hpost).
  destruct (asep_local_lift s i r v Hok Hready HT (proj1 HR r v Hpost))
    as (s' & q & w' & Hfront & _ & Hq & Eq & Er & Ew & Ev & Ef & El).
  subst w' v; exists s', q; split; [exact Hfront|]; split; [exact Hq|].
  split; [exact Eq|]; split.
  - eapply asep_pred_transport; [exact HR|exact Er|exact Hpost].
  - split; assumption.
Qed.

Theorem asep_enc_compose (I : AsepState -> Prop) (P P' Q Q' : AsepPred) t w :
  asep_closed I ->
  asep_pred_ok P -> asep_pred_ok P' -> asep_pred_ok Q -> asep_pred_ok Q' ->
  asep_sat I (enc P P') (enc Q Q') t w ->
  enc (asep_sat I P Q)
    (fun u v => asep_sat I P' Q u v \/ asep_sat I P Q' u v) t w.
Proof.
  intros Hclosed HP HP' HQ HQ' H.
  apply asep_sat_inv in H as (s & Et & -> & Hok & Hwf & HI & HC & HPar).
  split.
  - exists s; split; [exact Et|]; split; [reflexivity|].
    apply asep_at_intro; [exact Hok|exact HI|exact (proj1 HC)|exact (proj1 HPar)].
  - assert (Hready : exists i, owned_side_ready i (as_cfg s)).
    { destruct (tp_focus (oc_pool (as_cfg s))) as [j|] eqn:Hf.
      - exists (Vector.nth (tp_tags (oc_pool (as_cfg s))) j); right; exists j; auto.
      - exists Child; left; exact Hf. }
    destruct Hready as ([|] & Hready).
    + destruct (asep_enc_ready s Child P P' Hok Hready HP' HC)
        as (s' & q & Hfront & HT & Eq & Hpost & Ef & Ew).
      destruct (ktrans_semiproper _ _ _ _ _ (symmetry Et) HT) as (r & HTr & Er).
      destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
      exists r, (as_global s'); split; [exact HTr|]; left.
      exists s'; split; [etransitivity; [symmetry; exact Er|exact Eq]|].
      split; [reflexivity|]; apply asep_at_intro; [exact Hok'|exact HI'|exact Hpost|].
      cbn [other] in Ef, Ew; rewrite Ew; eapply asep_pred_transport;
        [exact HQ|symmetry; exact Ef|exact (proj1 HPar)].
    + destruct (asep_enc_ready s Parent Q Q' Hok Hready HQ' HPar)
        as (s' & q & Hfront & HT & Eq & Hpost & Ef & Ew).
      destruct (ktrans_semiproper _ _ _ _ _ (symmetry Et) HT) as (r & HTr & Er).
      destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
      exists r, (as_global s'); split; [exact HTr|]; right.
      exists s'; split; [etransitivity; [symmetry; exact Er|exact Eq]|].
      split; [reflexivity|]; apply asep_at_intro; [exact Hok'|exact HI'| |exact Hpost].
      cbn [other] in Ef, Ew; rewrite Ew; eapply asep_pred_transport;
        [exact HP|symmetry; exact Ef|exact (proj1 HC)].
Qed.

(** Next with a true guard still advances only one lineage on the shared run. *)
Corollary asep_ax_compose (I : AsepState -> Prop) (P Q : AsepPred) t w :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_sat I
    (anc (entails (SSig * unit) false (CNow (fun _ => True))) P)
    (anc (entails (SSig * unit) false (CNow (fun _ => True))) Q) t w ->
  anc (entails (SSig * unit) false (CNow (fun _ => True)))
    (fun u v =>
      asep_sat I P (entails (SSig * unit) false (CNow (fun _ => True))) u v \/
      asep_sat I (entails (SSig * unit) false (CNow (fun _ => True))) Q u v) t w.
Proof.
  intros Hclosed HP HQ H.
  destruct (asep_anc_compose I
    (entails (SSig * unit) false (CNow (fun _ => True))) P
    (entails (SSig * unit) false (CNow (fun _ => True))) Q t w Hclosed
    (asep_pred_ok_entails (b:=false) _) HP
    (asep_pred_ok_entails (b:=false) _) HQ H) as (_ & Hcan & Hnext).
  split; [apply ticl_now; split; [constructor|eapply can_step_not_done; exact Hcan]|].
  split; assumption.
Qed.

Corollary asep_ex_compose (I : AsepState -> Prop) (P Q : AsepPred) t w :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_sat I
    (enc (entails (SSig * unit) false (CNow (fun _ => True))) P)
    (enc (entails (SSig * unit) false (CNow (fun _ => True))) Q) t w ->
  enc (entails (SSig * unit) false (CNow (fun _ => True)))
    (fun u v =>
      asep_sat I P (entails (SSig * unit) false (CNow (fun _ => True))) u v \/
      asep_sat I (entails (SSig * unit) false (CNow (fun _ => True))) Q u v) t w.
Proof.
  intros Hclosed HP HQ H.
  destruct (asep_enc_compose I
    (entails (SSig * unit) false (CNow (fun _ => True))) P
    (entails (SSig * unit) false (CNow (fun _ => True))) Q t w Hclosed
    (asep_pred_ok_entails (b:=false) _) HP
    (asep_pred_ok_entails (b:=false) _) HQ H) as (_ & u & v & HT & Hnext).
  split; [apply ticl_now; split; [constructor|]|exists u,v; auto].
  eapply can_step_not_done; exists u,v; exact HT.
Qed.

Theorem asep_agc_compose (I : AsepState -> Prop) (P Q : AsepPred) t w :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_sat I (agc P) (agc Q) t w -> agc (asep_sat I P Q) t w.
Proof.
  intros Hclosed HP HQ; revert t w.
  coinduction R CIH; intros t w H.
  apply asep_sat_inv in H as (s & Et & Ew & Hok & Hwf & HI & HC & HPar).
  pose proof HC as HCstep; pose proof HPar as HPstep; step in HCstep; step in HPstep.
  assert (Hnext : asep_sat I (anc P (agc P)) (anc Q (agc Q)) t w).
  { exists s; split; [exact Et|]; split; [exact Ew|].
    apply asep_at_intro; assumption. }
  destruct (asep_anc_compose I P (agc P) Q (agc Q) t w Hclosed
    HP (asep_pred_ok_agc P HP) HQ (asep_pred_ok_agc Q HQ) Hnext) as (Hnow & Hcan & _).
  split; [exact Hnow|]; split; [exact Hcan|].
  intros u v HT; subst w.
  destruct (ktrans_semiproper _ _ _ _ _ Et HT) as (q & Hq & Eu).
  pose proof (asep_anc_live s Child P (agc P) q v Hok HCstep
    (proj1 (asep_pred_ok_agc P HP)) Hq) as Hlive.
  destruct (asep_visible_forward_owner s q v Hok Hq Hlive)
    as (s' & r & i & Hfront & Eq & Ev & HTi & Er & Ef & Eworld).
  destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
  apply CIH; exists s'; split; [etransitivity; [exact Eu|exact Eq]|].
  split; [exact Ev|]; apply asep_at_intro; [exact Hok'|exact HI'| |];
    destruct i; cbn [other] in Ef, Eworld.
  - eapply asep_pred_transport; [apply asep_pred_ok_agc, HP|exact Er|].
    apply (proj2 (proj2 HCstep)), HTi.
  - rewrite Eworld; eapply asep_pred_transport;
      [apply asep_pred_ok_agc, HP|symmetry; exact Ef|exact HC].
  - rewrite Eworld; eapply asep_pred_transport;
      [apply asep_pred_ok_agc, HQ|symmetry; exact Ef|exact HPar].
  - eapply asep_pred_transport; [apply asep_pred_ok_agc, HQ|exact Er|].
    apply (proj2 (proj2 HPstep)), HTi.
Qed.

Definition asep_ret (I : AsepState -> Prop) (RC RP : AsepRet) : AsepRet :=
  fun r w => exists s,
    asep_state_ok s /\ I s /\ tp_size (oc_pool (as_cfg s)) = 0 /\
    owned_result_rel (joined_state (as_cfg s), tt) r /\ w = as_global s /\
    asep
      (state_obligation Child
        (fun c => RC (joined_state c, tt) (as_local s Child)) (as_cfg s))
      (state_obligation Parent
        (fun c => RP (joined_state c, tt) (as_local s Parent)) (as_cfg s))
      (joined_heap (as_cfg s)).

Definition asep_until_guard (I : AsepState -> Prop) (P Q : AsepPred)
    (RC RP : AsepRet) : AsepPred :=
  fun t w =>
    asep_sat I P Q t w \/
    asep_sat I (entails (SSig * unit) true (CRet RC)) Q t w \/
    asep_sat I P (entails (SSig * unit) true (CRet RP)) t w.

Lemma asep_ret_elim (I : AsepState -> Prop) (RC RP : AsepRet) st w :
  asep_ret I RC RP (st,tt) w -> exists s,
    asep_state_ok s /\ I s /\ tp_size (oc_pool (as_cfg s)) = 0 /\
    owned_wf (as_cfg s) /\ st = joined_state (as_cfg s) /\ w = as_global s /\
    RC (local_state Child (as_cfg s),tt) (as_local s Child) /\
    RP (local_state Parent (as_cfg s),tt) (as_local s Parent).
Proof.
  intros (s & Hok & HI & Ht & Hresult & Hw & Hsep).
  pose proof (proj1 (proj1 Hok)) as Hwf.
  pose proof Hwf as (_ & _ & _ & _ & _ & _ & _ & Hd).
  unfold state_obligation, joined_heap in Hsep.
  apply (proj1 (asep_pinned _ _ _ _ Hd)) in Hsep as [HC HP].
  rewrite !owned_joined_state_project in HC, HP.
  assert (Es : st = joined_state (as_cfg s)).
  { destruct st as [h aux]; destruct Hresult as (_ & Ex & Eh).
    change ((oc_ctx (as_cfg s), global_count (as_cfg s)) = aux) in Ex.
    change (joined_heap (as_cfg s) ≈ h) in Eh.
    unfold joined_state; rewrite (managed_heap_ext _ _ Eh), Ex; reflexivity. }
  exists s; exact (conj Hok (conj HI (conj Ht (conj Hwf (conj Es (conj Hw (conj HC HP))))))).
Qed.

Lemma asep_ret_no_live R (t : AsepTree) w u v :
  entails (SSig * unit) true (CRet R) t w -> ktrans t w u v -> ~ not_done v.
Proof.
  intros (x & HR & _ & _ & Hnext) HT Hv.
  specialize (Hnext u v HT); inversion Hnext; subst; inversion Hv.
Qed.

Lemma asep_at_auc_ret_step (I : AsepState -> Prop) (P Q : AsepPred)
    (RC RP : AsepRet) (s s' : AsepState) :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_at I (auc P (entails (SSig * unit) true (CRet RC)))
    (auc Q (entails (SSig * unit) true (CRet RP))) s ->
  asep_stutter s s' \/ asep_frontier s s' ->
  asep_at I (auc P (entails (SSig * unit) true (CRet RC)))
    (auc Q (entails (SSig * unit) true (CRet RP))) s'.
Proof.
  intros Hclosed HP HQ H Hstep.
  apply asep_at_inv in H as (Hok & Hwf & HI & HC & HPar).
  assert (Hok' : asep_state_ok s').
  { destruct Hstep as [Hs|Hs];
      [exact (asep_state_ok_stutter _ _ Hok Hs)|exact (asep_state_ok_frontier _ _ Hok Hs)]. }
  assert (Hlocal : forall i A R, asep_pred_ok A ->
    auc A (entails (SSig * unit) true (CRet R))
      (owned_interp (project i (as_cfg s))) (as_local s i) ->
    auc A (entails (SSig * unit) true (CRet R))
      (owned_interp (project i (as_cfg s'))) (as_local s' i)).
  { intros i A R HA HU.
    destruct (asep_local_step_inv s s' i Hok Hstep) as [(Et & Ew)|(u & HT & Eu)].
    - rewrite Ew; eapply asep_pred_transport;
        [apply asep_pred_ok_auc; [exact HA|apply asep_pred_ok_entails]|exact Et|exact HU].
    - destruct HU as [t w HR|t w (_ & _ & Hnext)].
      + exfalso; eapply asep_ret_no_live; [exact HR|exact HT|exact (proj2 (proj2 Hok') i)].
      + eapply asep_pred_transport;
          [apply asep_pred_ok_auc; [exact HA|apply asep_pred_ok_entails]|exact Eu|apply Hnext, HT]. }
  apply asep_at_intro.
  - exact Hok'.
  - exact (Hclosed s s' Hok HI Hstep).
  - exact (Hlocal Child P RC HP HC).
  - exact (Hlocal Parent Q RP HQ HPar).
Qed.

Lemma asep_auc_ret_empty (c : OwnedCfg) (P : AsepPred) (R : AsepRet) w :
  erasable c -> tp_size (oc_pool c) = 0 -> asep_pred_ok P ->
  auc P (entails (SSig * unit) true (CRet R)) (owned_interp c) w ->
  entails (SSig * unit) true (CRet R) (owned_interp c) w.
Proof.
  intros He H0 HP HU.
  inversion HU as [t w0 HR|t w0 Hstep]; subst; [exact HR|].
  destruct Hstep as (HG & (u & v & HT) & Hnext).
  exfalso.
    assert (Hret : entails (SSig * unit) true (CRet (fun _ _ => True)) (owned_interp c) w).
    { rewrite (owned_interp_terminal c He H0); apply ret_ret;
        [exact (proj1 HP _ _ HG)|constructor]. }
    eapply asep_ret_no_live; [exact Hret|exact HT|].
    exact (asep_auc_live P (entails (SSig * unit) true (CRet R))
      HP (asep_pred_ok_entails (b := true) (CRet R)) u v (Hnext u v HT)).
Qed.

Lemma asep_ret_local_frontier R (t : AsepTree) w :
  entails (SSig * unit) true (CRet R) t w ->
  exists (r : SSig * unit) u, trans (val r) t u.
Proof.
  intros HR; pose proof HR as (x & _ & _ & Hcan & _).
  destruct (asep_can_step_frontier t w Hcan)
    as [(u & v & HT & Hv)|Hdone]; [|exact Hdone].
  exfalso; eapply asep_ret_no_live; eauto.
Qed.

Lemma asep_ret_value R (x : SSig * unit) w :
  entails (SSig * unit) true (CRet R) (Ret x : AsepTree) w -> R x w.
Proof.
  intros (r & HR & _ & (u & v & HT) & Hall).
  specialize (Hall u v HT); apply done_of_eq in Hall.
  assert (Hd : done_eq r v).
  { eapply done_with_mono; [|exact Hall]; intros y p (E & _); exact E. }
  destruct (ktrans_done_eq_inv _ _ _ _ _ HT Hd) as (Hval & _).
  apply trans_ret_inv in Hval as (_ & Hval).
  apply val_eq_inv in Hval; subst r; exact HR.
Qed.

Lemma asep_ret_empty c R w :
  erasable c -> tp_size (oc_pool c) = 0 ->
  entails (SSig * unit) true (CRet R) (owned_interp c) w ->
  R (joined_state c,tt) w.
Proof.
  intros He H0 HR; apply (asep_ret_value R (joined_state c,tt) w).
  rewrite <- (owned_interp_terminal c He H0); exact HR.
Qed.

Lemma asep_ret_unfocused_empty c R w :
  erasable c -> tp_focus (oc_pool c) = None ->
  entails (SSig * unit) true (CRet R) (owned_interp c) w ->
  tp_size (oc_pool c) = 0.
Proof.
  intros _ Hf HR.
  pose proof (proj1 (asep_pred_ok_entails (b := true) (CRet R)) _ _ HR) as Hw.
  destruct (Nat.eq_dec (tp_size (oc_pool c)) 0) as [Hn|Hn]; [exact Hn|exfalso].
  destruct (owned_unfocused_live c w Hf ltac:(lia) Hw) as (u & Hu).
  exact (asep_ret_no_live R _ w u w HR Hu Hw).
Qed.

Lemma asep_ret_frontier (s : AsepState) (RC RP : AsepRet) :
  asep_state_ok s ->
  (entails (SSig * unit) true (CRet RC)
     (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
   entails (SSig * unit) true (CRet RP)
     (owned_interp (project Parent (as_cfg s))) (as_local s Parent)) ->
  exists s', asep_stutter s s' /\
    as_global s' = as_global s /\ (forall i, as_local s' i = as_local s i) /\
    tp_size (oc_pool (as_cfg s')) = 0 /\
    owned_interp (as_cfg s) ~ (Ret (joined_state (as_cfg s'),tt) : AsepTree) /\
    RC (local_state Child (as_cfg s'),tt) (as_local s' Child) /\
    RP (local_state Parent (as_cfg s'),tt) (as_local s' Parent).
Proof.
  intros Hok Hpair; pose proof (proj1 Hok) as He.
  set (R := fun i : side => match i with Child => RC | Parent => RP end).
  assert (Hlocal : forall i, entails (SSig * unit) true (CRet (R i))
    (owned_interp (project i (as_cfg s))) (as_local s i)).
  { intros []; exact (proj1 Hpair) || exact (proj2 Hpair). }
  assert (Hend : exists s', asep_stutter s s' /\ tp_size (oc_pool (as_cfg s')) = 0).
  { destruct (tp_focus (oc_pool (as_cfg s))) as [j|] eqn:Hfocus.
    - set (i := Vector.nth (tp_tags (oc_pool (as_cfg s))) j).
      assert (Hi : Vector.nth (tp_tags (oc_pool (as_cfg s))) j = i) by reflexivity.
      assert (Hr : owned_side_ready i (as_cfg s)) by (right; exists j; auto).
      assert (Hfo : tp_focus (oc_pool (project (other i) (as_cfg s))) = None).
      { apply (project_focus_foreign (other i) (oc_pool (as_cfg s)) j Hfocus).
        rewrite Hi; destruct i; discriminate. }
      assert (Ho : tp_size (oc_pool (project (other i) (as_cfg s))) = 0).
      { eapply asep_ret_unfocused_empty;
          [eapply erasable_project; exact He|exact Hfo|apply Hlocal]. }
      destruct (asep_ret_local_frontier (R i) _ _ (Hlocal i)) as (r & U & HT).
      destruct (asep_local_terminal_lift s i r U Hok Hr HT)
        as (s' & Hsil & Eg & El & Hempty & Hf & Eother).
      exists s'; split; [exact Hsil|].
      assert (Ho' : tp_size (oc_pool (project (other i) (as_cfg s'))) = 0).
      { rewrite (tp_equ_size _ _ (proj1 Eother)); exact Ho. }
      pose proof (project_size_partition (as_cfg s')) as Hpart.
      destruct i; cbn [other] in Ho'; rewrite Hempty, Ho' in Hpart; symmetry; exact Hpart.
    - assert (Hempty : forall i, tp_size (oc_pool (project i (as_cfg s))) = 0).
      { intro i; eapply asep_ret_unfocused_empty;
          [eapply erasable_project; exact He|apply project_focus_none, Hfocus|apply Hlocal]. }
      exists s; split; [exact (asep_stutter_refl s He)|].
      pose proof (project_size_partition (as_cfg s)) as Hpart.
      rewrite (Hempty Child), (Hempty Parent) in Hpart; symmetry; exact Hpart. }
  destruct Hend as (s' & Hsil & Hempty).
  pose proof Hsil as (_ & Eg & El).
  pose proof (proj1 (asep_closed_silent _ _ _ asep_closed_true Hok I Hsil)) as Hok'.
  pose proof (proj1 Hok') as He'.
  exists s'; split; [exact Hsil|]; split; [exact Eg|]; split; [exact El|].
  split; [exact Hempty|]; split.
  - etransitivity; [exact (asep_stutter_global _ _ Hsil)|].
    apply owned_interp_terminal; [exact He'|exact Hempty].
  - assert (Hpost : forall i, R i (local_state i (as_cfg s'),tt) (as_local s' i)).
    { intro i; rewrite <- owned_joined_state_project; eapply asep_ret_empty.
      - eapply erasable_project; exact He'.
      - apply project_size_terminal, Hempty.
      - rewrite <- (asep_stutter_local _ _ i Hsil), El; apply Hlocal. }
    split; [exact (Hpost Child)|exact (Hpost Parent)].
Qed.

Theorem asep_ret_compose (I : AsepState -> Prop) (RC RP : AsepRet) t w :
  asep_closed I ->
  asep_sat I (entails (SSig * unit) true (CRet RC))
    (entails (SSig * unit) true (CRet RP)) t w ->
  entails (SSig * unit) true (CRet (asep_ret I RC RP)) t w.
Proof.
  intros Hclosed H.
  apply asep_sat_inv in H as (s & Et & -> & Hok & Hwf & HI & HC & HP).
  destruct (asep_ret_frontier s RC RP Hok (conj HC HP))
    as (s' & Hsil & Eg & El & H0 & Eret & HC' & HP').
  destruct (asep_closed_silent I s s' Hclosed Hok HI Hsil) as [Hok' HI'].
  rewrite Et, Eret; apply ret_ret; [exact (proj1 (proj2 Hok))|].
  exists s'; split; [exact Hok'|]; split; [exact HI'|]; split; [exact H0|]; split.
  - unfold owned_result_rel; repeat split; reflexivity.
  - split; [symmetry; exact Eg|].
    pose proof (proj1 (proj1 Hok')) as (_ & _ & _ & _ & _ & _ & _ & Hd).
    unfold state_obligation, joined_heap; apply (proj2 (asep_pinned _ _ _ _ Hd)).
    rewrite !owned_joined_state_project; split; assumption.
Qed.

Lemma asep_until_guard_proper (I : AsepState -> Prop)
    (P Q : AsepPred) (RC RP : AsepRet) :
  Proper (sbisim eq ==> eq ==> iff) (asep_until_guard I P Q RC RP).
Proof.
  intros t u E w v <-; unfold asep_until_guard.
  rewrite (proj2 (asep_sat_pred_ok I P Q) t u E w w eq_refl),
    (proj2 (asep_sat_pred_ok I (entails (SSig * unit) true (CRet RC)) Q) t u E w w eq_refl),
    (proj2 (asep_sat_pred_ok I P (entails (SSig * unit) true (CRet RP))) t u E w w eq_refl).
  reflexivity.
Qed.

Lemma asep_until_au_proper (I : AsepState -> Prop) (P Q : AsepPred) (RC RP : AsepRet) :
  Proper (sbisim eq ==> eq ==> iff)
    (auc (asep_until_guard I P Q RC RP)
      (entails (SSig * unit) true (CRet (asep_ret I RC RP)))).
Proof.
  intros t u E w v <-.
  exact (proper_au_equ (meq := sbisim eq)
    (HP := asep_until_guard_proper I P Q RC RP)
    (HQ := proj2 (asep_pred_ok_entails (b := true) (CRet (asep_ret I RC RP))))
    t u E w w eq_refl).
Qed.

Lemma asep_until_eu_proper (I : AsepState -> Prop) (P Q : AsepPred) (RC RP : AsepRet) :
  Proper (sbisim eq ==> eq ==> iff)
    (euc (asep_until_guard I P Q RC RP)
      (entails (SSig * unit) true (CRet (asep_ret I RC RP)))).
Proof.
  intros t u E w v <-.
  exact (proper_eu_equ (meq := sbisim eq)
    (HP := asep_until_guard_proper I P Q RC RP)
    (HQ := proj2 (asep_pred_ok_entails (b := true) (CRet (asep_ret I RC RP))))
    t u E w w eq_refl).
Qed.

Lemma asep_ret_can_step R (t : AsepTree) (w : AsepWorld) :
  entails (SSig * unit) true (CRet R) t w -> can_step t w.
Proof. intros (r & HR & Hnd & Hcan & _); exact Hcan. Qed.

Lemma asep_until_guard_live (I : AsepState -> Prop) (P Q : AsepPred) (RC RP : AsepRet) t w :
  asep_until_guard I P Q RC RP t w -> not_done w.
Proof.
  intros [H|[H|H]]; eapply (proj1 (asep_sat_pred_ok _ _ _)); exact H.
Qed.

(** The nested inductions decrease the Child and Parent AU derivations.
    Their current views carry the ordinary invariant through each frontier. *)
Lemma asep_until_auc (I : AsepState -> Prop) (P Q : AsepPred) (RC RP : AsepRet) :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  forall s, asep_state_ok s -> I s ->
    auc P (entails (SSig * unit) true (CRet RC))
      (owned_interp (project Child (as_cfg s))) (as_local s Child) ->
    auc Q (entails (SSig * unit) true (CRet RP))
      (owned_interp (project Parent (as_cfg s))) (as_local s Parent) ->
    auc (asep_until_guard I P Q RC RP)
      (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
      (owned_interp (as_cfg s)) (as_global s).
Proof.
  intros Hclosed HP HQ s0 Hok0 HI0 HC0 HP0.
  set (G := asep_until_guard I P Q RC RP).
  change (auc G
    (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
    (owned_interp (as_cfg s0)) (as_global s0)).
  pose proof (asep_pred_ok_entails (b := true) (CRet RC)) as HRC.
  pose proof (asep_pred_ok_entails (b := true) (CRet RP)) as HRP.
  pose proof (asep_pred_ok_auc P _ HP HRC) as HAC.
  pose proof (asep_pred_ok_auc Q _ HQ HRP) as HAP.
  pose proof (asep_until_au_proper I P Q RC RP) as HAU.
  assert (Hmain : forall tc wc,
    auc P (entails (SSig * unit) true (CRet RC)) tc wc ->
    forall s, asep_state_ok s -> I s ->
      tc ~ owned_interp (project Child (as_cfg s)) ->
      wc = as_local s Child ->
      auc Q (entails (SSig * unit) true (CRet RP))
        (owned_interp (project Parent (as_cfg s))) (as_local s Parent) ->
      auc G (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
        (owned_interp (as_cfg s)) (as_global s)).
  { refine (auc_ind (fun tc wc => _) _ _).
    - intros tc wc HC.
      assert (Hparent : forall tp wp,
        auc Q (entails (SSig * unit) true (CRet RP)) tp wp ->
        forall s, asep_state_ok s -> I s ->
          tc ~ owned_interp (project Child (as_cfg s)) ->
          wc = as_local s Child ->
          tp ~ owned_interp (project Parent (as_cfg s)) ->
          wp = as_local s Parent ->
          auc G (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
            (owned_interp (as_cfg s)) (as_global s)).
      { refine (auc_ind (fun tp wp => _) _ _).
        + intros tp wp HPret s Hok HI EC EW EP EWp; subst wc wp.
          apply MatchA; eapply asep_ret_compose; [exact Hclosed|].
          apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; eapply asep_pred_transport; eauto.
        + intros tp wp HPstep IHp s Hok HI EC EW EP EWp; subst wc wp.
          pose proof (proj1 (proj1 Hok)) as Hwf.
          assert (HCz : entails (SSig * unit) true (CRet RC)
            (owned_interp (project Child (as_cfg s))) (as_local s Child)).
          { eapply asep_pred_transport; eauto. }
          pose proof (asep_pred_transport _ (asep_pred_ok_anc Q _ HQ HAP)
            _ _ _ EP HPstep) as HPz.
          apply StepA; split.
          * unfold G; right; left.
            apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; [exact HCz|exact (proj1 HPz)].
          * split.
            -- eapply asep_progress;
                 [exact Hok|exact (asep_ret_can_step _ _ _ HCz)|
                  exact (proj1 (proj2 HPz))].
            -- intros u v HT.
               pose proof (asep_anc_live s Parent Q _ u v
                 Hok HPz (proj1 HAP) HT) as Hlive.
               destruct (asep_visible_forward_owner s u v
                 Hok HT Hlive)
                 as (s' & r & i & Hfront & Eu & Ev & Hmove & Er & Ef & Ewf).
               destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
               destruct i.
               ++ exfalso; eapply asep_ret_no_live; [exact HCz|exact Hmove|].
                  exact (proj2 (proj2 Hok') Child).
               ++ cbn [other] in Ef, Ewf.
                  rewrite Ev.
                  apply (proj2 (HAU u _ Eu _ _ eq_refl)).
                  destruct (ktrans_semiproper _ _ _ _ _ (symmetry EP) Hmove)
                    as (r' & Hr' & Er').
                  apply (proj2 (proj2 IHp) r' (as_local s' Parent) Hr' s').
                  ** exact Hok'.
                  ** exact HI'.
                  ** etransitivity; [exact EC|symmetry; exact Ef].
                  ** rewrite Ewf; reflexivity.
                  ** etransitivity; [symmetry; exact Er'|exact Er].
                  ** reflexivity. }
      intros s Hok HI EC EW HPz.
      eapply Hparent;
        [exact HPz|exact Hok|exact HI|exact EC|exact EW|reflexivity|reflexivity].
    - intros tc wc HCstep IHc.
      assert (Hparent : forall tp wp,
        auc Q (entails (SSig * unit) true (CRet RP)) tp wp ->
        forall s, asep_state_ok s -> I s ->
          tc ~ owned_interp (project Child (as_cfg s)) ->
          wc = as_local s Child ->
          tp ~ owned_interp (project Parent (as_cfg s)) ->
          wp = as_local s Parent ->
          auc G (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
            (owned_interp (as_cfg s)) (as_global s)).
      { refine (auc_ind (fun tp wp => _) _ _).
        + intros tp wp HPret s Hok HI EC EW EP EWp; subst wc wp.
          pose proof (proj1 (proj1 Hok)) as Hwf.
          pose proof (asep_pred_transport _ (asep_pred_ok_anc P _ HP HAC)
            _ _ _ EC HCstep) as HCz.
          assert (HPz : entails (SSig * unit) true (CRet RP)
            (owned_interp (project Parent (as_cfg s))) (as_local s Parent)).
          { eapply asep_pred_transport; eauto. }
          apply StepA; split.
          * unfold G; right; right.
            apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; [exact (proj1 HCz)|exact HPz].
          * split.
            -- eapply asep_progress;
                 [exact Hok|exact (proj1 (proj2 HCz))|
                  exact (asep_ret_can_step _ _ _ HPz)].
            -- intros u v HT.
               pose proof (asep_anc_live s Child P _ u v
                 Hok HCz (proj1 HAC) HT) as Hlive.
               destruct (asep_visible_forward_owner s u v
                 Hok HT Hlive)
                 as (s' & r & i & Hfront & Eu & Ev & Hmove & Er & Ef & Ewf).
               destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
               destruct i.
               ++ cbn [other] in Ef, Ewf.
                  rewrite Ev.
                  apply (proj2 (HAU u _ Eu _ _ eq_refl)).
                  destruct (ktrans_semiproper _ _ _ _ _ (symmetry EC) Hmove)
                    as (r' & Hr' & Er').
                  apply (proj2 (proj2 IHc) r' (as_local s' Child) Hr' s').
                  ** exact Hok'.
                  ** exact HI'.
                  ** etransitivity; [symmetry; exact Er'|exact Er].
                  ** reflexivity.
                  ** apply MatchA; rewrite Ewf.
                     eapply asep_pred_transport; [exact HRP|symmetry; exact Ef|exact HPz].
               ++ exfalso; eapply asep_ret_no_live; [exact HPz|exact Hmove|].
                  exact (proj2 (proj2 Hok') Parent).
        + intros tp wp HPstep IHp s Hok HI EC EW EP EWp; subst wc wp.
          pose proof (proj1 (proj1 Hok)) as Hwf.
          pose proof (asep_pred_transport _ (asep_pred_ok_anc P _ HP HAC)
            _ _ _ EC HCstep) as HCz.
          pose proof (asep_pred_transport _ (asep_pred_ok_anc Q _ HQ HAP)
            _ _ _ EP HPstep) as HPz.
          apply StepA; split.
          * unfold G; left.
            apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; [exact (proj1 HCz)|exact (proj1 HPz)].
          * split.
            -- eapply asep_progress;
                 [exact Hok|exact (proj1 (proj2 HCz))|exact (proj1 (proj2 HPz))].
            -- intros u v HT.
               pose proof (asep_anc_live s Child P _ u v
                 Hok HCz (proj1 HAC) HT) as Hlive.
               destruct (asep_visible_forward_owner s u v
                 Hok HT Hlive)
                 as (s' & r & i & Hfront & Eu & Ev & Hmove & Er & Ef & Ewf).
               destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
               destruct i; cbn [other] in Ef, Ewf; rewrite Ev;
                 apply (proj2 (HAU u _ Eu _ _ eq_refl)).
               ++ destruct (ktrans_semiproper _ _ _ _ _ (symmetry EC) Hmove)
                    as (r' & Hr' & Er').
                  apply (proj2 (proj2 IHc) r' (as_local s' Child) Hr' s').
                  ** exact Hok'.
                  ** exact HI'.
                  ** etransitivity; [symmetry; exact Er'|exact Er].
                  ** reflexivity.
                  ** rewrite Ewf; eapply asep_pred_transport; [exact HAP|symmetry; exact Ef|].
                     apply StepA; exact HPz.
               ++ destruct (ktrans_semiproper _ _ _ _ _ (symmetry EP) Hmove)
                    as (r' & Hr' & Er').
                  apply (proj2 (proj2 IHp) r' (as_local s' Parent) Hr' s').
                  ** exact Hok'.
                  ** exact HI'.
                  ** etransitivity; [exact EC|symmetry; exact Ef].
                  ** rewrite Ewf; reflexivity.
                  ** etransitivity; [symmetry; exact Er'|exact Er].
                  ** reflexivity. }
      intros s Hok HI EC EW HPz.
      eapply Hparent;
        [exact HPz|exact Hok|exact HI|exact EC|exact EW|reflexivity|reflexivity]. }
  eapply Hmain;
    [exact HC0|exact Hok0|exact HI0|reflexivity|reflexivity|exact HP0].
Qed.

Theorem asep_auc_ret_compose (I : AsepState -> Prop) (P Q : AsepPred) (RC RP : AsepRet) t w :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_sat I (auc P (entails (SSig * unit) true (CRet RC)))
    (auc Q (entails (SSig * unit) true (CRet RP))) t w ->
  auc (asep_until_guard I P Q RC RP)
    (entails (SSig * unit) true (CRet (asep_ret I RC RP))) t w.
Proof.
  intros Hclosed HP HQ H.
  apply asep_sat_inv in H as (s & Et & -> & Hok & Hwf & HI & HC & HPar).
  apply (proj2 (asep_until_au_proper I P Q RC RP t _ Et _ _ eq_refl)).
  eapply asep_until_auc; eauto.
Qed.

(** Finite existential-until ranks count retained local raw transitions. *)
Fixpoint asep_euc_rank (P R : AsepPred) (n : nat) : AsepPred :=
  match n with
  | 0 => R
  | S k => enc P (asep_euc_rank P R k)
  end.

Lemma asep_euc_rank_ok P R n :
  asep_pred_ok P -> asep_pred_ok R -> asep_pred_ok (asep_euc_rank P R n).
Proof.
  intros HP HR; induction n; cbn; [exact HR|apply asep_pred_ok_enc; assumption].
Qed.

Lemma asep_euc_rank_exists P R t w :
  euc P R t w -> exists n, asep_euc_rank P R n t w.
Proof.
  revert t w; refine (euc_ind (fun t w => exists n, asep_euc_rank P R n t w) _ _).
  - intros t w HR; exists 0; exact HR.
  - intros t w (HP & u & v & HT & _ & n & Hn).
    exists (S n); split; [exact HP|]; exists u, v; auto.
Qed.

(** Focus release uses erased-silent owned actions without consuming a
    native return transition or changing either predecessor world. *)
Lemma asep_ret_release (s : AsepState) i R :
  asep_state_ok s ->
  entails (SSig * unit) true (CRet R)
    (owned_interp (project i (as_cfg s))) (as_local s i) ->
  exists s', asep_stutter s s' /\
    as_global s' = as_global s /\ (forall j, as_local s' j = as_local s j) /\
    owned_side_ready (other i) (as_cfg s').
Proof.
  intros Hok HR; pose proof (proj1 Hok) as He.
  destruct (tp_focus (oc_pool (as_cfg s))) as [j|] eqn:Hf.
  - destruct (side_eq_dec (Vector.nth (tp_tags (oc_pool (as_cfg s))) j) i) as [Hi|Hi].
    + destruct (asep_ret_local_frontier R _ _ HR) as (r & U & HT).
      destruct (asep_local_terminal_lift s i r U Hok (or_intror (ex_intro _ j (conj Hf Hi))) HT)
        as (s' & Hsil & Eg & El & _ & Hnone & _).
      exists s'; split; [exact Hsil|]; split; [exact Eg|]; split; [exact El|].
      left; exact Hnone.
    + exists s; split; [exact (asep_stutter_refl s He)|]; split; [reflexivity|];
        split; [intro k; reflexivity|].
      right; exists j; split; [exact Hf|].
      destruct i, (Vector.nth (tp_tags (oc_pool (as_cfg s))) j); cbn [other] in *; congruence.
  - exists s; split; [exact (asep_stutter_refl s He)|]; split; [reflexivity|];
      split; [intro k; reflexivity|].
    left; exact Hf.
Qed.

Lemma asep_until_eu_lift (I : AsepState -> Prop) (P Q : AsepPred) RC RP s i A R :
  asep_closed I -> asep_state_ok s -> I s ->
  asep_until_guard I P Q RC RP (owned_interp (as_cfg s)) (as_global s) ->
  owned_side_ready i (as_cfg s) -> asep_pred_ok R ->
  enc A R (owned_interp (project i (as_cfg s))) (as_local s i) ->
  (forall s', asep_state_ok s' -> I s' ->
    R (owned_interp (project i (as_cfg s'))) (as_local s' i) ->
    owned_interp (project (other i) (as_cfg s')) ~
      owned_interp (project (other i) (as_cfg s)) ->
    as_local s' (other i) = as_local s (other i) ->
    euc (asep_until_guard I P Q RC RP)
      (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
      (owned_interp (as_cfg s')) (as_global s')) ->
  euc (asep_until_guard I P Q RC RP)
    (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
    (owned_interp (as_cfg s)) (as_global s).
Proof.
  intros Hclosed Hok HI Hguard Hready HR Henc Hnext.
  destruct (asep_enc_ready s i A R Hok Hready HR Henc)
    as (s' & q & Hfront & Hq & Eq & Hpost & Ef & Ew).
  destruct (asep_closed_frontier I s s' Hclosed Hok HI Hfront) as [Hok' HI'].
  apply StepE; split; [exact Hguard|].
  exists q, (as_global s'); split; [exact Hq|].
  apply (proj2 (asep_until_eu_proper I P Q RC RP q _ Eq _ _ eq_refl)).
  apply Hnext; assumption.
Qed.

Lemma asep_until_euc_rank (I : AsepState -> Prop) (P Q : AsepPred) RC RP :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  forall r s v, asep_state_ok v -> I v ->
    asep_euc_rank P (entails (SSig * unit) true (CRet RC)) r
      (owned_interp (project Child (as_cfg v))) (as_local v Child) ->
    asep_euc_rank Q (entails (SSig * unit) true (CRet RP)) s
      (owned_interp (project Parent (as_cfg v))) (as_local v Parent) ->
    euc (asep_until_guard I P Q RC RP)
      (entails (SSig * unit) true (CRet (asep_ret I RC RP)))
      (owned_interp (as_cfg v)) (as_global v).
Proof.
  intros Hclosed HP HQ.
  pose proof (asep_pred_ok_entails (b := true) (CRet RC)) as HRC.
  pose proof (asep_pred_ok_entails (b := true) (CRet RP)) as HRP.
  induction r as [|r IHr]; induction s as [|s IHs]; intros v Hok HI HC HPz.
  - apply MatchE; eapply asep_ret_compose; [exact Hclosed|].
    apply asep_sat_intro; apply asep_at_intro; assumption.
  - pose proof (proj1 Hok) as He.
    destruct (asep_ret_release v Child RC Hok HC)
      as (mid & Hsil & Eglobal & Elocal & Hready).
    destruct (asep_closed_silent I v mid Hclosed Hok HI Hsil) as [Hokm HIm].
    pose proof (asep_stutter_global _ _ Hsil) as Eg.
    assert (HCk : entails (SSig * unit) true (CRet RC)
      (owned_interp (project Child (as_cfg mid))) (as_local mid Child)).
    { rewrite (Elocal Child); eapply asep_pred_transport;
        [exact HRC|exact (asep_stutter_local _ _ Child Hsil)|exact HC]. }
    assert (HPk : asep_euc_rank Q (entails (SSig * unit) true (CRet RP)) (S s)
      (owned_interp (project Parent (as_cfg mid))) (as_local mid Parent)).
    { rewrite (Elocal Parent); eapply asep_pred_transport;
        [apply asep_euc_rank_ok; assumption|exact (asep_stutter_local _ _ Parent Hsil)|exact HPz]. }
    rewrite <- Eglobal.
    apply (proj2 (asep_until_eu_proper I P Q RC RP _ _ Eg _ _ eq_refl)).
    eapply (asep_until_eu_lift I P Q RC RP mid Parent Q
      (asep_euc_rank Q (entails (SSig * unit) true (CRet RP)) s)).
    + exact Hclosed.
    + exact Hokm.
    + exact HIm.
    + right; left; apply asep_sat_intro; apply asep_at_intro; [exact Hokm|exact HIm| |]; [exact HCk|exact (proj1 HPk)].
    + exact Hready.
    + apply asep_euc_rank_ok; assumption.
    + exact HPk.
    + intros v' Hok' HI' Hpost Ef Ew; cbn [other] in Ef, Ew.
      apply IHs; [exact Hok'|exact HI'| |exact Hpost].
      cbn; rewrite Ew; eapply asep_pred_transport;
        [exact HRC|symmetry; exact Ef|exact HCk].
  - pose proof (proj1 Hok) as He.
    destruct (asep_ret_release v Parent RP Hok HPz)
      as (mid & Hsil & Eglobal & Elocal & Hready).
    destruct (asep_closed_silent I v mid Hclosed Hok HI Hsil) as [Hokm HIm].
    pose proof (asep_stutter_global _ _ Hsil) as Eg.
    assert (HCk : asep_euc_rank P (entails (SSig * unit) true (CRet RC)) (S r)
      (owned_interp (project Child (as_cfg mid))) (as_local mid Child)).
    { rewrite (Elocal Child); eapply asep_pred_transport;
        [apply asep_euc_rank_ok; assumption|exact (asep_stutter_local _ _ Child Hsil)|exact HC]. }
    assert (HPk : entails (SSig * unit) true (CRet RP)
      (owned_interp (project Parent (as_cfg mid))) (as_local mid Parent)).
    { rewrite (Elocal Parent); eapply asep_pred_transport;
        [exact HRP|exact (asep_stutter_local _ _ Parent Hsil)|exact HPz]. }
    rewrite <- Eglobal.
    apply (proj2 (asep_until_eu_proper I P Q RC RP _ _ Eg _ _ eq_refl)).
    eapply (asep_until_eu_lift I P Q RC RP mid Child P
      (asep_euc_rank P (entails (SSig * unit) true (CRet RC)) r)).
    + exact Hclosed.
    + exact Hokm.
    + exact HIm.
    + right; right; apply asep_sat_intro; apply asep_at_intro; [exact Hokm|exact HIm| |]; [exact (proj1 HCk)|exact HPk].
    + exact Hready.
    + apply asep_euc_rank_ok; assumption.
    + exact HCk.
    + intros v' Hok' HI' Hpost Ef Ew; cbn [other] in Ef, Ew.
      apply (IHr 0); [exact Hok'|exact HI'|exact Hpost|].
      cbn; rewrite Ew; eapply asep_pred_transport;
        [exact HRP|symmetry; exact Ef|exact HPk].
  - assert (Hready : exists i, owned_side_ready i (as_cfg v)).
    { destruct (tp_focus (oc_pool (as_cfg v))) as [j|] eqn:Hf.
      - exists (Vector.nth (tp_tags (oc_pool (as_cfg v))) j); right; exists j; auto.
      - exists Child; left; exact Hf. }
    destruct Hready as ([|] & Hready).
    + eapply (asep_until_eu_lift I P Q RC RP v Child P
        (asep_euc_rank P (entails (SSig * unit) true (CRet RC)) r)).
      * exact Hclosed.
      * exact Hok.
      * exact HI.
      * left; apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; [exact (proj1 HC)|exact (proj1 HPz)].
      * exact Hready.
      * apply asep_euc_rank_ok; assumption.
      * exact HC.
      * intros v' Hok' HI' Hpost Ef Ew; cbn [other] in Ef, Ew.
        apply (IHr (S s)); [exact Hok'|exact HI'|exact Hpost|].
        rewrite Ew; eapply asep_pred_transport;
          [apply asep_euc_rank_ok; assumption|symmetry; exact Ef|exact HPz].
    + eapply (asep_until_eu_lift I P Q RC RP v Parent Q
        (asep_euc_rank Q (entails (SSig * unit) true (CRet RP)) s)).
      * exact Hclosed.
      * exact Hok.
      * exact HI.
      * left; apply asep_sat_intro; apply asep_at_intro; [exact Hok|exact HI| |]; [exact (proj1 HC)|exact (proj1 HPz)].
      * exact Hready.
      * apply asep_euc_rank_ok; assumption.
      * exact HPz.
      * intros v' Hok' HI' Hpost Ef Ew; cbn [other] in Ef, Ew.
        apply IHs; [exact Hok'|exact HI'| |exact Hpost].
        rewrite Ew; eapply asep_pred_transport;
          [apply asep_euc_rank_ok; assumption|symmetry; exact Ef|exact HC].
Qed.

Theorem asep_euc_ret_compose (I : AsepState -> Prop) (P Q : AsepPred) RC RP t w :
  asep_closed I -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_sat I (euc P (entails (SSig * unit) true (CRet RC)))
    (euc Q (entails (SSig * unit) true (CRet RP))) t w ->
  euc (asep_until_guard I P Q RC RP)
    (entails (SSig * unit) true (CRet (asep_ret I RC RP))) t w.
Proof.
  intros Hclosed HP HQ H.
  apply asep_sat_inv in H as (v & Et & -> & Hok & Hwf & HI & HC & HPar).
  destruct (asep_euc_rank_exists _ _ _ _ HC) as (r & Hr).
  destruct (asep_euc_rank_exists _ _ _ _ HPar) as (s & Hs).
  apply (proj2 (asep_until_eu_proper I P Q RC RP t _ Et _ _ eq_refl)).
  exact (asep_until_euc_rank I P Q RC RP Hclosed HP HQ r s v Hok HI Hr Hs).
Qed.

Corollary asep_af_ret_compose (I : AsepState -> Prop) (RC RP : AsepRet) t w :
  asep_closed I ->
  asep_sat I
    (entails (SSig * unit) true (Cu Q_A (CNow (fun _ => True)) (CRet RC)))
    (entails (SSig * unit) true (Cu Q_A (CNow (fun _ => True)) (CRet RP))) t w ->
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (CRet (asep_ret I RC RP))) t w.
Proof.
  intros Hclosed H; apply ticl_au.
  pose proof (asep_auc_ret_compose I
    (entails (SSig * unit) false (CNow (fun _ => True)))
    (entails (SSig * unit) false (CNow (fun _ => True))) RC RP t w Hclosed
    (asep_pred_ok_entails (b := false) _) (asep_pred_ok_entails (b := false) _) H) as HU.
  eapply auc_mono_l; [|exact HU].
  intros u v HG; apply ticl_now; split; [constructor|eapply asep_until_guard_live; exact HG].
Qed.

Corollary asep_ef_ret_compose (I : AsepState -> Prop) (RC RP : AsepRet) t w :
  asep_closed I ->
  asep_sat I
    (entails (SSig * unit) true (Cu Q_E (CNow (fun _ => True)) (CRet RC)))
    (entails (SSig * unit) true (Cu Q_E (CNow (fun _ => True)) (CRet RP))) t w ->
  entails (SSig * unit) true
    (Cu Q_E (CNow (fun _ => True)) (CRet (asep_ret I RC RP))) t w.
Proof.
  intros Hclosed H; apply ticl_eu.
  pose proof (asep_euc_ret_compose I
    (entails (SSig * unit) false (CNow (fun _ => True)))
    (entails (SSig * unit) false (CNow (fun _ => True))) RC RP t w Hclosed
    (asep_pred_ok_entails (b := false) _) (asep_pred_ok_entails (b := false) _) H) as HU.
  eapply euc_mono_l; [|exact HU].
  intros u v HG; apply ticl_now; split; [constructor|eapply asep_until_guard_live; exact HG].
Qed.

(** * Projecting global judgments onto one lineage

    A global judgment about the shared runner gives a judgment about one
    lineage's runner when each global predicate entails its local counterpart
    on reachable states.  Foreign moves leave the lineage's runner and world
    unchanged; own moves are its raw transitions. *)

Definition asep_entails (I : AsepState -> Prop) (i : side) (G P : AsepPred) : Prop :=
  forall s, asep_state_ok s -> I s ->
    G (owned_interp (as_cfg s)) (as_global s) ->
    P (owned_interp (project i (as_cfg s))) (as_local s i).

(** Liveness of the shared runner gives liveness of every lineage's runner. *)
Lemma asep_entails_live (I : AsepState -> Prop) (i : side) :
  asep_entails I i (entails (SSig * unit) false (CNow (fun _ => True)))
    (entails (SSig * unit) false (CNow (fun _ => True))).
Proof. intros s Hok _ _; apply ticl_now; split; [constructor|exact (proj2 (proj2 Hok) i)]. Qed.

(** Lineage [i] is ready and has a live raw transition. *)
Definition asep_enabled (i : side) (s : AsepState) : Prop :=
  owned_side_ready i (as_cfg s) /\
  exists u v, ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u v /\ not_done v.

(** Whenever the shared runner is live, lineage [i] becomes enabled after a
    stutter, or the other lineage moves and decreases [rank]. *)
Definition asep_release (i : side) (I : AsepState -> Prop) (rank : AsepState -> nat) : Prop :=
  forall s, asep_state_ok s -> I s ->
    (exists u v, ktrans (owned_interp (as_cfg s)) (as_global s) u v /\ not_done v) ->
    (exists s', asep_stutter s s' /\ asep_enabled i s') \/
    (exists s', asep_move (other i) s s' /\ rank s' < rank s).

Local Lemma side_other_cases i j : j <> i -> i = other j.
Proof. destruct i, j; cbn; congruence. Qed.

Local Lemma side_other_other i : other (other i) = i.
Proof. destruct i; reflexivity. Qed.

Local Lemma asep_world_dec (w : AsepWorld) : not_done w \/ ~ not_done w.
Proof.
  destruct w; [left; constructor|left; constructor|right; intro H; inversion H|
    right; intro H; inversion H].
Qed.

(** An empty pool has no live transition. *)
Lemma asep_empty_no_live c w u v :
  erasable c -> tp_size (oc_pool c) = 0 -> ktrans (owned_interp c) w u v -> ~ not_done v.
Proof.
  intros He Hz HT Hv.
  destruct (ktrans_step_label _ _ _ _ HT Hv) as (o & Ho & _).
  destruct (sbisim_trans_l _ _ _ _ (owned_interp_terminal c He Hz) Ho) as (r & Hr & _).
  apply trans_ret_inv in Hr as [_ Hl]; exact (step_label_not_val _ _ Hl).
Qed.

(** A ready lineage with one live transition has only live transitions. *)
Lemma asep_local_live_exclusive (s : AsepState) i :
  asep_state_ok s -> owned_side_ready i (as_cfg s) ->
  (exists u v, ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u v /\ not_done v) ->
  forall u v, ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u v -> not_done v.
Proof.
  intros Hok Hr (u0 & v0 & H0 & Hv0) u v HT.
  destruct (asep_world_dec v) as [Hv|Hdead]; [exact Hv|exfalso].
  destruct (ktrans_dead _ _ _ _ HT Hdead) as (x & Hx & _).
  destruct (asep_local_terminal_lift s i x u Hok Hr Hx) as (s' & Hst & _ & _ & Hz & _).
  pose proof (proj1 (asep_state_ok_stutter _ _ Hok Hst)) as He'.
  destruct (ktrans_semiproper _ _ _ _ _ (asep_stutter_local _ _ i Hst) H0) as (u1 & H1 & _).
  exact (asep_empty_no_live _ _ _ _ (erasable_project i _ He') Hz H1 Hv0).
Qed.

Theorem asep_auc_project (I : AsepState -> Prop) (i : side) G1 G2 P Q s :
  asep_closed I -> asep_pred_ok G1 -> asep_pred_ok G2 -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_entails I i G1 P -> asep_entails I i G2 Q ->
  asep_state_ok s -> I s ->
  auc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  auc P Q (owned_interp (project i (as_cfg s))) (as_local s i).
Proof.
  intros HI HG1 HG2 HP HQ E1 E2 Hok0 HI0 H.
  pose proof (asep_pred_ok_auc P Q HP HQ) as HA.
  enough (Hmain : forall t w, auc G1 G2 t w -> forall s, asep_state_ok s -> I s ->
    t ~ owned_interp (as_cfg s) -> w = as_global s ->
    auc P Q (owned_interp (project i (as_cfg s))) (as_local s i))
    by exact (Hmain _ _ H s Hok0 HI0 (reflexivity _) eq_refl).
  clear s Hok0 HI0 H.
  refine (auc_ind (fun t w => _) _ _).
  - intros t w H2 s Hok Hs Et ->.
    apply MatchA, (E2 s Hok Hs), (asep_pred_transport _ HG2 _ _ _ Et H2).
  - intros t w Hstep (H1 & (t' & w' & HT) & Hnext) s Hok Hs Et ->.
    destruct (ktrans_semiproper _ _ _ _ _ Et HT) as (t'' & HT'' & Et').
    pose proof (asep_auc_live _ _ HG1 HG2 _ _ (proj2 (proj2 Hstep) _ _ HT)) as Hlive.
    destruct (asep_visible_forward_ready s t'' w' Hok HT'' Hlive)
      as (d & s' & i0 & Hst & Hr & Hm & Et'' & Ew).
    destruct (asep_closed_silent I s d HI Hok Hs Hst) as [Hokd HId].
    destruct (asep_closed_frontier I d s' HI Hokd HId (ex_intro _ i0 Hm)) as [Hok' HI'].
    pose proof (Hnext t' w' HT s' Hok' HI'
      ltac:(etransitivity; [exact Et'|exact Et'']) Ew) as IH'.
    rewrite <- (proj2 (proj2 Hst) i).
    apply (asep_pred_transport _ HA _ _ _ (symmetry (asep_stutter_local _ _ i Hst))).
    destruct (side_eq_dec i0 i) as [<-|Hne].
    + apply StepA; split; [|split].
      * apply (E1 d Hokd HId); rewrite (proj1 (proj2 Hst)).
        apply (asep_pred_transport _ HG1 t); [|exact H1].
        etransitivity; [exact Et|exact (asep_stutter_global _ _ Hst)].
      * destruct (asep_move_local _ _ i0 Hokd Hm) as (u & Hu & _).
        exists u, (as_local s' i0); exact Hu.
      * intros u v Hu.
        destruct (asep_move_local _ _ i0 Hokd Hm) as (u0 & Hu0 & _).
        pose proof (asep_local_live_exclusive d i0 Hokd Hr
          (ex_intro _ u0 (ex_intro _ (as_local s' i0) (conj Hu0 (proj2 (proj2 Hok') i0))))
          u v Hu) as Hv.
        destruct (asep_local_lift d i0 u v Hokd Hr Hu Hv)
          as (s'' & t3 & w3 & Hfr & _ & Ht3 & Et3 & Eu & Ew3 & Ev & _).
        destruct (asep_closed_frontier I d s'' HI Hokd HId Hfr) as [Hok'' HI''].
        assert (Etd : owned_interp (as_cfg d) ~ t).
        { symmetry; etransitivity; [exact Et|exact (asep_stutter_global _ _ Hst)]. }
        destruct (ktrans_semiproper _ _ _ _ _ Etd Ht3) as (t4 & Ht4 & Et4).
        rewrite (proj1 (proj2 Hst)) in Ht4.
        rewrite Ev; apply (asep_pred_transport _ HA _ _ _ (symmetry Eu)).
        apply (Hnext t4 w3 Ht4 s'' Hok'' HI''); [|exact Ew3].
        etransitivity; [symmetry; exact Et4|exact Et3].
    + pose proof (side_other_cases i i0 Hne) as Hi; subst i.
      destruct (asep_move_foreign _ _ i0 Hm) as [Ef Ew'].
      rewrite <- Ew'; apply (asep_pred_transport _ HA _ _ _ (symmetry Ef)); exact IH'.
Qed.

Theorem asep_euc_project (I : AsepState -> Prop) (i : side) G1 G2 P Q s :
  asep_closed I -> asep_pred_ok G1 -> asep_pred_ok G2 -> asep_pred_ok P -> asep_pred_ok Q ->
  asep_entails I i G1 P -> asep_entails I i G2 Q ->
  asep_state_ok s -> I s ->
  euc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  euc P Q (owned_interp (project i (as_cfg s))) (as_local s i).
Proof.
  intros HI HG1 HG2 HP HQ E1 E2 Hok0 HI0 H.
  pose proof (asep_pred_ok_euc P Q HP HQ) as HE.
  enough (Hmain : forall t w, euc G1 G2 t w -> forall s, asep_state_ok s -> I s ->
    t ~ owned_interp (as_cfg s) -> w = as_global s ->
    euc P Q (owned_interp (project i (as_cfg s))) (as_local s i))
    by exact (Hmain _ _ H s Hok0 HI0 (reflexivity _) eq_refl).
  clear s Hok0 HI0 H.
  refine (euc_ind (fun t w => _) _ _).
  - intros t w H2 s Hok Hs Et ->.
    apply MatchE, (E2 s Hok Hs), (asep_pred_transport _ HG2 _ _ _ Et H2).
  - intros t w (H1 & t' & w' & HT & Hsucc & IH) s Hok Hs Et ->.
    destruct (ktrans_semiproper _ _ _ _ _ Et HT) as (t'' & HT'' & Et').
    pose proof (asep_euc_live _ _ HG1 HG2 _ _ Hsucc) as Hlive.
    destruct (asep_visible_forward_owner s t'' w' Hok HT'' Hlive)
      as (s' & u & i0 & Hfr & Et'' & Ew & Hu & Eu & Ef & Ewf).
    destruct (asep_closed_frontier I s s' HI Hok Hs Hfr) as [Hok' HI'].
    pose proof (IH s' Hok' HI' ltac:(etransitivity; [exact Et'|exact Et'']) Ew) as IH'.
    destruct (side_eq_dec i0 i) as [<-|Hne].
    + apply StepE; split.
      * apply (E1 s Hok Hs), (asep_pred_transport _ HG1 _ _ _ Et H1).
      * exists u, (as_local s' i0); split; [exact Hu|].
        exact (asep_pred_transport _ HE _ _ _ (symmetry Eu) IH').
    + pose proof (side_other_cases i i0 Hne) as Hi; subst i.
      rewrite <- Ewf; exact (asep_pred_transport _ HE _ _ _ Ef IH').
Qed.

(** [Q] depends on the world only: a lineage whose pool is unfocused while
    the other lineage runs keeps its world across its silent selections. *)
Theorem asep_anc_project (I : AsepState -> Prop) (i : side) G1 G2 P Q s :
  asep_closed I -> asep_pred_ok G2 -> asep_pred_ok Q ->
  asep_entails I i G1 P -> asep_entails I i G2 Q ->
  (forall t u w, Q t w -> Q u w) ->
  asep_state_ok s -> I s ->
  (exists u v, ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u v /\ not_done v) ->
  anc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  anc P Q (owned_interp (project i (as_cfg s))) (as_local s i).
Proof.
  intros HI HG2 HQ E1 E2 HQw Hok Hs Hlive (H1 & Hcan & Hnext).
  split; [exact (E1 s Hok Hs H1)|split].
  { destruct Hlive as (u0 & v0 & H0 & _); exists u0, v0; exact H0. }
  intros u v Hu.
  assert (Hready : owned_side_ready i (as_cfg s) -> Q u v).
  { intro Hr.
    pose proof (asep_local_live_exclusive s i Hok Hr Hlive u v Hu) as Hv.
    destruct (asep_local_lift s i u v Hok Hr Hu Hv)
      as (s' & t' & w' & Hfr & _ & Ht' & Et' & Eu & Ew & Ev & _).
    destruct (asep_closed_frontier I s s' HI Hok Hs Hfr) as [Hok' HI'].
    rewrite Ev; apply (asep_pred_transport _ HQ _ _ _ (symmetry Eu)).
    apply (E2 s' Hok' HI'); rewrite <- Ew.
    exact (asep_pred_transport _ HG2 _ _ _ Et' (Hnext t' w' Ht')). }
  destruct (tp_focus (oc_pool (as_cfg s))) as [j|] eqn:Hf; [|exact (Hready (or_introl Hf))].
  destruct (side_eq_dec (Vector.nth (tp_tags (oc_pool (as_cfg s))) j) i) as [Hj|Hj];
    [exact (Hready (or_intror (ex_intro _ j (conj Hf Hj))))|].
  assert (Hlf : tp_focus (oc_pool (project i (as_cfg s))) = None)
    by exact (project_focus_foreign i (oc_pool (as_cfg s)) j Hf Hj).
  assert (Hln : 0 < tp_size (oc_pool (project i (as_cfg s)))).
  { destruct (Nat.eq_dec (tp_size (oc_pool (project i (as_cfg s)))) 0) as [Hz|Hz]; [exfalso|lia].
    destruct Hlive as (u0 & v0 & H0 & Hv0).
    exact (asep_empty_no_live _ _ _ _ (erasable_project i _ (proj1 Hok)) Hz H0 Hv0). }
  assert (Hstay : forall u' v',
    ktrans (owned_interp (project i (as_cfg s))) (as_local s i) u' v' -> v' = as_local s i).
  { intros u' v' Hu'.
    destruct (asep_world_dec v') as [Hv|Hv].
    - destruct (ktrans_step_label _ _ _ _ Hu' Hv) as (o & Ho & ->).
      pose proof (owned_unfocused_tau _ _ _ Hlf Hln Ho) as Hl.
      destruct o; [discriminate Hl|reflexivity].
    - destruct (ktrans_dead _ _ _ _ Hu' Hv) as (x & Hx & _).
      pose proof (owned_unfocused_tau _ _ _ Hlf Hln Hx) as Hl; discriminate Hl. }
  destruct Hcan as (t1 & w1 & Ht1).
  pose proof (proj1 HG2 _ _ (Hnext t1 w1 Ht1)) as Hlive1.
  destruct (asep_visible_forward_owner s t1 w1 Hok Ht1 Hlive1)
    as (s' & r & i0 & Hfr & Et1 & Ew1 & Hr & _ & _ & Ewf).
  destruct (asep_closed_frontier I s s' HI Hok Hs Hfr) as [Hok' HI'].
  assert (HQ' : Q (owned_interp (project i (as_cfg s'))) (as_local s' i)).
  { apply (E2 s' Hok' HI'); rewrite <- Ew1.
    exact (asep_pred_transport _ HG2 _ _ _ Et1 (Hnext t1 w1 Ht1)). }
  assert (Hw' : as_local s' i = as_local s i).
  { destruct (side_eq_dec i0 i) as [<-|Hne]; [exact (Hstay _ _ Hr)|].
    rewrite (side_other_cases i i0 Hne); exact Ewf. }
  rewrite (Hstay u v Hu); rewrite Hw' in HQ'; exact (HQw _ _ _ HQ').
Qed.

(** Reach an enabled state of lineage [i] without changing its runner or world. *)
Lemma asep_release_descent (I : AsepState -> Prop) (i : side) (rank : AsepState -> nat) G0 :
  asep_closed I -> asep_pred_ok G0 -> asep_release i I rank ->
  forall s, asep_state_ok s -> I s -> agc G0 (owned_interp (as_cfg s)) (as_global s) ->
  exists d, asep_state_ok d /\ I d /\ agc G0 (owned_interp (as_cfg d)) (as_global d) /\
    asep_enabled i d /\
    owned_interp (project i (as_cfg s)) ~ owned_interp (project i (as_cfg d)) /\
    as_local d i = as_local s i.
Proof.
  intros HI HG0 Hrel.
  pose proof (asep_pred_ok_agc G0 HG0) as HA.
  enough (H : forall k s, rank s < k -> asep_state_ok s -> I s ->
    agc G0 (owned_interp (as_cfg s)) (as_global s) ->
    exists d, asep_state_ok d /\ I d /\ agc G0 (owned_interp (as_cfg d)) (as_global d) /\
      asep_enabled i d /\
      owned_interp (project i (as_cfg s)) ~ owned_interp (project i (as_cfg d)) /\
      as_local d i = as_local s i)
    by (intro s; exact (H (S (rank s)) s (Nat.lt_succ_diag_r _))).
  induction k as [|k IH]; intros s Hk Hok Hs Hg; [lia|].
  pose proof Hg as Hstep; step in Hstep; destruct Hstep as (_ & (t1 & w1 & Ht1) & Hnext).
  assert (Hlive : exists u v, ktrans (owned_interp (as_cfg s)) (as_global s) u v /\ not_done v)
    by (exists t1, w1; split; [exact Ht1|exact (proj1 HA _ _ (Hnext t1 w1 Ht1))]).
  destruct (Hrel s Hok Hs Hlive) as [(s' & Hst & Hen)|(s' & Hm & Hlt)].
  - destruct (asep_closed_silent I s s' HI Hok Hs Hst) as [Hok' HI'].
    exists s'; split; [exact Hok'|split; [exact HI'|split; [|split; [exact Hen|split]]]].
    + rewrite (proj1 (proj2 Hst)).
      exact (asep_pred_transport _ HA _ _ _ (asep_stutter_global _ _ Hst) Hg).
    + exact (asep_stutter_local _ _ i Hst).
    + exact (proj2 (proj2 Hst) i).
  - destruct (asep_closed_frontier I s s' HI Hok Hs (ex_intro _ (other i) Hm)) as [Hok' HI'].
    destruct (asep_move_global _ _ _ Hok Hm) as (u & Hu & Eu).
    pose proof (asep_pred_transport _ HA _ _ _ Eu (Hnext u _ Hu)) as Hg'.
    destruct (IH s' ltac:(lia) Hok' HI' Hg') as (d & Hokd & Hd & Hgd & Hen & El & Ew).
    destruct (asep_move_foreign _ _ (other i) Hm) as [Ef Ewf].
    rewrite side_other_other in Ef, Ewf.
    exists d; split; [exact Hokd|split; [exact Hd|split; [exact Hgd|split; [exact Hen|split]]]].
    + etransitivity; [exact Ef|exact El].
    + rewrite Ew; exact Ewf.
Qed.

Theorem asep_agc_project (I : AsepState -> Prop) (i : side) (rank : AsepState -> nat) G0 P s :
  asep_closed I -> asep_pred_ok G0 -> asep_pred_ok P ->
  asep_entails I i G0 P -> asep_release i I rank ->
  asep_state_ok s -> I s ->
  agc G0 (owned_interp (as_cfg s)) (as_global s) ->
  agc P (owned_interp (project i (as_cfg s))) (as_local s i).
Proof.
  intros HI HG0 HP E0 Hrel Hok0 Hs0 Hg0.
  pose proof (asep_pred_ok_agc G0 HG0) as HA.
  enough (H : forall t w, (exists s, asep_state_ok s /\ I s /\
      agc G0 (owned_interp (as_cfg s)) (as_global s) /\
      t ~ owned_interp (project i (as_cfg s)) /\ w = as_local s i) -> agc P t w)
    by (apply H; exists s; split; [exact Hok0|split; [exact Hs0|split; [exact Hg0|]]];
        split; reflexivity).
  clear s Hok0 Hs0 Hg0.
  coinduction R CIH; intros t w (s & Hok & Hs & Hg & Et & ->).
  destruct (asep_release_descent I i rank G0 HI HG0 Hrel s Hok Hs Hg)
    as (d & Hokd & Hd & Hgd & (Hr & Hen) & El & Ew).
  pose proof Hgd as Hstep; step in Hstep; destruct Hstep as (H0 & _ & Hnext).
  assert (Etd : t ~ owned_interp (project i (as_cfg d))) by (etransitivity; [exact Et|exact El]).
  rewrite <- Ew; split; [|split].
  - exact (asep_pred_transport _ HP _ _ _ (symmetry Etd) (E0 d Hokd Hd H0)).
  - destruct Hen as (u & v & Hu & _).
    destruct (ktrans_semiproper _ _ _ _ _ (symmetry Etd) Hu) as (u' & Hu' & _).
    exists u', v; exact Hu'.
  - intros u v Hu.
    destruct (ktrans_semiproper _ _ _ _ _ Etd Hu) as (u' & Hu' & Eu).
    pose proof (asep_local_live_exclusive d i Hokd Hr Hen u' v Hu') as Hv.
    destruct (asep_local_lift d i u' v Hokd Hr Hu' Hv)
      as (s' & t3 & w3 & Hfr & _ & Ht3 & Et3 & Eu' & Ew3 & Ev & _).
    destruct (asep_closed_frontier I d s' HI Hokd Hd Hfr) as [Hok' HI'].
    apply CIH; exists s'; split; [exact Hok'|split; [exact HI'|split]].
    + rewrite <- Ew3; exact (asep_pred_transport _ HA _ _ _ Et3 (Hnext t3 w3 Ht3)).
    + split; [etransitivity; [exact Eu|exact Eu']|exact Ev].
Qed.

(** A run that selects lineage [i] infinitely often and keeps [P] on its
    runner is an [EG P] witness for that runner. *)
Theorem asep_egc_project (i : side) (P : AsepPred) (s0 : AsepState)
    (e : Execution AsepState (option side) unit) :
  asep_pred_ok P -> execution_valid asep_run_step (eq s0) e ->
  (forall n, asep_state_ok (states e n)) ->
  (forall n, P (owned_interp (project i (as_cfg (states e n)))) (as_local (states e n) i)) ->
  infinitely (fun n => selected e n = Some i) ->
  egc P (owned_interp (project i (as_cfg s0))) (as_local s0 i).
Proof.
  intros HP [H0 Hrun] Hok HPn Hinf; rewrite H0.
  unshelve eapply (egc_of_sequence
    (fun n => owned_interp (project i (as_cfg (states e n))))
    (fun n => as_local (states e n) i)
    (fun n => selected e n = Some i) P _ _ _ _ _ _ 0).
  - intro n; cbn beta; destruct (selected e n) as [j|]; [destruct (side_eq_dec j i) as [->|Hj]|];
      [left; reflexivity|right; congruence|right; discriminate].
  - exact Hinf.
  - exact HPn.
  - exact (proj2 HP).
  - intros n Hn; pose proof (Hrun n) as Hs; cbn beta in Hn; revert Hn Hs.
    destruct (selected e n) as [j|]; intros Hn Hs; cbn [asep_run_step] in Hs.
    + assert (Hj : i = other j) by (destruct i, j; cbn; congruence).
      subst i; exact (asep_move_foreign _ _ j Hs).
    + split; [exact (asep_stutter_local _ _ i Hs)|apply (proj2 (proj2 Hs))].
  - intros n Hv; pose proof (Hrun n) as Hs; cbn beta in Hv; rewrite Hv in Hs.
    exact (asep_move_local _ _ i (Hok n) Hs).
Qed.

(** A returning shared runner returns on each lineage, at the shared final state. *)
Theorem asep_ret_split (I : AsepState -> Prop) (R RC RP : AsepRet) (s : AsepState) :
  asep_closed I ->
  (forall s', asep_state_ok s' -> I s' -> tp_size (oc_pool (as_cfg s')) = 0 ->
     R (joined_state (as_cfg s'), tt) (as_global s') ->
     RC (local_state Child (as_cfg s'), tt) (as_local s' Child) /\
     RP (local_state Parent (as_cfg s'), tt) (as_local s' Parent)) ->
  asep_state_ok s -> I s ->
  entails (SSig * unit) true (CRet R) (owned_interp (as_cfg s)) (as_global s) ->
  entails (SSig * unit) true (CRet RC) (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  entails (SSig * unit) true (CRet RP) (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros HI Hfin Hok Hs HR.
  destruct (asep_ret_local_frontier R _ _ HR) as (r & u & Hu).
  destruct (owned_trans_forward _ _ _ (proj1 Hok) Hu)
    as [(d & i & og & ol & c' & _ & _ & _ & Hl & _)|(d & Hst & Hz & _ & _)];
    [exfalso; exact (step_label_not_val _ _ (eq_sym Hl))|].
  pose proof (asep_stutter_restate s d Hst) as Hst'.
  destruct (asep_closed_silent I s _ HI Hok Hs Hst') as [Hok' HI'].
  pose proof (proj1 Hok') as Hed; cbn [as_cfg asep_restate] in Hed.
  assert (HRd : R (joined_state d, tt) (as_global s)).
  { apply (asep_ret_empty d R (as_global s) Hed Hz).
    exact (asep_pred_transport _ (asep_pred_ok_entails _) _ _ _
      (asep_stutter_global _ _ Hst') HR). }
  destruct (Hfin _ Hok' HI' Hz HRd) as [HC HP]; cbn [as_cfg as_local asep_restate] in HC, HP.
  assert (Hloc : forall j (Rj : AsepRet), Rj (local_state j d, tt) (as_local s j) ->
    entails (SSig * unit) true (CRet Rj) (owned_interp (project j (as_cfg s))) (as_local s j)).
  { intros j Rj Hj.
    apply (asep_pred_transport _ (asep_pred_ok_entails _)
      (Ret (joined_state (project j d), tt) : AsepTree)).
    - symmetry; etransitivity; [exact (asep_stutter_local _ _ j Hst')|].
      exact (owned_interp_terminal _ (erasable_project j d Hed) (project_size_terminal j d Hz)).
    - rewrite owned_joined_state_project; apply ret_ret; [exact (proj2 (proj2 Hok) j)|exact Hj]. }
  split; [exact (Hloc Child RC HC)|exact (Hloc Parent RP HP)].
Qed.

Corollary asep_auc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP s :
  asep_closed I -> asep_pred_ok G1 -> asep_pred_ok G2 ->
  asep_pred_ok PC -> asep_pred_ok QC -> asep_pred_ok PP -> asep_pred_ok QP ->
  asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
  asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
  asep_state_ok s -> I s ->
  auc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  auc PC QC (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  auc PP QP (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros HI HG1 HG2 HPC HQC HPP HQP E1C E2C E1P E2P Hok Hs H; split;
    [exact (asep_auc_project I Child G1 G2 PC QC s HI HG1 HG2 HPC HQC E1C E2C Hok Hs H)
    |exact (asep_auc_project I Parent G1 G2 PP QP s HI HG1 HG2 HPP HQP E1P E2P Hok Hs H)].
Qed.

Corollary asep_euc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP s :
  asep_closed I -> asep_pred_ok G1 -> asep_pred_ok G2 ->
  asep_pred_ok PC -> asep_pred_ok QC -> asep_pred_ok PP -> asep_pred_ok QP ->
  asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
  asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
  asep_state_ok s -> I s ->
  euc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  euc PC QC (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  euc PP QP (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros HI HG1 HG2 HPC HQC HPP HQP E1C E2C E1P E2P Hok Hs H; split;
    [exact (asep_euc_project I Child G1 G2 PC QC s HI HG1 HG2 HPC HQC E1C E2C Hok Hs H)
    |exact (asep_euc_project I Parent G1 G2 PP QP s HI HG1 HG2 HPP HQP E1P E2P Hok Hs H)].
Qed.

Corollary asep_anc_split (I : AsepState -> Prop) G1 G2 PC QC PP QP s :
  asep_closed I -> asep_pred_ok G2 -> asep_pred_ok QC -> asep_pred_ok QP ->
  asep_entails I Child G1 PC -> asep_entails I Child G2 QC ->
  asep_entails I Parent G1 PP -> asep_entails I Parent G2 QP ->
  (forall t u w, QC t w -> QC u w) -> (forall t u w, QP t w -> QP u w) ->
  asep_state_ok s -> I s ->
  (exists u v, ktrans (owned_interp (project Child (as_cfg s))) (as_local s Child) u v /\
     not_done v) ->
  (exists u v, ktrans (owned_interp (project Parent (as_cfg s))) (as_local s Parent) u v /\
     not_done v) ->
  anc G1 G2 (owned_interp (as_cfg s)) (as_global s) ->
  anc PC QC (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  anc PP QP (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros HI HG2 HQC HQP E1C E2C E1P E2P SC SP Hok Hs LC LP H; split;
    [exact (asep_anc_project I Child G1 G2 PC QC s HI HG2 HQC E1C E2C SC Hok Hs LC H)
    |exact (asep_anc_project I Parent G1 G2 PP QP s HI HG2 HQP E1P E2P SP Hok Hs LP H)].
Qed.

Corollary asep_agc_split (I : AsepState -> Prop) (rankC rankP : AsepState -> nat) G0 PC PP s :
  asep_closed I -> asep_pred_ok G0 -> asep_pred_ok PC -> asep_pred_ok PP ->
  asep_entails I Child G0 PC -> asep_entails I Parent G0 PP ->
  asep_release Child I rankC -> asep_release Parent I rankP ->
  asep_state_ok s -> I s ->
  agc G0 (owned_interp (as_cfg s)) (as_global s) ->
  agc PC (owned_interp (project Child (as_cfg s))) (as_local s Child) /\
  agc PP (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros HI HG0 HPC HPP EC EP RC RP Hok Hs H; split;
    [exact (asep_agc_project I Child rankC G0 PC s HI HG0 HPC EC RC Hok Hs H)
    |exact (asep_agc_project I Parent rankP G0 PP s HI HG0 HPP EP RP Hok Hs H)].
Qed.

Theorem asep_egc_run (I : AsepState -> Prop) (P Q : AsepPred)
    (s0 : AsepState) (e : Execution AsepState (option side) unit) :
  asep_pred_ok P -> asep_pred_ok Q ->
  execution_valid asep_run_step (eq s0) e ->
  (forall n, asep_at I P Q (states e n)) ->
  (forall i, infinitely (fun n => selected e n = Some i)) ->
  egc (asep_sat I P Q) (owned_interp (as_cfg s0)) (as_global s0) /\
  asep_sat I (egc P) (egc Q) (owned_interp (as_cfg s0)) (as_global s0).
Proof.
  intros HP HQ [H0 Hrun] Hassn Hinf.
  assert (Hok : forall n, asep_state_ok (states e n)).
  { intro n; exact (proj1 (Hassn n)). }
  assert (Hpair : forall n,
    P (owned_interp (project Child (as_cfg (states e n)))) (as_local (states e n) Child) /\
    Q (owned_interp (project Parent (as_cfg (states e n)))) (as_local (states e n) Parent)).
  { intro n; pose proof (asep_at_inv I P Q (states e n) (Hassn n)) as H.
    exact (proj2 (proj2 (proj2 H))). }
  assert (Hlocal : forall i, egc (match i with Child => P | Parent => Q end)
    (owned_interp (project i (as_cfg s0))) (as_local s0 i)).
  { intro i; apply (asep_egc_project i _ s0 e); [destruct i; assumption|exact (conj H0 Hrun)
      |exact Hok| |apply Hinf].
    intro n; destruct i; [exact (proj1 (Hpair n))|exact (proj2 (Hpair n))]. }
  split.
  - rewrite H0.
    unshelve eapply (egc_of_sequence
      (fun n => owned_interp (as_cfg (states e n)))
      (fun n => as_global (states e n))
      (fun n => selected e n <> None)
      (asep_sat I P Q) _ _ _ _ _ _ 0).
    + intro n; cbn beta; destruct (selected e n); [left; discriminate|right; tauto].
    + intro n; destruct (Hinf Child n) as (m & Hm & Hv); exists m.
      split; [exact Hm|rewrite Hv; discriminate].
    + intro n; apply asep_sat_intro, Hassn.
    + exact (proj2 (asep_sat_pred_ok I P Q)).
    + intros n Hn; pose proof (Hrun n) as Hs; cbn beta in Hn; revert Hn Hs.
      destruct (selected e n) as [j|]; intros Hn Hs; [exfalso; apply Hn; discriminate|].
      cbn [asep_run_step] in Hs.
      split; [exact (asep_stutter_global _ _ Hs)|exact (proj1 (proj2 Hs))].
    + intros n Hv; pose proof (Hrun n) as Hs; cbn beta in Hv; revert Hv Hs.
      destruct (selected e n) as [j|]; intros Hv Hs; [|exfalso; apply Hv; reflexivity].
      cbn [asep_run_step] in Hs; exact (asep_move_global _ _ j (Hok n) Hs).
  - apply asep_sat_intro, asep_at_intro.
    + rewrite H0; apply Hok.
    + rewrite H0; exact (proj1 (proj2 (Hassn 0))).
    + exact (Hlocal Child).
    + exact (Hlocal Parent).
Qed.
