(** * Active-component separation at the canonical state interpreter. *)
From Stdlib Require Import List Vector Fin Lia Relations Program.Equality FunctionalExtensionality.
From Coinduction Require Import all.
From TICL Require Import CTree.Interp.CSL.Owned CTree.Interp.CSL.Asep
  Lang.CoCSL.Owned CTree.Logic.AF CTree.Logic.Ret CTree.Logic.Trans
  CTree.Interp.Yield.SBisim CTree.Interp.Yield.Nondeterministic
  CTree.Interp.State.Mod CTree.Interp.Yield.Mod CTree.Trace CTree.Logic.Trace
  Logic.Core Logic.World Logic.Setoid Logic.Semantics Utils.Pcm.
From examples Require Import Scheduling CSL.Frame.Shared.

Import CTreeNotations TiclNotations ListNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope fin_vector_scope.
Local Open Scope pcm_scope.
#[local] Unset Universe Polymorphism.

Module NativeReturnRegression.
Definition cfg : OwnedCfg :=
  init_local_thread Parent (Ret tt) (region 2 6) []%list 1 true.
Definition initial : AsepState :=
  {| as_cfg := cfg; as_global := Pure; as_local := fun _ => Pure |}.
Definition empty_cfg : OwnedCfg :=
  set_pool cfg (mk_pool 0 []%vector []%vector None).

Lemma cfg_wf : owned_wf cfg.
Proof.
  eapply (owned_wf_equ _ _
    (project_init_threads_parent (Ret tt) (Ret tt) managed_empty (region 2 6) []%list 1)).
  apply owned_wf_project, init_owned_threads_wf.
  - apply managed_wf_empty.
  - apply managed_wf_preallocated.
  - split; intro a; left; reflexivity.
Qed.

Lemma cfg_erasable : erasable cfg.
Proof.
  apply erasable_denote_pool; [exact cfg_wf|intro j; dependent destruction j; [|inversion j]].
  exists (CoCSLSyntax.CRet tt); split; [|split; [|exact I]].
  - change ((Ret tt : thread sE Bn) ≅ denote (CoCSLSyntax.CRet tt)).
    unfold denote; cbn [denote_flow]; rewrite bind_ret_l; reflexivity.
  - cbn [component_ok prog_ok]; exact I.
Qed.

Lemma cfg_parent_equ : owned_equ (project Parent cfg) cfg.
Proof.
  split; [split|].
  - cbn [project oc_pool]; rewrite tp_slots_project; cbn; apply Forall2_slot_refl.
  - cbn [project oc_pool]; rewrite focus_nat_project; reflexivity.
  - refine (conj _ (conj _ (conj eq_refl (conj eq_refl _)))); intros [];
      first [apply peq_refl|reflexivity].
Qed.


Lemma initial_ok : asep_state_ok initial.
Proof. split; [exact cfg_erasable|split; [constructor|intro i; constructor]]. Qed.

Lemma focused_ret_run :
  owned_interp cfg ~ (Ret (joined_state cfg,tt) : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof.
  change (interp_schedule_nd sh 1 [Ret tt]%vector (Some Fin.F1) (joined_state cfg) ~
    (Ret (joined_state cfg,tt) : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit))).
  rewrite (interp_schedule_nd_ret sh 0 [Ret tt]%vector Fin.F1 (joined_state cfg) eq_refl).
  apply interp_schedule_nd_empty.
Qed.

Example focused_ret_not_empty :
  tp_size (oc_pool cfg) = 1 /\
  entails (SSig * unit) true
    (TICL.Logic.Syntax.CRet (fun r w => r = (joined_state cfg,tt) /\ w = Pure))
    (owned_interp cfg) Pure.
Proof.
  split; [reflexivity|].
  rewrite focused_ret_run; apply ret_ret; [constructor|split; reflexivity].
Qed.

Example empty_ret_run :
  tp_size (oc_pool empty_cfg) = 0 /\
  owned_interp empty_cfg ~ (Ret (joined_state empty_cfg,tt) : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit)).
Proof. split; [reflexivity|apply interp_schedule_nd_empty]. Qed.

Example native_ret_silent_frontier :
  exists s', asep_stutter initial s' /\
    tp_size (oc_pool (as_cfg s')) = 0 /\
    owned_interp cfg ~ (Ret (joined_state (as_cfg s'),tt) : AsepTree) /\
    as_global s' = Pure /\ forall i, as_local s' i = Pure.
Proof.
  assert (HP :
    entails (SSig * unit) true (TICL.Logic.Syntax.CRet (fun _ _ => True))
      (owned_interp (project Child cfg)) Pure /\
    entails (SSig * unit) true (TICL.Logic.Syntax.CRet (fun _ _ => True))
      (owned_interp (project Parent cfg)) Pure).
  { split.
    - assert (E : owned_interp (project Child cfg) ~
        (Ret (joined_state (project Child cfg),tt) : AsepTree))
        by apply interp_schedule_nd_empty.
      rewrite E; apply ret_ret; [constructor|exact I].
    - rewrite (owned_interp_equ _ _ cfg_parent_equ), focused_ret_run.
      apply ret_ret; [constructor|exact I]. }
  destruct (asep_ret_frontier initial _ _ initial_ok HP)
    as (s' & Hsil & Ew & El & Hz & HE & _).
  exists s'; split; [exact Hsil|split; [exact Hz|]].
  split; [exact HE|split; [exact Ew|exact El]].
Qed.

End NativeReturnRegression.

Module FaultRegression.
Example invalid_write_stuck :
  finish_sample (@log_payload (CSLObs (nat * nat))) 1000 []%list
    (interp_schedule_nd sh 2
      [denote (CWrite 1 4);denote (CoCSLSyntax.CRet tt)]%vector
      (Some Fin.F1) (region 2 5,([]%list,0))) = None.
Proof. vm_compute; reflexivity. Qed.

Example invalid_write_not_admissible :
  ~ admissible (CWrite 1 4) (CoCSLSyntax.CRet tt)
      managed_empty (region 2 5) []%list 0.
Proof.
  intros (_ & _ & _ & _ & _ & HC & _).
  exact (confined_prim _ _ (inl1 (HWrite 1 4)) (fun _ => Ret tt) HC
    ltac:(exists 0; apply source_raw_write_head) eq_refl).
Qed.
End FaultRegression.

Module OperationalNextRegression.
Definition cfg := init_owned (CWrite 1 4) (CWrite 2 6)
  (region 1 3) (region 2 5) []%list 0.
Definition initial : AsepState :=
  {| as_cfg := cfg; as_global := Pure; as_local := fun _ => Pure |}.

Lemma admitted : admissible (CWrite 1 4) (CWrite 2 6)
  (region 1 3) (region 2 5) []%list 0.
Proof.
  apply admissible_intro; try apply managed_wf_preallocated;
    try (apply region_disj; discriminate); cbn; try exact I; discriminate.
Qed.

Lemma initial_ok : asep_state_ok initial.
Proof.
  split; [apply admissible_erasable, admitted|].
  split; [constructor|intro i; constructor].
Qed.

Definition post := set_pool
  (set_heap cfg Parent (upd (fst (region 2 5)) 2 6, snd (region 2 5)))
  (mk_pool 2 [denote (CWrite 1 4);Ret tt]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).

Lemma write_move : owned_move Parent cfg (Some (CSLHeap (joined_heap post)))
  (Some (CSLHeap (joined_heap (project Parent post)))) post.
Proof.
  exact (owned_move_heap cfg 1 [denote (CWrite 1 4);denote (CWrite 2 6)]%vector
    [Child;Parent]%vector (Fin.FS Fin.F1) (inl1 (HWrite 2 6)) (fun _ => Ret tt) tt
    (set_heap cfg Parent (upd (fst (region 2 5)) 2 6, snd (region 2 5)))
    (proj1 initial_ok) eq_refl ltac:(exists 0; apply source_raw_write_head) eq_refl).
Qed.

Example one_write_has_single_owner :
  exists t' s' u i,
    ktrans (owned_interp cfg) Pure t' (Obs (Log (CSLHeap (joined_heap post))) tt) /\
    asep_frontier initial s' /\ t' ~ owned_interp (as_cfg s') /\
    ktrans (owned_interp (project i cfg)) Pure u (as_local s' i) /\
    u ~ owned_interp (project i (as_cfg s')) /\
    owned_interp (project (other i) (as_cfg s')) ~ owned_interp (project (other i) cfg) /\
    as_local s' (other i) = Pure.
Proof.
  destruct write_move as (_ & _ & _ & (t' & HT & _) & _).
  assert (HK : ktrans (owned_interp cfg) Pure t' (Obs (Log (CSLHeap (joined_heap post))) tt)).
  { exact (step_label_ktrans (Some (CSLHeap (joined_heap post))) _ _ Pure HT ltac:(constructor)). }
  destruct (asep_visible_forward_owner initial t' _ initial_ok HK ltac:(constructor))
    as (s' & u & i & Hfront & Et & _ & HC).
  exists t', s', u, i.
  split; [exact HK|split; [exact Hfront|split; [exact Et|exact HC]]].
Qed.

End OperationalNextRegression.

From Stdlib Require Import Arith.PeanoNat.
From examples Require Import CSL.Frame.Separation.
From TICL Require Import CTree.Logic.Trace CTree.Logic.Yield CTree.Interp.Yield.Segments
  Lang.CoCSL.Asep.

Module AlwaysActiveRegression.
Import AlwaysRegression.

Definition initial : AsepState :=
  {| as_cfg := c0; as_global := Pure; as_local := fun _ => Pure |}.
Lemma loop_turn a v tag (h : ManagedHeap) ctx c :
  fst h a = Some v ->
  segment_to sh csl_equ (denote (cloop a v tag)) (h,(ctx,c))
    [CSLHeap (upd (fst h) a v,snd h);CSLEmit (stamp (tag,v) c)]%list
    (denote (cloop a v tag)) ((upd (fst h) a v,snd h),(ctx,S c)).
Proof.
  intro Hv; exists (Guard (denote (cloop a v tag))); split.
  - eapply segment_equ with (u := tW a v tag)
      (u' := Guard (denote (cloop a v tag))).
    + apply cloop_unfold.
    + unfold tW.
      change (ThreadSegment sh csl_equ
        (Vis (inr1 (inr1 (inl1 (HWrite a v))) : CEff unit) (fun _ => tE a v tag))
        (h,(ctx,c))
        ([CSLHeap (upd (fst h) a v,snd h)] ++ [CSLEmit (stamp (tag,v) c)])%list
        (Guard (denote (cloop a v tag))) ((upd (fst h) a v,snd h),(ctx,S c))).
      eapply segment_user with (result := tt)
        (sigma1 := ((upd (fst h) a v,snd h),(ctx,c))).
      * destruct h as [heap allocs]; cbn [sh h_sum emit_list fst snd] in *.
        rewrite (heap_handlerW_wr_some CSLHeap a heap allocs (ctx,c) v v Hv); reflexivity.
      * unfold tE.
        change (ThreadSegment sh csl_equ
          (Vis (inr1 (inr1 (inr1 (inr1 (Log (tag,v))))) : CEff unit) (fun _ => tY a v tag))
          ((upd (fst h) a v,snd h),(ctx,c))
          ([CSLEmit (stamp (tag,v) c)] ++ [])%list
          (Guard (denote (cloop a v tag))) ((upd (fst h) a v,snd h),(ctx,S c))).
        eapply segment_user with (result := tt)
          (sigma1 := ((upd (fst h) a v,snd h),(ctx,S c))).
        -- cbn [sh h_sum emit_list]; rewrite csl_emit_handler_log; reflexivity.
        -- unfold tY; apply segment_yield.
    + reflexivity.
  - apply guard_equ_left; reflexivity.
Qed.

Definition loop_inv a v (_ : unit) (s : SSig) : Prop := fst (csl_memory s) a = Some v.

Lemma loop_closed a v tag :
  ClosedTurns sh (csl_pool [cloop a v tag]%vector) (loop_inv a v).
Proof.
  intros [] [h [ctx c]] i Hv.
  assert (Hi : i = Fin.F1) by (dependent destruction i; [reflexivity|inversion i]); subst i.
  exists tt, ((upd (fst h) a v,snd h),(ctx,S c)),
    [CSLHeap (upd (fst h) a v,snd h);CSLEmit (stamp (tag,v) c)]%list.
  split.
  - apply loop_turn; exact Hv.
  - change (upd (fst h) a v a = Some v); unfold upd; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma loop_af_focused a v tag s w :
  loop_inv a v tt s -> not_done w ->
  <( {run_nd_pool [cloop a v tag]%vector (Some Fin.F1) s}, w
      |=L AF visW {csl_indexed (fun e => indexed_value e = (tag,v))} )>.
Proof.
  destruct s as [h [ctx c]]; intros Hv Hw.
  rewrite (run_nd_pool_turn [cloop a v tag]%vector Fin.F1 _ _ _
    (loop_turn a v tag h ctx c Hv)).
  eapply af_emit_list_member with (o := CSLEmit (stamp (tag,v) c));
    [exact Hw|cbn; auto|reflexivity].
Qed.

Lemma loop_af a v tag s focus w :
  loop_inv a v tt s -> not_done w ->
  <( {run_nd_pool [cloop a v tag]%vector focus s}, w
      |=L AF visW {csl_indexed (fun e => indexed_value e = (tag,v))} )>.
Proof.
  intros Hv Hw; destruct focus as [i|].
  - dependent destruction i; [apply loop_af_focused; assumption|inversion i].
  - rewrite run_nd_pool_select.
    apply ((au_brS (b:=false)) _ _ Fin.F1); right; split; [apply ticll_top; exact Hw|].
    intro i; dependent destruction i; [apply loop_af_focused; assumption|inversion i].
Qed.

Lemma loop_agaf a v tag s focus w :
  loop_inv a v tt s -> not_done w ->
  <( {run_nd_pool [cloop a v tag]%vector focus s}, w
      |=L AG (AF visW {csl_indexed (fun e => indexed_value e = (tag,v))}) )>.
Proof.
  intros Hv Hw.
  apply (ag_csl_nd_invariance [cloop a v tag]%vector (loop_inv a v)
    <( AF visW {csl_indexed (fun e => indexed_value e = (tag,v))} )>
    (loop_closed a v tag)) with (g := tt).
  - intros o t z Hz Hphi.
    pose proof (af_log (b:=false) o t z _ Hz Hphi) as Hlog.
    unfold log in Hlog; rewrite bind_vis in Hlog; setoid_rewrite bind_ret_l in Hlog; exact Hlog.
  - intros [] st f z Hinv Hz; apply loop_af; assumption.
  - exact Hv.
  - exact Hw.
Qed.

Definition child_obligation : ticl_at (writerE (CSLObs (nat * nat))) (SSig * unit) false :=
  <( AF visW {csl_indexed (fun e => indexed_value e = (1,1))} )>.
Definition parent_obligation : ticl_at (writerE (CSLObs (nat * nat))) (SSig * unit) false :=
  <( AF visW {csl_indexed (fun e => indexed_value e = (0,8))} )>.
Definition child_pred : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false child_obligation.
Definition parent_pred : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false parent_obligation.

Lemma child_local_ag : agc child_pred (owned_interp (project Child c0)) Pure.
Proof.
  rewrite (owned_interp_equ _ _ (project_init_child pc pp hC hP ctx0 0)).
  change <( {run_nd_pool [pc]%vector None (joined_state (init_local Child pc hC ctx0 0 false))}, Pure
    |=L AG (AF visW {csl_indexed (fun e => indexed_value e = (1,1))}) )>.
  apply loop_agaf; [reflexivity|constructor].
Qed.

Lemma parent_local_ag : agc parent_pred (owned_interp (project Parent c0)) Pure.
Proof.
  rewrite (owned_interp_equ _ _ (project_init_parent pc pp hC hP ctx0 0)).
  change <( {run_nd_pool [pp]%vector (Some Fin.F1) (joined_state (init_local Parent pp hP ctx0 0 true))}, Pure
    |=L AG (AF visW {csl_indexed (fun e => indexed_value e = (0,8))}) )>.
  apply loop_agaf; [reflexivity|constructor].
Qed.

Lemma initial_ok : asep_state_ok initial.
Proof.
  split; [apply admissible_erasable, loops_admissible|].
  split; [constructor|intro i; constructor].
Qed.

Theorem loops_active_ag :
  agc (asep_sat (fun _ => True) child_pred parent_pred) (owned_interp c0) Pure.
Proof.
  apply asep_agc_compose.
  - exact asep_closed_true.
  - apply asep_pred_ok_entails.
  - apply asep_pred_ok_entails.
  - apply (asep_sat_intro _ _ _ initial), asep_at_intro;
      [exact initial_ok|exact I|exact child_local_ag|exact parent_local_ag].
Qed.

(** The original forked program never stops. *)
Theorem loops_raw_ag :
  <( {run_nd (CBind (CFork pc) (fun _ => pp)) (hC ⊎ hP, (ctx0, 0))}, Pure |=L AG ⊤ )>.
Proof.
  apply (proj1 (fork_ticl pc (fun _ => pp) hC hP ctx0 0 _ Pure)).
  rewrite unfold_entails_ag.
  refine (agc_mono _ _ _ _ _ loops_active_ag).
  intros t w Hs; apply ticl_now; split; [exact I|exact (proj1 (asep_sat_pred_ok _ _ _) _ _ Hs)].
Qed.

(** ** The child running alone after its parent returned *)

Definition solo : OwnedCfg := init_owned pc (CoCSLSyntax.CRet tt) hC hP ctx0 0.
Definition solo_state : AsepState :=
  {| as_cfg := solo; as_global := Pure; as_local := fun _ => Pure |}.

Lemma solo_admissible : admissible pc (CoCSLSyntax.CRet tt) hC hP ctx0 0.
Proof.
  apply admissible_intro;
    [apply managed_wf_preallocated|apply managed_wf_preallocated|apply hC_hP_disj
    |cbn; repeat split|cbn; repeat split|cbn; repeat split; discriminate|cbn; repeat split].
Qed.

Lemma solo_ok : asep_state_ok solo_state.
Proof.
  split; [apply admissible_erasable, solo_admissible|].
  split; [constructor|intro i; constructor].
Qed.

(** The parent lineage has returned. *)
Definition parent_done (s : AsepState) : Prop :=
  owned_interp (project Parent (as_cfg s)) ~
    (Ret (local_state Parent (as_cfg s), tt) : AsepTree).

Lemma solo_parent_done : parent_done solo_state.
Proof.
  unfold parent_done, owned_interp; rewrite owned_joined_state_project.
  change (interp_schedule_nd sh 1 [denote (CoCSLSyntax.CRet tt)]%vector (Some Fin.F1)
    (local_state Parent solo) ~ (Ret (local_state Parent solo, tt) : AsepTree)).
  rewrite (interp_schedule_nd_ret sh) by reflexivity.
  rewrite interp_schedule_nd_empty; reflexivity.
Qed.

Lemma parent_done_closed : asep_closed parent_done.
Proof.
  intros s s' _ Hd [(Hst & _ & _)|(i & og & ol & Hm & _)]; unfold parent_done in *.
  - destruct Hst as (F & _ & _ & Hp).
    rewrite <- (Hp Parent), Hd.
    destruct F as (_ & Hh & Hx & Hb & Hc); unfold local_state.
    rewrite (Hh Parent), Hx, Hb, (Hc Parent); reflexivity.
  - destruct i.
    + destruct Hm as (Hef & _ & _ & _ & _ & Ho).
      destruct (owned_effect_frozen _ _ _ _ _ Hef) as (_ & Hx & Hb & Hh & Hc).
      cbn [other] in Ho, Hh, Hc.
      rewrite Ho, Hd; unfold local_state; rewrite Hh, Hx, Hb, Hc; reflexivity.
    + exfalso; destruct Hm as (_ & _ & _ & _ & (U & HU & _) & _).
      destruct (sbisim_trans_l _ _ _ _ Hd HU) as (U' & HU' & _).
      apply trans_ret_inv in HU' as [_ Hl]; exact (step_label_not_val _ _ Hl).
Qed.

(** A returned parent has no live move, so every live step releases the child. *)
Lemma parent_done_release : asep_release Child parent_done (fun _ => 0).
Proof.
  intros s Hok Hd (u & v & HT & Hv); left.
  destruct (asep_visible_forward_ready s u v Hok HT Hv) as (d & s' & i & Hst & Hr & Hm & _).
  pose proof (parent_done_closed s d Hok Hd (or_introl Hst)) as Hdd.
  assert (Hw : not_done (as_local d Child)).
  { rewrite (proj2 (proj2 Hst) Child); exact (proj2 (proj2 Hok) Child). }
  destruct i.
  - exists d; split; [exact Hst|split; [exact Hr|]].
    destruct Hm as (og & ol & (_ & _ & _ & _ & (U & HU & _) & _) & _).
    exists U, (after_logs (step_logs ol) (as_local d Child)); split.
    + exact (step_label_ktrans _ _ _ _ HU Hw).
    + exact (after_logs_not_done _ _ Hw).
  - exfalso; destruct Hm as (og & ol & (_ & _ & _ & _ & (U & HU & _) & _) & _).
    destruct (sbisim_trans_l _ _ _ _ Hdd HU) as (U' & HU' & _).
    apply trans_ret_inv in HU' as [_ Hl]; exact (step_label_not_val _ _ Hl).
Qed.

(** Liveness of the shared runner splits onto the child once the parent returned. *)
Theorem solo_agc_split :
  agc live (owned_interp solo) Pure -> agc live (owned_interp (project Child solo)) Pure.
Proof.
  intro H.
  exact (asep_agc_project parent_done Child (fun _ => 0) live live solo_state parent_done_closed
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_entails_live _ _)
    parent_done_release solo_ok solo_parent_done H).
Qed.
End AlwaysActiveRegression.

Module TerminationActiveRegression.

Definition cfg := init_owned (proc 1) (proc 2)
  (region 1 3) (region 2 5) []%list 0.
Definition initial : AsepState :=
  {| as_cfg := cfg; as_global := Pure; as_local := fun _ => Pure |}.
Definition local_post (i value : nat)
  : SSig * unit -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  fun '(s, _) w => csl_memory s ≈ region i value /\
    csl_context s = []%list /\ csl_counter s = 1 /\
    w = Obs (Log (CSLEmit (stamp (i,value) 0))) tt.
Definition RC := local_post 1 4.
Definition RP := local_post 2 6.
Definition live : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false (CNow (fun _ => True)).

Lemma admitted : admissible (proc 1) (proc 2)
  (region 1 3) (region 2 5) []%list 0.
Proof.
  apply admissible_intro; try apply managed_wf_preallocated;
    try (apply region_disj; discriminate);
    unfold proc, work; cbn; intuition discriminate.
Qed.

Lemma initial_ok : asep_state_ok initial.
Proof.
  split; [apply admissible_erasable, admitted|].
  split; [constructor|intro i; constructor].
Qed.

Lemma focused_proc_af i a w : not_done w ->
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (local_post i (S a))))
    (interp_schedule_nd sh 1 [denote (proc i)]%vector (Some Fin.F1)
      (own i a []%list 0)) w.
Proof.
  intro Hw; ticl_normalize.
  unfold denote at 1.
  change ([denote_flow (proc i);; Ret tt]%vector : pool sE Bn 1)
    with (([Ret tt]%vector : pool sE Bn 1) @ Fin.F1 :=
      (denote_flow (proc i) >>= fun _ => Ret tt)).
  unfold proc; nd_prefix work_yield_fork_free.
  eapply (u_bind_r (b:=true) Q_A); [apply work_af_ret; exact Hw|].
  intros [s r] w' (-> & Hm & Haux & ->).
  rewrite interp_nd_source_bind, interp_nd_source_yield.
  rewrite interp_schedule_nd_select.
  cright; apply (an_brS (b:=true) _ _ Fin.F1).
  split; [csplit; auto with ticl|].
  intro j; dependent destruction j; [|inversion j].
  rewrite interp_nd_source_ret.
  rewrite (interp_schedule_nd_ret sh) by reflexivity.
  rewrite interp_schedule_nd_empty.
  close_ret.
  unfold local_post; split; [exact Hm|].
  unfold csl_context, csl_counter; rewrite Haux; repeat split.
Qed.

Lemma singleton_state i p h focused :
  joined_state (init_local i p h []%list 0 focused) = (h,([]%list,0)).
Proof.
  unfold init_local, init_local_thread, joined_state, joined_heap, global_count.
  destruct i; cbn [side_only side_eqb oc_heap oc_ctx oc_base oc_count].
  - f_equal; apply managed_heap_ext.
    apply (@Pcm.pop_emp_r ManagedHeap
      (@Pcm.ProductPCM Heap Heap HeapModel.HeapPCM HeapModel.HeapPCM)).
    apply Pcm.pdef_emp_r.
  - f_equal; apply managed_heap_ext.
    apply (@Pcm.pop_emp ManagedHeap
      (@Pcm.ProductPCM Heap Heap HeapModel.HeapPCM HeapModel.HeapPCM)).
Qed.

Lemma local_proc_af i a tag focused :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (local_post i (S a))))
    (owned_interp (init_local tag (proc i) (region i a) []%list 0 focused)) Pure.
Proof.
  unfold owned_interp; rewrite singleton_state.
  change (entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (local_post i (S a))))
    (interp_schedule_nd sh 1 [denote (proc i)]%vector
      (if focused then Some Fin.F1 else None) (own i a []%list 0)) Pure).
  destruct focused; [apply focused_proc_af; constructor|].
  rewrite interp_schedule_nd_select.
  cright; apply (an_brS (b:=true) _ _ Fin.F1).
  split; [csplit; auto with ticl|].
  intro j; dependent destruction j; [apply focused_proc_af; constructor|inversion j].
Qed.

Lemma local_returns :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet RC))
    (owned_interp (project Child cfg)) Pure /\
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet RP))
    (owned_interp (project Parent cfg)) Pure.
Proof.
  split; unfold cfg.
  - rewrite (owned_interp_equ _ _ (project_init_child _ _ _ _ _ _)).
    apply local_proc_af.
  - rewrite (owned_interp_equ _ _ (project_init_parent _ _ _ _ _ _)).
    apply local_proc_af.
Qed.

Definition base_inv (s : AsepState) : Prop := oc_base (as_cfg s) = 0.
Definition termination_inv (s : AsepState) : Prop :=
  asep_at base_inv
    (entails (SSig * unit) true
      (TICL.Logic.Syntax.Cu Q_A (CNow (fun _ => True))
        (TICL.Logic.Syntax.CRet RC)))
    (entails (SSig * unit) true
      (TICL.Logic.Syntax.Cu Q_A (CNow (fun _ => True))
        (TICL.Logic.Syntax.CRet RP))) s.

Lemma base_inv_closed : asep_closed base_inv.
Proof.
  intros s s' _ Hbase [((F & _) & _)|(i & og & ol & (Hef & _) & _)]; unfold base_inv in *.
  - destruct F as (_ & _ & _ & Hb & _); rewrite <- Hb; exact Hbase.
  - rewrite (proj1 (proj2 (proj2 (owned_effect_frozen _ _ _ _ _ Hef)))); exact Hbase.
Qed.

Lemma termination_inv_init : termination_inv initial.
Proof.
  destruct local_returns as [HC HP].
  apply asep_at_intro; [exact initial_ok|reflexivity|exact HC|exact HP].
Qed.

Lemma termination_inv_closed : asep_closed termination_inv.
Proof.
  intros s s' Hok Hinv Hstep.
  apply asep_at_inv in Hinv as (_ & _ & Hbase & HC & HP).
  apply ticl_au in HC, HP.
  assert (Hlocal : asep_at base_inv
    (auc live (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RC)))
    (auc live (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RP))) s).
  { apply asep_at_intro; assumption. }
  pose proof (asep_at_auc_ret_step base_inv live live RC RP s s'
    base_inv_closed (asep_pred_ok_entails _)
    (asep_pred_ok_entails _) Hlocal Hstep) as Hnext.
  apply asep_at_inv in Hnext as (Hok' & _ & Hbase' & HC' & HP').
  apply asep_at_intro; [exact Hok'|exact Hbase'|apply ticl_au; exact HC'|apply ticl_au; exact HP'].
Qed.

Theorem both_af_ret :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True))
      (TICL.Logic.Syntax.CRet (asep_ret base_inv RC RP)))
    (owned_interp cfg) Pure.
Proof.
  apply asep_af_ret_compose; [exact base_inv_closed|].
  apply (asep_sat_intro _ _ _ initial); exact termination_inv_init.
Qed.

Theorem both_ef_ret :
  entails (SSig * unit) true
    (Cu Q_E (CNow (fun _ => True))
      (TICL.Logic.Syntax.CRet (asep_ret base_inv RC RP)))
    (owned_interp cfg) Pure.
Proof.
  apply asep_ef_ret_compose; [exact base_inv_closed|].
  pose proof termination_inv_init as Hinv.
  apply asep_at_inv in Hinv as (Hok & _ & Hbase & HC & HP).
  apply ticl_au_eu in HC, HP.
  apply (asep_sat_intro _ _ _ initial), asep_at_intro; assumption.
Qed.

Lemma final_state r w : asep_ret base_inv RC RP r w ->
  fst (csl_memory (fst r)) 1 = Some 4 /\
  fst (csl_memory (fst r)) 2 = Some 6 /\
  csl_context (fst r) = []%list /\ csl_counter (fst r) = 2.
Proof.
  destruct r as [st []].
  intro Hret.
  destruct (asep_ret_elim base_inv RC RP st w Hret)
    as (s & _ & Hbase & _ & _ & Es & _ & HC & HP).
  destruct HC as (HC & Hctx & HcountC & _), HP as (HP & _ & HcountP & _).
  cbn [fst]; rewrite Es.
  unfold base_inv in Hbase.
  assert (Hm : both 4 6 (joined_heap (as_cfg s))).
  { unfold both, joined_heap; apply pop_resp; assumption. }
  destruct (both_lookup 4 6 _ Hm) as [H1 H2].
  split; [exact H1|split; [exact H2|split; [exact Hctx|]]].
  unfold csl_counter, joined_state, global_count; cbn [fst snd].
  unfold csl_counter, local_state in HcountC, HcountP; cbn [fst snd] in HcountC, HcountP.
  lia.
Qed.

Definition final_cells : SSig * unit -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  fun r _ => fst (csl_memory (fst r)) 1 = Some 4 /\
    fst (csl_memory (fst r)) 2 = Some 6 /\
    csl_context (fst r) = []%list /\ csl_counter (fst r) = 2.

Theorem both_af_final_cells :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet final_cells))
    (owned_interp cfg) Pure.
Proof.
  eapply aur_ret_mono; [|exact both_af_ret].
  intros r w H; exact (final_state r w H).
Qed.

Theorem both_ef_final_cells :
  entails (SSig * unit) true
    (Cu Q_E (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet final_cells))
    (owned_interp cfg) Pure.
Proof.
  eapply (impl_ticl_until (X:=SSig * unit) (b:=true) Q_E Q_E eq_refl).
  - intros t w H; exact H.
  - apply ret_impl_ticl; intros r w H; exact (final_state r w H).
  - exact both_ef_ret.
Qed.

(** Each lineage keeps its reserved cell. *)
Definition anchor_inv (s : AsepState) : Prop :=
  fst (oc_anchor (as_cfg s) Child) 1 <> None /\ fst (oc_anchor (as_cfg s) Parent) 2 <> None.

Lemma anchor_inv_init : anchor_inv initial.
Proof.
  split; [change (hsingle 1 3 1 <> None)|change (hsingle 2 5 2 <> None)];
    rewrite hsingle_eq; discriminate.
Qed.

Lemma anchor_inv_closed : asep_closed anchor_inv.
Proof.
  intros s s' _ [HC HP] [((F & _) & _)|(i & og & ol & (Hef & _) & _)]; unfold anchor_inv.
  - destruct F as (Ha & _); rewrite <- !Ha; split; assumption.
  - rewrite !(proj1 (owned_effect_frozen _ _ _ _ _ Hef)); split; assumption.
Qed.

Definition child_cell : SSig * unit -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  fun r _ => fst (csl_memory (fst r)) 1 = Some 4.
Definition parent_cell : SSig * unit -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  fun r _ => fst (csl_memory (fst r)) 2 = Some 6.

(** A joined final cell is the owner's final cell. *)
Lemma final_cells_local s' :
  asep_state_ok s' -> anchor_inv s' -> tp_size (oc_pool (as_cfg s')) = 0 ->
  final_cells (joined_state (as_cfg s'), tt) (as_global s') ->
  child_cell (local_state Child (as_cfg s'), tt) (as_local s' Child) /\
  parent_cell (local_state Parent (as_cfg s'), tt) (as_local s' Parent).
Proof.
  intros [He _] [HC HP] _ (H1 & H2 & _).
  change (fst (joined_heap (as_cfg s')) 1 = Some 4) in H1.
  change (fst (joined_heap (as_cfg s')) 2 = Some 6) in H2.
  split.
  - change (fst (oc_heap (as_cfg s') Child) 1 = Some 4).
    rewrite <- (joined_lookup _ Child 1 (proj1 He) HC); exact H1.
  - change (fst (oc_heap (as_cfg s') Parent) 2 = Some 6).
    rewrite <- (joined_lookup _ Parent 2 (proj1 He) HP); exact H2.
Qed.

Lemma ret_entails_child : asep_entails anchor_inv Child
  (entails (SSig * unit) true (TICL.Logic.Syntax.CRet final_cells))
  (entails (SSig * unit) true (TICL.Logic.Syntax.CRet child_cell)).
Proof.
  intros s Hok HI H.
  exact (proj1 (asep_ret_split anchor_inv final_cells child_cell parent_cell s
    anchor_inv_closed final_cells_local Hok HI H)).
Qed.

Lemma ret_entails_parent : asep_entails anchor_inv Parent
  (entails (SSig * unit) true (TICL.Logic.Syntax.CRet final_cells))
  (entails (SSig * unit) true (TICL.Logic.Syntax.CRet parent_cell)).
Proof.
  intros s Hok HI H.
  exact (proj2 (asep_ret_split anchor_inv final_cells child_cell parent_cell s
    anchor_inv_closed final_cells_local Hok HI H)).
Qed.

(** Both lineages' own runners reach their own final cells. *)
Theorem both_af_final_cells_split :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet child_cell))
    (owned_interp (project Child cfg)) Pure /\
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet parent_cell))
    (owned_interp (project Parent cfg)) Pure.
Proof.
  pose proof both_af_final_cells as H; apply ticl_au in H.
  destruct (asep_auc_split anchor_inv _ _ _ _ _ _ initial anchor_inv_closed
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_entails_live _ Child) ret_entails_child (asep_entails_live _ Parent) ret_entails_parent
    initial_ok anchor_inv_init H) as [HC HP].
  split; apply ticl_au; assumption.
Qed.

Theorem both_ef_final_cells_split :
  entails (SSig * unit) true
    (Cu Q_E (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet child_cell))
    (owned_interp (project Child cfg)) Pure /\
  entails (SSig * unit) true
    (Cu Q_E (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet parent_cell))
    (owned_interp (project Parent cfg)) Pure.
Proof.
  pose proof both_ef_final_cells as H; apply ticl_eu in H.
  destruct (asep_euc_split anchor_inv _ _ _ _ _ _ initial anchor_inv_closed
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_entails_live _ Child) ret_entails_child (asep_entails_live _ Parent) ret_entails_parent
    initial_ok anchor_inv_init H) as [HC HP].
  split; apply ticl_eu; assumption.
Qed.

(** The same split, stated on the raw fork and the standalone components. *)
Theorem both_af_final_cells_fork_split :
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet child_cell))
    (owned_interp (init_local Child (proc 1) (region 1 3) []%list 0 false)) Pure /\
  entails (SSig * unit) true
    (Cu Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet parent_cell))
    (owned_interp (init_local Parent (proc 2) (region 2 5) []%list 0 true)) Pure.
Proof.
  pose proof (proj1 (fork_ticl (proc 1) (fun _ => proc 2) (region 1 3) (region 2 5) []%list 0
    _ Pure) both_af_final_cells) as H; apply ticl_au in H.
  destruct (fork_auc_split (proc 1) (fun _ => proc 2) (region 1 3) (region 2 5) []%list 0
    anchor_inv _ _ _ _ _ _ admitted anchor_inv_closed anchor_inv_init
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_entails_live _ Child) ret_entails_child (asep_entails_live _ Parent) ret_entails_parent
    H) as [HC HP].
  split; apply ticl_au; assumption.
Qed.

(* The script [1] selects Parent after its yield.  The following configurations
   record those existing machine actions, then remove its native return. *)
Definition tY : thread sE Bn := Vis (inl1 Yield : CEff unit) (fun _ => Ret tt).
Definition tE : thread sE Bn :=
  Vis (inr1 (inr1 (inr1 (inr1 (Log (2,6))))) : CEff unit) (fun _ => tY).
Definition tW (v : nat) : thread sE Bn :=
  Vis (inr1 (inr1 (inl1 (HWrite 2 v))) : CEff unit)
    (fun _ => Vis (inr1 (inr1 (inr1 (inr1 (Log (2,v))))) : CEff unit) (fun _ => tY)).
Definition c1 := set_pool cfg
  (mk_pool 2 [denote (proc 1);tW 6]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c2 := set_pool
  (set_heap c1 Parent (upd (fst (region 2 5)) 2 6, snd (region 2 5)))
  (mk_pool 2 [denote (proc 1);tE]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c3 := set_pool (emit_cfg c2 Parent)
  (mk_pool 2 [denote (proc 1);tY]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c4 := set_pool c3
  (mk_pool 2 [denote (proc 1);Ret tt]%vector [Child;Parent]%vector None).
Definition c5 := set_pool c4
  (mk_pool 2 [denote (proc 1);Ret tt]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c6 := set_pool c5
  (mk_pool 1 [denote (proc 1)]%vector [Child]%vector None).

Lemma proc_parent_head : denote (proc 2) ≅
  Vis (inr1 (inr1 (inl1 (HRead 2))) : CEff nat) (fun v => tW (S v)).
Proof.
  unfold denote, proc, work.
  rewrite source_raw_bind, source_raw_bind, source_raw_read_head.
  apply vis_equ_node; intro v; cbn beta iota zeta.
  rewrite source_raw_bind, source_raw_write_head.
  unfold tW; apply vis_equ_node; intros []; cbn beta iota zeta.
  rewrite source_raw_emit_head.
  apply vis_equ_node; intros []; cbn beta iota zeta.
  rewrite source_raw_bind, source_raw_yield_head.
  unfold tY; apply vis_equ_node; intros []; cbn beta iota zeta.
  rewrite source_raw_ret; reflexivity.
Qed.

Lemma run01 : owned_stutter cfg c1.
Proof.
  exact (owned_stutter_prim cfg 1 [denote (proc 1);denote (proc 2)]%vector
    [Child;Parent]%vector (Fin.FS Fin.F1) (inl1 (HRead 2)) (fun v => tW (S v)) 5 cfg
    (proj1 initial_ok) eq_refl (ex_intro _ 0 proc_parent_head) eq_refl).
Qed.
Lemma run12 : owned_move Parent c1 (Some (CSLHeap (joined_heap c2)))
  (Some (CSLHeap (joined_heap (project Parent c2)))) c2.
Proof.
  exact (owned_move_heap c1 1 [denote (proc 1);tW 6]%vector [Child;Parent]%vector
    (Fin.FS Fin.F1) (inl1 (HWrite 2 6)) (fun _ => tE) tt
    (set_heap c1 Parent (upd (fst (region 2 5)) 2 6, snd (region 2 5)))
    (proj1 (proj2 run01)) eq_refl ltac:(exists 0; reflexivity) eq_refl).
Qed.
Lemma run23 : owned_move Parent c2 (Some (CSLEmit (stamp (2,6) 0)))
  (Some (CSLEmit (stamp (2,6) 0))) c3.
Proof.
  exact (owned_move_emit c2 1 [denote (proc 1);tE]%vector [Child;Parent]%vector
    (Fin.FS Fin.F1) (2,6) (fun _ => tY)
    (proj1 (proj2 run12)) eq_refl ltac:(exists 0; reflexivity)).
Qed.
Lemma run34 : owned_stutter c3 c4.
Proof.
  exact (owned_stutter_yield c3 1 [denote (proc 1);tY]%vector [Child;Parent]%vector
    (Fin.FS Fin.F1) (fun _ => Ret tt) (proj1 (proj2 run23)) eq_refl ltac:(exists 0; reflexivity)).
Qed.
Lemma run45 : owned_move Parent c4 None None c5.
Proof.
  exact (owned_move_select c4 1 [denote (proc 1);Ret tt]%vector [Child;Parent]%vector
    (Fin.FS Fin.F1) (proj1 (proj2 run34)) eq_refl).
Qed.
Lemma run56 : owned_stutter c5 c6.
Proof.
  exact (owned_stutter_ret c5 1 [denote (proc 1);Ret tt]%vector [Child;Parent]%vector
    (Fin.FS Fin.F1) (proj1 (proj2 run45)) eq_refl ltac:(exists 0; reflexivity)).
Qed.

Definition early1 := asep_restate initial c1.
Definition early2 := asep_advance early1 Parent (Some (CSLHeap (joined_heap c2)))
  (Some (CSLHeap (joined_heap (project Parent c2)))) c2.
Definition early3 := asep_advance early2 Parent (Some (CSLEmit (stamp (2,6) 0)))
  (Some (CSLEmit (stamp (2,6) 0))) c3.
Definition early4 := asep_restate early3 c4.
Definition early5 := asep_advance early4 Parent None None c5.
Definition early6 := asep_restate early5 c6.

Lemma early_steps :
  asep_stutter initial early1 /\ asep_move Parent early1 early2 /\
  asep_move Parent early2 early3 /\ asep_stutter early3 early4 /\
  asep_move Parent early4 early5 /\ asep_stutter early5 early6.
Proof.
  refine (conj (asep_stutter_restate initial c1 run01)
    (conj (asep_move_advance Parent early1 _ _ c2 run12)
    (conj (asep_move_advance Parent early2 _ _ c3 run23)
    (conj (asep_stutter_restate early3 c4 run34)
    (conj (asep_move_advance Parent early4 None None c5 run45)
      (asep_stutter_restate early5 c6 run56)))))).
Qed.

Lemma early_termination_inv : termination_inv early6.
Proof.
  destruct early_steps as (H01 & H12 & H23 & H34 & H45 & H56).
  pose proof (asep_state_ok_stutter _ _ initial_ok H01) as Hok1.
  pose proof (termination_inv_closed _ _ initial_ok termination_inv_init (or_introl H01)) as HI1.
  pose proof (asep_state_ok_frontier _ _ Hok1 (ex_intro _ Parent H12)) as Hok2.
  pose proof (termination_inv_closed _ _ Hok1 HI1 (or_intror (ex_intro _ Parent H12))) as HI2.
  pose proof (asep_state_ok_frontier _ _ Hok2 (ex_intro _ Parent H23)) as Hok3.
  pose proof (termination_inv_closed _ _ Hok2 HI2 (or_intror (ex_intro _ Parent H23))) as HI3.
  pose proof (asep_state_ok_stutter _ _ Hok3 H34) as Hok4.
  pose proof (termination_inv_closed _ _ Hok3 HI3 (or_introl H34)) as HI4.
  pose proof (asep_state_ok_frontier _ _ Hok4 (ex_intro _ Parent H45)) as Hok5.
  pose proof (termination_inv_closed _ _ Hok4 HI4 (or_intror (ex_intro _ Parent H45))) as HI5.
  exact (termination_inv_closed _ _ Hok5 HI5 (or_introl H56)).
Qed.

Lemma early_worlds :
  as_global early6 = Obs (Log (CSLEmit (stamp (2,6) 0))) tt /\
  as_local early6 Parent = Obs (Log (CSLEmit (stamp (2,6) 0))) tt /\
  as_local early6 Child = Pure /\
  tp_size (oc_pool (as_cfg early6)) = 1 /\ tp_focus (oc_pool (as_cfg early6)) = None.
Proof. repeat split. Qed.

Lemma early_child_af : auc live (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RC))
  (owned_interp (project Child (as_cfg early6))) (as_local early6 Child).
Proof.
  pose proof early_termination_inv as Hinv.
  apply asep_at_inv in Hinv as (_ & _ & _ & HC & _).
  apply ticl_au in HC; exact HC.
Qed.

Lemma early_parent_ret :
  entails (SSig * unit) true (TICL.Logic.Syntax.CRet RP)
    (owned_interp (project Parent (as_cfg early6))) (as_local early6 Parent).
Proof.
  pose proof early_termination_inv as Hinv.
  apply asep_at_inv in Hinv as (Hok & _ & _ & _ & HP).
  apply ticl_au in HP.
  eapply asep_auc_ret_empty with (P := live);
    [exact (erasable_project Parent _ (proj1 Hok))|reflexivity|apply asep_pred_ok_entails|exact HP].
Qed.

(* The completed side needs no live guard: this one is deliberately false. *)
Definition finished_guard : ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop := fun _ _ => False.
Lemma finished_guard_ok : asep_pred_ok finished_guard.
Proof. split; [intros t w H; contradiction|intros t u E w v Ew; reflexivity]. Qed.

Definition early_inv (s : AsepState) : Prop :=
  asep_at base_inv
    (entails (SSig * unit) true
      (TICL.Logic.Syntax.Cu Q_A (CNow (fun _ => True))
        (TICL.Logic.Syntax.CRet RC)))
    (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RP)) s.

Lemma early_inv_init : early_inv early6.
Proof.
  pose proof early_termination_inv as Hinv.
  apply asep_at_inv in Hinv as (Hok & _ & Hbase & _ & _).
  apply asep_at_intro;
    [exact Hok|exact Hbase|apply ticl_au; exact early_child_af|exact early_parent_ret].
Qed.

Lemma early_inv_closed : asep_closed early_inv.
Proof.
  intros s s' Hok Hinv Hstep.
  apply asep_at_inv in Hinv as (_ & _ & Hbase & HC & HP).
  apply ticl_au in HC.
  assert (Hlocal : asep_at base_inv
    (auc live (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RC)))
    (auc finished_guard (entails (SSig * unit) true (TICL.Logic.Syntax.CRet RP))) s).
  { apply asep_at_intro; [exact Hok|exact Hbase|exact HC|apply MatchA; exact HP]. }
  pose proof (asep_at_auc_ret_step base_inv live finished_guard RC RP s s'
    base_inv_closed (asep_pred_ok_entails _) finished_guard_ok Hlocal Hstep) as Hnext.
  apply asep_at_inv in Hnext as (Hok' & _ & Hbase' & HC' & HP').
  apply asep_at_intro; [exact Hok'|exact Hbase'|apply ticl_au; exact HC'|].
  inversion HP' as [t w HR|t w HN]; subst; [exact HR|].
  destruct HN as [HF _]; contradiction.
Qed.

Theorem early_parent_return_phase :
  asep_until_guard base_inv live finished_guard RC RP
    (owned_interp (as_cfg early6)) (as_global early6).
Proof.
  pose proof early_inv_init as Hinv.
  apply asep_at_inv in Hinv as (Hok & _ & Hbase & HC & HP).
  unfold asep_until_guard; right; right.
  apply (asep_sat_intro _ _ _ early6), asep_at_intro;
    [exact Hok|exact Hbase| |exact HP].
  unfold live; apply ticl_now; split; [exact I|eapply ticl_not_done; exact HC].
Qed.

Lemma early_not_live_live :
  ~ asep_sat base_inv live finished_guard
    (owned_interp (as_cfg early6)) (as_global early6).
Proof.
  intro Hsat; apply asep_sat_inv in Hsat as (s & _ & _ & _ & _ & _ & _ & HP).
  exact HP.
Qed.

Theorem early_until_ret :
  auc (asep_until_guard base_inv live finished_guard RC RP)
    (entails (SSig * unit) true (TICL.Logic.Syntax.CRet (asep_ret base_inv RC RP)))
    (owned_interp (as_cfg early6)) (as_global early6).
Proof.
  pose proof early_inv_init as Hinv.
  apply asep_at_inv in Hinv as (Hok & _ & Hbase & HC & HP).
  apply ticl_au in HC.
  apply asep_auc_ret_compose;
    [exact base_inv_closed|apply asep_pred_ok_entails|exact finished_guard_ok|].
  apply (asep_sat_intro _ _ _ early6), asep_at_intro;
    [exact Hok|exact Hbase|exact HC|apply MatchA; exact HP].
Qed.

End TerminationActiveRegression.


From TICL Require Import Utils.Execution Utils.Relations.
From examples Require Import CSL.Frame.Separation.

Module CommonEGActiveRegression.
#[local] Unset Universe Polymorphism.
Import AlwaysRegression.

Definition initial : AsepState :=
  {| as_cfg := c0; as_global := Pure; as_local := fun _ => Pure |}.

Lemma initial_ok : asep_state_ok initial.
Proof.
  split; [apply admissible_erasable, loops_admissible|].
  split; [constructor|intro i; constructor].
Qed.

(** One schedule position as a raw transition: emits and writes are moves of
    their owner, selections are moves without observations, and yields are
    stutters. *)
Lemma phase_run c n (v : pool sE Bn (S n)) g j a0 v0 tag0 ph :
  erasable c -> oc_pool c = mk_pool (S n) v g (Some j) ->
  in_phase a0 v0 tag0 ph (v $ j) -> fst (oc_heap c (g $ j)) a0 = Some v0 ->
  let c' := set_pool (phase_cfg (g $ j) a0 v0 tag0 ph c)
    (mk_pool (S n) (v @ j := phase_thread a0 v0 tag0 ph) g (phase_focus j ph)) in
  match ph with
  | PW => owned_move (g $ j) c (Some (CSLHeap (joined_heap c')))
      (Some (CSLHeap (joined_heap (project (g $ j) c')))) c'
  | PE => owned_move (g $ j) c (Some (CSLEmit (stamp (tag0, v0) (global_count c))))
      (Some (CSLEmit (stamp (tag0, v0) (oc_base c + oc_count c (g $ j))))) c'
  | PY => owned_stutter c c'
  end.
Proof.
  intros He Hp Hph Hcell; destruct ph; cbn in Hph |- *.
  - destruct Hph as [m Hm].
    exact (owned_move_heap c n v g j (inl1 (HWrite a0 v0) : sE unit) (fun _ => tE a0 v0 tag0) tt
      (phase_cfg (g $ j) a0 v0 tag0 PW c) He Hp (ex_intro _ m Hm)
      ltac:(cbn; rewrite Hcell; reflexivity)).
  - exact (owned_move_emit c n v g j (tag0, v0) (fun _ => tY a0 v0 tag0) He Hp (ex_intro _ 0 Hph)).
  - exact (owned_stutter_yield c n v g j (fun _ => Guard (denote (cloop a0 v0 tag0)))
      He Hp (ex_intro _ 0 Hph)).
Qed.

Definition pos_next (p : pos) (c : OwnedCfg) : OwnedCfg :=
  set_pool (pos_cfg p c) (pool_of (next_pos p)).

(** Yield positions are stutters; every other position is a move of its owner. *)
Definition pos_sel (p : pos) : option side :=
  match pos_phase p with Some PY => None | _ => Some (pos_owner p) end.

Definition pos_obs (p : pos) (c : OwnedCfg) :
    option (CSLObs (nat * nat)) * option (CSLObs (nat * nat)) :=
  match pos_phase p with
  | Some PW => (Some (CSLHeap (joined_heap (pos_next p c))),
      Some (CSLHeap (joined_heap (project (pos_owner p) (pos_next p c)))))
  | Some PE => let '(_, v, tag) := side_cell (pos_owner p) in
      (Some (CSLEmit (stamp (tag, v) (global_count c))),
       Some (CSLEmit (stamp (tag, v) (oc_base c + oc_count c (pos_owner p)))))
  | _ => (None, None)
  end.

Definition pos_stage (p : pos) (c : OwnedCfg) : Prop :=
  match pos_sel p with
  | None => owned_stutter c (pos_next p c)
  | Some i => owned_move i c (fst (pos_obs p c)) (snd (pos_obs p c)) (pos_next p c)
  end.

Lemma pos_stage_intro p c :
  oc_pool c = pool_of p -> erasable c -> cellC c -> cellP c -> pos_stage p c.
Proof.
  intros Hpool He Hc Hp; unfold cellC, cellP in Hc, Hp.
  assert (HWc : in_phase 1 1 1 PW (denote pc)) by (exists 0; apply cloop_unfold).
  assert (HWp : in_phase 2 8 0 PW (denote pp)) by (exists 0; apply cloop_unfold).
  assert (HGc : in_phase 1 1 1 PW GLc) by (exists 1; apply guard_equ_node, cloop_unfold).
  assert (HGp : in_phase 2 8 0 PW GLp) by (exists 1; apply guard_equ_node, cloop_unfold).
  destruct p; unfold pos_stage, pos_next;
    cbn [pool_of next_pos pos_sel pos_owner pos_obs pos_cfg pos_phase side_cell fst snd] in *.
  - exact (phase_run c 1 [denote pc; denote pp]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PW He Hpool HWp Hp).
  - exact (phase_run c 1 [denote pc; tE 2 8 0]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PE He Hpool (tE_in _ _ _) Hp).
  - exact (phase_run c 1 [denote pc; tY 2 8 0]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PY He Hpool (tY_in _ _ _) Hp).
  - exact (owned_move_select c 1 [denote pc; GLp]%vector [Child; Parent]%vector Fin.F1 He Hpool).
  - exact (phase_run c 1 [denote pc; GLp]%vector [Child; Parent]%vector Fin.F1
      1 1 1 PW He Hpool HWc Hc).
  - exact (owned_move_select c 1 [GLc; GLp]%vector [Child; Parent]%vector Fin.F1 He Hpool).
  - exact (phase_run c 1 [GLc; GLp]%vector [Child; Parent]%vector Fin.F1
      1 1 1 PW He Hpool HGc Hc).
  - exact (phase_run c 1 [tE 1 1 1; GLp]%vector [Child; Parent]%vector Fin.F1
      1 1 1 PE He Hpool (tE_in _ _ _) Hc).
  - exact (phase_run c 1 [tY 1 1 1; GLp]%vector [Child; Parent]%vector Fin.F1
      1 1 1 PY He Hpool (tY_in _ _ _) Hc).
  - exact (owned_move_select c 1 [GLc; GLp]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      He Hpool).
  - exact (phase_run c 1 [GLc; GLp]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PW He Hpool HGp Hp).
  - exact (phase_run c 1 [GLc; tE 2 8 0]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PE He Hpool (tE_in _ _ _) Hp).
  - exact (phase_run c 1 [GLc; tY 2 8 0]%vector [Child; Parent]%vector (Fin.FS Fin.F1)
      2 8 0 PY He Hpool (tY_in _ _ _) Hp).
Qed.

Lemma pos_stage_erasable p c : pos_stage p c -> erasable (pos_next p c).
Proof.
  unfold pos_stage; destruct (pos_sel p); [intros (_ & He & _)|intros (_ & He & _)]; exact He.
Qed.

Lemma pos_cells p c : cellC c -> cellP c -> cellC (pos_next p c) /\ cellP (pos_next p c).
Proof.
  unfold cellC, cellP, pos_next; cbn [oc_heap set_pool]; intros Hc Hp.
  destruct p; cbn [pos_cfg pos_phase pos_owner side_cell]; split;
    first [apply phase_cfg_own; assumption
          |rewrite phase_cfg_other by discriminate; assumption
          |assumption].
Qed.

Lemma run_S_snd n : snd (run (S n)) = pos_next (fst (run n)) (snd (run n)).
Proof.
  change (snd (let '(p, c) := run n in
    (next_pos p, set_pool (pos_cfg p c) (pool_of (next_pos p)))) =
    pos_next (fst (run n)) (snd (run n))).
  destruct (run n); reflexivity.
Qed.

Lemma run_inv n : erasable (snd (run n)) /\ cellC (snd (run n)) /\ cellP (snd (run n)).
Proof.
  induction n as [|n (He & Hc & Hp)].
  - split; [apply admissible_erasable, loops_admissible|split; reflexivity].
  - rewrite run_S_snd; split.
    + exact (pos_stage_erasable _ _ (pos_stage_intro _ _ (run_pool n) He Hc Hp)).
    + exact (pos_cells _ _ Hc Hp).
Qed.

Fixpoint fair_state (n : nat) : AsepState :=
  match n with
  | 0 => initial
  | S k =>
      let p := fst (run k) in
      let c := snd (run k) in
      match pos_sel p with
      | None => asep_restate (fair_state k) (pos_next p c)
      | Some i => asep_advance (fair_state k) i (fst (pos_obs p c)) (snd (pos_obs p c)) (pos_next p c)
      end
  end.

Definition fair_view_exec : Execution AsepState (option side) unit :=
  {| states := fair_state;
     selected := fun n => pos_sel (fst (run n));
     emitted := fun _ => tt |}.

Lemma fair_state_cfg n : as_cfg (fair_state n) = snd (run n).
Proof.
  destruct n; [reflexivity|]; rewrite run_S_snd; cbn [fair_state].
  destruct (pos_sel (fst (run n))); reflexivity.
Qed.

Lemma fair_step k : asep_run_step (pos_sel (fst (run k))) (fair_state k) tt (fair_state (S k)).
Proof.
  destruct (run_inv k) as (He & Hc & Hp).
  pose proof (pos_stage_intro _ _ (run_pool k) He Hc Hp) as H; unfold pos_stage in H.
  revert H; cbn [fair_state]; destruct (pos_sel (fst (run k))) as [i|]; intro H;
    cbn [asep_run_step].
  - apply asep_move_advance; rewrite fair_state_cfg; exact H.
  - apply asep_stutter_restate; rewrite fair_state_cfg; exact H.
Qed.

Definition seen (i : side) (w : World (writerE (CSLObs (nat * nat)))) : Prop :=
  match w with
  | Pure => True
  | Obs (Log (CSLHeap m)) _ =>
      match i with Child => m ≈ region 1 1 | Parent => m ≈ region 2 8 end
  | Obs (Log (CSLEmit e)) _ =>
      indexed_value e = match i with Child => (1, 1) | Parent => (0, 8) end
  | _ => False
  end.

Definition local_pred (i : side) :
  ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false (TICL.Logic.Syntax.CNow (seen i)).

Lemma projected_heap i c : joined_heap (project i c) = oc_heap c i.
Proof. exact (f_equal fst (owned_joined_state_project i c)). Qed.

Definition fair_resources (s : AsepState) : Prop :=
  oc_heap (as_cfg s) Child ≈ region 1 1 /\
  oc_heap (as_cfg s) Parent ≈ region 2 8.
Definition fair_inv (s : AsepState) : Prop :=
  asep_at fair_resources (local_pred Child) (local_pred Parent) s.

Lemma pos_regions p c :
  oc_heap c Child ≈ region 1 1 -> oc_heap c Parent ≈ region 2 8 ->
  oc_heap (pos_next p c) Child ≈ region 1 1 /\ oc_heap (pos_next p c) Parent ≈ region 2 8.
Proof.
  intros HC HP.
  pose proof (managed_heap_ext _ _ HC) as EC.
  pose proof (managed_heap_ext _ _ HP) as EP.
  destruct p;
    cbn [pos_next pos_cfg pos_phase pos_owner side_cell phase_cfg set_pool oc_heap
      set_heap side_upd side_eqb emit_cfg];
    rewrite ?EC, ?EP; split; try apply peq_refl; apply upd_region.
Qed.

Lemma pos_seen p c s i :
  oc_heap c Child ≈ region 1 1 -> oc_heap c Parent ≈ region 2 8 ->
  seen i (as_local s i) ->
  seen i (as_local (match pos_sel p with
    | None => asep_restate s (pos_next p c)
    | Some j => asep_advance s j (fst (pos_obs p c)) (snd (pos_obs p c)) (pos_next p c)
    end) i).
Proof.
  intros HC HP H; destruct (pos_regions p c HC HP) as [HC' HP'].
  destruct p, i;
    cbn [pos_sel pos_phase pos_owner pos_obs side_cell fst snd as_local asep_advance
      asep_restate side_eqb step_logs after_logs seen indexed_value];
    first [exact H|reflexivity|rewrite projected_heap; assumption].
Qed.

Lemma fair_view_exec_spec :
  (forall n, fair_inv (states fair_view_exec n)) /\
  (forall n, asep_run_step (selected fair_view_exec n) (states fair_view_exec n)
    (emitted fair_view_exec n) (states fair_view_exec (S n))).
Proof.
  apply (execution_invariant_steps asep_run_step fair_inv fair_view_exec).
  - apply asep_at_intro.
    + exact initial_ok.
    + split; apply peq_refl.
    + unfold local_pred; apply ticl_now; split; [exact I|constructor].
    + unfold local_pred; apply ticl_now; split; [exact I|constructor].
  - intros k Hinv; cbn [states selected emitted fair_view_exec] in *.
    apply asep_at_inv in Hinv as (Hok & _ & (HC & HP) & TC & TP).
    rewrite fair_state_cfg in HC, HP.
    pose proof (fair_step k) as HS.
    split; [exact HS|].
    assert (Hok' : asep_state_ok (fair_state (S k))).
    { revert HS; destruct (pos_sel (fst (run k))) as [j|]; intro HS; cbn [asep_run_step] in HS.
      - exact (asep_state_ok_frontier _ _ Hok (ex_intro _ j HS)).
      - exact (asep_state_ok_stutter _ _ Hok HS). }
    apply ticl_now in TC as [TC _]; apply ticl_now in TP as [TP _].
    assert (Hseen : forall i, seen i (as_local (fair_state (S k)) i)).
    { intro i; cbn [fair_state]; apply pos_seen; [exact HC|exact HP|destruct i; assumption]. }
    apply asep_at_intro.
    + exact Hok'.
    + unfold fair_resources; rewrite fair_state_cfg, run_S_snd; exact (pos_regions _ _ HC HP).
    + unfold local_pred; apply ticl_now; split;
        [apply Hseen|exact (proj2 (proj2 Hok') Child)].
    + unfold local_pred; apply ticl_now; split;
        [apply Hseen|exact (proj2 (proj2 Hok') Parent)].
Qed.

Lemma fair_view_exec_valid :
  execution_valid asep_run_step (eq initial) fair_view_exec.
Proof. split; [reflexivity|exact (proj2 fair_view_exec_spec)]. Qed.

Lemma fair_local_assertions n : fair_inv (fair_state n).
Proof. exact (proj1 fair_view_exec_spec n). Qed.

(** Each lineage moves infinitely often; yields are the only stutters. *)
Lemma run_recurrent i : infinitely (fun n => selected fair_view_exec n = Some i).
Proof.
  intro n; cbn [selected fair_view_exec].
  assert (H : exists k, pos_sel (Nat.iter k next_pos (fst (run n))) = Some i).
  { destruct i, (fst (run n));
      solve [exists 0; reflexivity | exists 1; reflexivity | exists 2; reflexivity
        | exists 3; reflexivity | exists 4; reflexivity | exists 5; reflexivity
        | exists 6; reflexivity]. }
  destruct H as [k Hk]; exists (k + n); split; [lia|].
  assert (Epos : fst (run (k + n)) = Nat.iter k next_pos (fst (run n))).
  { unfold run; rewrite Nat.iter_add.
    apply Nat.iter_swap_gen; intros [p c]; reflexivity. }
  rewrite Epos; exact Hk.
Qed.

Theorem common_visible_execution_eg :
  egc (asep_sat fair_resources (local_pred Child) (local_pred Parent))
    (owned_interp c0) Pure /\
  asep_sat fair_resources (egc (local_pred Child)) (egc (local_pred Parent))
    (owned_interp c0) Pure.
Proof.
  apply (asep_egc_run fair_resources (local_pred Child) (local_pred Parent) initial fair_view_exec).
  - apply asep_pred_ok_entails.
  - apply asep_pred_ok_entails.
  - exact fair_view_exec_valid.
  - exact fair_local_assertions.
  - exact run_recurrent.
Qed.

(** The original forked program has an infinite path. *)
Theorem loops_raw_eg :
  <( {run_nd (CBind (CFork pc) (fun _ => pp)) (hC ⊎ hP, (ctx0, 0))}, Pure |=L EG ⊤ )>.
Proof.
  apply (proj1 (fork_ticl pc (fun _ => pp) hC hP ctx0 0 _ Pure)).
  rewrite unfold_entails_eg.
  refine (egc_mono _ _ _ _ _ (proj1 common_visible_execution_eg)).
  intros t w Hs; apply ticl_now; split; [exact I|exact (proj1 (asep_sat_pred_ok _ _ _) _ _ Hs)].
Qed.
End CommonEGActiveRegression.


Module TransientActiveRegression.

Definition child : CProg unit := CEmit 1 1.
Definition parent : CProg unit :=
  CBind (CEmit 2 1) (fun _ =>
    CBind (CEmit 2 0) (fun _ => CoCSLSyntax.CRet tt)).
Definition cfg := init_owned child parent (region 1 3) (region 2 5) []%list 0.
Definition initial : AsepState :=
  {| as_cfg := cfg; as_global := Pure; as_local := fun _ => Pure |}.

Definition emit_head (payload : nat * nat) (k : thread sE Bn) : thread sE Bn :=
  Vis (inr1 (inr1 (inr1 (inr1 (Log payload)))) : CEff unit) (fun _ => k).
Definition tc := emit_head (1,1) (Ret tt).
Definition tp1 := emit_head (2,0) (Ret tt).
Definition tp0 := emit_head (2,1) tp1.

Lemma child_head : denote child ≅ tc.
Proof. exact (source_raw_emit_head 1 1 (fun _ => Ret tt)). Qed.
Lemma parent_head : denote parent ≅ tp0.
Proof.
  unfold parent, denote at 1; rewrite source_raw_bind, source_raw_emit_head.
  unfold tp0, emit_head at 1; apply vis_equ_node; intros [].
  rewrite source_raw_bind, source_raw_emit_head.
  unfold tp1, emit_head; apply vis_equ_node; intros [].
  rewrite source_raw_ret; reflexivity.
Qed.

Lemma initial_ok : asep_state_ok initial.
Proof.
  split.
  - apply admissible_erasable, admissible_intro;
      try apply managed_wf_preallocated; try (apply region_disj; lia);
      cbn [child parent component_ok prog_ok addr_ok]; repeat split; intros; exact I.
  - split; [constructor|intros []; constructor].
Qed.

(** The seven finite phases record existing raw transitions, not a scheduler.
    P2 and P5 return (stutters); P3 is the sole unfocused selection frontier. *)
Inductive phase := P0 | P1 | P2 | P3 | P4 | P5 | P6.
Definition c0 := init_owned_threads tc tp0 (region 1 3) (region 2 5) []%list 0.
Definition c1 := set_pool (emit_cfg c0 Parent)
  (mk_pool 2 [tc;tp1]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c2 := set_pool (emit_cfg c1 Parent)
  (mk_pool 2 [tc;Ret tt]%vector [Child;Parent]%vector (Some (Fin.FS Fin.F1))).
Definition c3 := set_pool c2 (mk_pool 1 [tc]%vector [Child]%vector None).
Definition c4 := set_pool c3 (mk_pool 1 [tc]%vector [Child]%vector (Some Fin.F1)).
Definition c5 := set_pool (emit_cfg c4 Child)
  (mk_pool 1 [Ret tt]%vector [Child]%vector (Some Fin.F1)).
Definition c6 := set_pool c5 (mk_pool 0 []%vector []%vector None).
Definition phase_cfg ph :=
  match ph with P0 => c0 | P1 => c1 | P2 => c2 | P3 => c3
  | P4 => c4 | P5 => c5 | P6 => c6 end.
Definition next ph :=
  match ph with P0 => P1 | P1 => P2 | P2 => P3 | P3 => P4
  | P4 => P5 | P5 => P6 | P6 => P6 end.
(** The lineage and observations of each phase's transition; [None] stutters. *)
Definition phase_obs ph : option (side * option (CSLObs (nat * nat)) * option (CSLObs (nat * nat))) :=
  match ph with
  | P0 => Some (Parent, Some (CSLEmit (stamp (2,1) 0)), Some (CSLEmit (stamp (2,1) 0)))
  | P1 => Some (Parent, Some (CSLEmit (stamp (2,0) 1)), Some (CSLEmit (stamp (2,0) 1)))
  | P3 => Some (Child, None, None)
  | P4 => Some (Child, Some (CSLEmit (stamp (1,1) 2)), Some (CSLEmit (stamp (1,1) 0)))
  | P2 | P5 | P6 => None
  end.
Definition emission (p : nat * nat) (n : nat) : World (writerE (CSLObs (nat * nat))) :=
  Obs (Log (CSLEmit (stamp p n))) tt.
Definition local_child ph : World (writerE (CSLObs (nat * nat))) :=
  match ph with P5 | P6 => emission (1,1) 0 | _ => Pure end.
Definition local_parent ph : World (writerE (CSLObs (nat * nat))) :=
  match ph with P0 => Pure | P1 => emission (2,1) 0 | _ => emission (2,0) 1 end.
Definition global_world ph : World (writerE (CSLObs (nat * nat))) :=
  match ph with P0 => Pure | P1 => emission (2,1) 0
  | P5 | P6 => emission (1,1) 2 | _ => emission (2,0) 1 end.

Definition phase_view (ph : phase) : AsepState :=
  {| as_cfg := phase_cfg ph; as_global := global_world ph;
     as_local := fun i => match i with Child => local_child ph | Parent => local_parent ph end |}.

Lemma cfg_equ_c0 : owned_equ cfg c0.
Proof.
  split.
  - apply tp_equ_mk; split.
    + intros j; dependent destruction j; [exact child_head|].
      dependent destruction j; [exact parent_head|inversion j].
    + split; reflexivity.
  - repeat split; intros []; reflexivity.
Qed.

Lemma phase_step ph : erasable (phase_cfg ph) -> ph <> P6 ->
  match phase_obs ph with
  | None => owned_stutter (phase_cfg ph) (phase_cfg (next ph))
  | Some (i, og, ol) => owned_move i (phase_cfg ph) og ol (phase_cfg (next ph))
  end.
Proof.
  intros He Hl; destruct ph; try contradiction; cbn [phase_obs phase_cfg next] in He |- *.
  - exact (owned_move_emit c0 1 [tc;tp0]%vector [Child;Parent]%vector (Fin.FS Fin.F1)
      (2,1) (fun _ => tp1) He eq_refl ltac:(exists 0; reflexivity)).
  - exact (owned_move_emit c1 1 [tc;tp1]%vector [Child;Parent]%vector (Fin.FS Fin.F1)
      (2,0) (fun _ => Ret tt) He eq_refl ltac:(exists 0; reflexivity)).
  - exact (owned_stutter_ret c2 1 [tc;Ret tt]%vector [Child;Parent]%vector (Fin.FS Fin.F1)
      He eq_refl ltac:(exists 0; reflexivity)).
  - exact (owned_move_select c3 0 [tc]%vector [Child]%vector Fin.F1 He eq_refl).
  - exact (owned_move_emit c4 0 [tc]%vector [Child]%vector Fin.F1
      (1,1) (fun _ => Ret tt) He eq_refl ltac:(exists 0; reflexivity)).
  - exact (owned_stutter_ret c5 0 [Ret tt]%vector [Child]%vector Fin.F1
      He eq_refl ltac:(exists 0; reflexivity)).
Qed.

Lemma phase_erasable ph : erasable (phase_cfg ph).
Proof.
  assert (H : forall p, erasable (phase_cfg p) -> p <> P6 -> erasable (phase_cfg (next p))).
  { intros p He Hl; pose proof (phase_step p He Hl) as S.
    destruct p; try contradiction; cbn [phase_obs] in S; exact (proj1 (proj2 S)). }
  pose proof (erasable_equ _ _ cfg_equ_c0 (proj1 initial_ok)) as e0.
  pose proof (H P0 e0 ltac:(discriminate)) as e1.
  pose proof (H P1 e1 ltac:(discriminate)) as e2.
  pose proof (H P2 e2 ltac:(discriminate)) as e3.
  pose proof (H P3 e3 ltac:(discriminate)) as e4.
  pose proof (H P4 e4 ltac:(discriminate)) as e5.
  pose proof (H P5 e5 ltac:(discriminate)) as e6.
  destruct ph; assumption.
Qed.

Lemma phase_view_step ph : ph <> P6 ->
  asep_run_step (option_map (fun x => fst (fst x)) (phase_obs ph))
    (phase_view ph) tt (phase_view (next ph)).
Proof.
  intro Hl; pose proof (phase_step ph (phase_erasable ph) Hl) as S.
  destruct ph; try contradiction; cbn [phase_obs option_map fst asep_run_step] in S |- *.
  all: try (eexists _, _);
    (split; [exact S|split; [reflexivity|]]);
    first [split; reflexivity|intros []; reflexivity].
Qed.

(** Every raw move from a phase is that phase's transition, after the
    returns of P2 and P5. *)
Lemma phase_move ph i og ol c' : owned_move i (phase_cfg ph) og ol c' ->
  exists ph', (ph' = ph \/ next ph = ph' /\ phase_obs ph = None) /\
    phase_obs ph' = Some (i, og, ol) /\
    owned_stutter (phase_cfg (next ph')) c'.
Proof.
  intro M; pose proof (phase_erasable ph) as He.
  destruct ph; cbn [phase_cfg] in M, He.
  - destruct (owned_move_emit_inv c0 1 [tc;tp0]%vector [Child;Parent]%vector (Fin.FS Fin.F1)
      (2,1) (fun _ => tp1) i og ol c' He eq_refl ltac:(exists 0; reflexivity) M)
      as (-> & -> & -> & S).
    exists P0; split; [left; reflexivity|split; [reflexivity|exact S]].
  - destruct (owned_move_emit_inv c1 1 [tc;tp1]%vector [Child;Parent]%vector (Fin.FS Fin.F1)
      (2,0) (fun _ => Ret tt) i og ol c' He eq_refl ltac:(exists 0; reflexivity) M)
      as (-> & -> & -> & S).
    exists P1; split; [left; reflexivity|split; [reflexivity|exact S]].
  - pose proof (phase_step P2 He ltac:(discriminate)) as S23.
    cbn [phase_obs phase_cfg next] in S23.
    pose proof (owned_move_stutter_l _ _ _ _ _ _ (owned_stutter_sym _ _ He S23) M) as M3.
    destruct (owned_move_select_single_inv c3 [tc]%vector [Child]%vector i og ol c'
      (phase_erasable P3) eq_refl M3) as (-> & -> & -> & S).
    exists P3; split; [right; split; reflexivity|split; [reflexivity|exact S]].
  - destruct (owned_move_select_single_inv c3 [tc]%vector [Child]%vector i og ol c'
      He eq_refl M) as (-> & -> & -> & S).
    exists P3; split; [left; reflexivity|split; [reflexivity|exact S]].
  - destruct (owned_move_emit_inv c4 0 [tc]%vector [Child]%vector Fin.F1
      (1,1) (fun _ => Ret tt) i og ol c' He eq_refl ltac:(exists 0; reflexivity) M)
      as (-> & -> & -> & S).
    exists P4; split; [left; reflexivity|split; [reflexivity|exact S]].
  - pose proof (phase_step P5 He ltac:(discriminate)) as S56.
    cbn [phase_obs phase_cfg next] in S56.
    exfalso; apply (owned_move_terminal c6 i og ol c' (phase_erasable P6) eq_refl).
    exact (owned_move_stutter_l _ _ _ _ _ _ (owned_stutter_sym _ _ He S56) M).
  - exfalso; exact (owned_move_terminal c6 i og ol c' He eq_refl M).
Qed.

Definition phase_inv (s : AsepState) : Prop := exists ph,
  owned_stutter (phase_cfg ph) (as_cfg s) /\
  as_local s Child = local_child ph /\
  as_local s Parent = local_parent ph /\
  as_global s = global_world ph.

Lemma phase_inv_init : phase_inv initial.
Proof.
  exists P0; split; [|repeat split; reflexivity].
  apply owned_stutter_equ; [exact (phase_erasable P0)|symmetry; exact cfg_equ_c0].
Qed.

Lemma phase_inv_closed : asep_closed phase_inv.
Proof.
  intros s s' _ (ph & S0 & EC & EP & EW) [(Hst & EW' & EL)|(i & og & ol & M & EW' & ELi & ELo)].
  - exists ph; split; [exact (owned_stutter_trans _ _ _ S0 Hst)|].
    rewrite EW', !EL; auto.
  - destruct (phase_move ph i og ol (as_cfg s') (owned_move_stutter_l _ _ _ _ _ _ S0 M))
      as (ph' & Hph & Hobs & S1).
    exists (next ph'); split; [exact S1|].
    destruct Hph as [Hph|[Hph Hnone]]; subst ph';
      destruct ph; cbn [phase_obs next] in *; try discriminate;
      injection Hobs as <- <- <-;
      cbn [other step_logs after_logs] in ELi, ELo;
      repeat split; first [exact ELi|rewrite EW', EW; reflexivity
        |rewrite ELi, EC; reflexivity|rewrite ELi, EP; reflexivity
        |rewrite ELo, EC; reflexivity|rewrite ELo, EP; reflexivity].
Qed.

Definition seen (payload : nat * nat) (w : World (writerE (CSLObs (nat * nat)))) : Prop :=
  match w with Obs (Log (CSLEmit e)) _ => indexed_value e = payload | _ => False end.
Definition endpoint (payload : nat * nat) :
  ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  entails (SSig * unit) false (CNow (seen payload)).

Lemma phase_inv_inv s : phase_inv s -> exists ph,
  owned_stutter (phase_cfg ph) (as_cfg s) /\
  as_local s Child = local_child ph /\
  as_local s Parent = local_parent ph /\
  as_global s = global_world ph /\
  (endpoint (1,1) (owned_interp (project Child (as_cfg s))) (as_local s Child)
    <-> ph = P5 \/ ph = P6) /\
  (endpoint (2,1) (owned_interp (project Parent (as_cfg s))) (as_local s Parent)
    <-> ph = P1).
Proof.
  intros (ph & E & EC & EP & EW).
  exists ph; refine (conj E (conj EC (conj EP (conj EW (conj _ _))))).
  - unfold endpoint; rewrite ticl_now, EC.
    destruct ph; cbn [local_child seen emission indexed_value]; split.
    all: try (intros [H _]; contradiction).
    all: try solve [intros [H|H]; discriminate].
    all: try solve [intro H; auto].
    all: intro H; split; [reflexivity|constructor].
  - unfold endpoint; rewrite ticl_now, EP.
    destruct ph; cbn [local_parent seen emission indexed_value]; split.
    all: try solve [intros [H _]; contradiction].
    all: try solve [intros [H _]; discriminate].
    all: try solve [intro H; discriminate].
    all: try solve [intro H; reflexivity].
    all: intro H; split; [reflexivity|constructor].
Qed.

Theorem parent_progress_remembered (s : AsepState) :
  phase_inv s ->
  endpoint (1,1) (owned_interp (project Child (as_cfg s))) (as_local s Child) ->
  oc_count (as_cfg s) Parent = 2 /\
  entails (SSig * unit) false
    (CNow (fun w => w = emission (2,0) 1))
    (owned_interp (project Parent (as_cfg s))) (as_local s Parent) /\
  ~ endpoint (2,1) (owned_interp (project Parent (as_cfg s))) (as_local s Parent).
Proof.
  intros Hinv Hchild.
  destruct (phase_inv_inv s Hinv) as (ph & E & _ & EP & _ & HC & HP).
  apply HC in Hchild.
  pose proof E as ((_ & _ & _ & _ & Ecount) & _).
  split.
  - destruct Hchild as [Hphase|Hphase]; subst ph; rewrite <- Ecount; reflexivity.
  - split.
    + apply ticl_now; rewrite EP.
      destruct Hchild as [Hphase|Hphase]; subst ph; split;
        [reflexivity|constructor|reflexivity|constructor].
    + intro Hparent; apply HP in Hparent; subst ph.
      destruct Hchild; discriminate.
Qed.

Lemma initial_local_state i t h ctx base focused :
  joined_state (init_local_thread i t h ctx base focused) = (h,(ctx,base)).
Proof.
  destruct i.
  - change ((h ⊎ managed_empty,(ctx,base + 0 + 0)) = (h,(ctx,base))).
    replace (base + 0 + 0) with base by lia; f_equal; apply managed_heap_ext.
    split; intro x; cbn; unfold hunion;
      [destruct (fst h x)|destruct (snd h x)]; reflexivity.
  - change ((managed_empty ⊎ h,(ctx,base + 0 + 0)) = (h,(ctx,base))).
    replace (base + 0 + 0) with base by lia; f_equal; apply managed_heap_ext.
    split; intro x; reflexivity.
Qed.

Theorem child_local_af :
  entails (SSig * unit) false
    (Cu Q_A (CNow (fun _ => True)) (CNow (seen (1,1))))
    (owned_interp (project Child cfg)) Pure.
Proof.
  rewrite (owned_interp_equ _ _
    (project_init_child child parent (region 1 3) (region 2 5) []%list 0)).
  change (entails (SSig * unit) false
    (Cu Q_A (CNow (fun _ => True)) (CNow (seen (1,1))))
    (interp_schedule_nd sh 1 [denote child]%vector None
      (joined_state (init_local_thread Child (denote child) (region 1 3) []%list 0 false))) Pure).
  rewrite initial_local_state.
  apply (proj2 (au_csl_nd_select (b:=false) 0 [denote child]%vector (region 1 3) []%list 0 Pure
    (CNow (fun _ => True)) (CNow (seen (1,1))))).
  right; split.
  - change (True /\ not_done (Pure : World (writerE (CSLObs (nat * nat))))); split; constructor.
  - intro j; dependent destruction j; [|inversion j].
  change (entails (SSig * unit) false
    (Cu Q_A (CNow (fun _ => True)) (CNow (seen (1,1))))
    (interp_schedule_nd sh 1
      ([Ret tt]%vector @ Fin.F1 := (denote_flow (CEmit 1 1) >>= fun _ => Ret tt))
      (Some Fin.F1) (own 1 3 []%list 0)) Pure).
  rewrite (interp_nd_source_emit_log 0 [Ret tt]%vector Fin.F1 1 1
    (fun _ => Ret tt) (region 1 3) []%list 0).
  apply (af_log (b:=false)); [constructor|].
  cleft; change (seen (1,1) (emission (1,1) 0) /\ not_done (emission (1,1) 0)).
  split; [reflexivity|constructor].
Qed.

Theorem parent_local_af :
  entails (SSig * unit) false
    (Cu Q_A (CNow (fun _ => True)) (CNow (seen (2,1))))
    (owned_interp (project Parent cfg)) Pure.
Proof.
  rewrite (owned_interp_equ _ _
    (project_init_parent child parent (region 1 3) (region 2 5) []%list 0)).
  change (entails (SSig * unit) false
    (Cu Q_A (CNow (fun _ => True)) (CNow (seen (2,1))))
    (interp_schedule_nd sh 1
      ([Ret tt]%vector @ Fin.F1 := (denote_flow parent >>= fun _ => Ret tt))
      (Some Fin.F1)
      (joined_state (init_local_thread Parent (denote parent) (region 2 5) []%list 0 true))) Pure).
  rewrite initial_local_state.
  unfold parent.
  rewrite (interp_nd_source_bind 0 [Ret tt]%vector Fin.F1
    (CEmit 2 1) (fun _ => CBind (CEmit 2 0) (fun _ => CoCSLSyntax.CRet tt))
    (fun _ => Ret tt) (own 2 5 []%list 0)).
  rewrite (interp_nd_source_emit_log 0 [Ret tt]%vector Fin.F1 2 1
    (fun flow => match flow with None => Ret tt | Some _ =>
      denote_flow (CBind (CEmit 2 0) (fun _ => CoCSLSyntax.CRet tt)) >>= fun _ => Ret tt end)
    (region 2 5) []%list 0).
  apply (af_log (b:=false)); [constructor|].
  cleft; change (seen (2,1) (emission (2,1) 0) /\ not_done (emission (2,1) 0)).
  split; [reflexivity|constructor].
Qed.

Lemma no_current_pair (s : AsepState) :
  ~ asep_at phase_inv (endpoint (1,1)) (endpoint (2,1)) s.
Proof.
  intro Hinv; apply asep_at_inv in Hinv as (_ & _ & Hphase & HC & HP).
  destruct (phase_inv_inv s Hphase) as (ph & _ & _ & _ & _ & HCphase & HPphase).
  apply HCphase in HC; apply HPphase in HP; subst ph.
  destruct HC; discriminate.
Qed.

Lemma separated_endpoint_impossible t w :
  ~ asep_sat phase_inv (endpoint (1,1)) (endpoint (2,1)) t w.
Proof.
  intro Hsat; apply asep_sat_inv in Hsat as (s & _ & _ & Hok & _ & HI & HC & HP).
  apply (no_current_pair s), asep_at_intro; assumption.
Qed.

Theorem no_global_ef_separated_transient_endpoints :
  ~ euc (entails (SSig * unit) false (CNow (fun _ => True)))
      (asep_sat phase_inv (endpoint (1,1)) (endpoint (2,1)))
      (owned_interp cfg) Pure.
Proof.
  intro H; apply euc_endpoint_exists in H as (t & w & HE).
  exact (separated_endpoint_impossible t w HE).
Qed.

End TransientActiveRegression.

Module AsyncNextRegression.
Definition cfg : OwnedCfg := set_pool OperationalNextRegression.cfg
  (mk_pool 2 [denote (CWrite 1 4);denote (CWrite 2 6)]%vector
    [Child;Parent]%vector None).
Definition initial : AsepState :=
  {| as_cfg := cfg; as_global := Pure; as_local := fun _ => Pure |}.
Definition yielding := init_owned (CWrite 1 4)
  (CBind CYield (fun _ => CWrite 2 6))
  (region 1 3) (region 2 5) []%list 0.
Lemma yielding_admitted : admissible (CWrite 1 4)
  (CBind CYield (fun _ => CWrite 2 6))
  (region 1 3) (region 2 5) []%list 0.
Proof.
  apply admissible_intro; try apply managed_wf_preallocated;
    try (apply region_disj; discriminate); cbn; repeat split;
      try exact I; try discriminate; intros _; discriminate.
Qed.
Lemma yielding_stutter : owned_stutter yielding cfg.
Proof.
  refine (owned_stutter_yield yielding 1
    [denote (CWrite 1 4);denote (CBind CYield (fun _ => CWrite 2 6))]%vector
    [Child;Parent]%vector (Fin.FS Fin.F1) (fun _ => denote (CWrite 2 6))
    _ eq_refl _).
  { apply admissible_erasable, yielding_admitted. }
  exists 0; change (denote (CBind CYield (fun _ => CWrite 2 6)) ≅
    Vis (inl1 Yield : CEff unit) (fun _ => denote (CWrite 2 6))).
  unfold denote at 1; rewrite source_raw_bind; exact (source_raw_yield_head _).
Qed.
Lemma initial_ok : asep_state_ok initial.
Proof.
  split; [exact (proj1 (proj2 yielding_stutter))|split; [constructor|intro i; constructor]].
Qed.
Local Abbreviation Pred := (ctreeW (CSLObs (nat * nat)) Bn (SSig * unit) ->
  World (writerE (CSLObs (nat * nat))) -> Prop).
Definition guard : Pred := entails (SSig * unit) false (CNow (fun _ => True)).
Definition post (i v : nat) : SSig * unit -> World (writerE (CSLObs (nat * nat))) -> Prop :=
  fun '(s,_) _ => csl_memory s ≈ region i v /\ snd s = ([]%list,0).
Definition target (i v : nat) : Pred := entails (SSig * unit) true
  (Cx Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (post i v))).
Lemma local_run i : owned_interp (project i cfg) ~
  interp_schedule_nd sh 1
    [denote (match i with Child => CWrite 1 4 | Parent => CWrite 2 6 end)]%vector
    None (match i with Child => own 1 3 []%list 0 | Parent => own 2 5 []%list 0 end).
Proof.
  unfold owned_interp; rewrite owned_joined_state_project; destruct i; reflexivity.
Qed.
Lemma focused_write i a v :
  anc guard (entails (SSig * unit) true (TICL.Logic.Syntax.CRet (post i v)))
    (interp_schedule_nd sh 1 [denote (CWrite i v)]%vector (Some Fin.F1)
      (own i a []%list 0)) Pure.
Proof.
  change (target i v (interp_schedule_nd sh 1 [denote (CWrite i v)]%vector
    (Some Fin.F1) (own i a []%list 0)) Pure).
  unfold target.
  change ([denote (CWrite i v)]%vector) with
    (([Ret tt]%vector : pool sE Bn 1) @ Fin.F1 := denote (CWrite i v)).
  unfold denote, own, region; rewrite interp_nd_source_write_present.
  2: { cbn; rewrite hsingle_eq; discriminate. }
  apply (ax_log (b:=true)); [constructor|].
  rewrite (interp_schedule_nd_ret sh) by reflexivity.
  rewrite (interp_schedule_nd_empty sh).
  apply ret_ret; [constructor|].
  split; [apply upd_region|reflexivity].
Qed.
Lemma unfocused_write i a v : anc guard (target i v)
  (interp_schedule_nd sh 1 [denote (CWrite i v)]%vector None (own i a []%list 0)) Pure.
Proof.
  change (entails (SSig * unit) true
    (Cx Q_A (CNow (fun _ => True))
      (Cx Q_A (CNow (fun _ => True)) (TICL.Logic.Syntax.CRet (post i v))))
    (interp_schedule_nd sh 1 [denote (CWrite i v)]%vector None (own i a []%list 0)) Pure).
  rewrite interp_schedule_nd_select.
  apply (an_brS (b:=true) _ _ Fin.F1); split.
  - csplit; auto with ticl.
  - intro j; dependent destruction j; [ticl_normalize; exact (focused_write i a v)|inversion j].
Qed.
Lemma local_next i : anc guard
  (match i with Child => target 1 4 | Parent => target 2 6 end)
  (owned_interp (project i cfg)) Pure.
Proof.
  destruct i.
  all: eapply asep_pred_transport;
      [apply asep_pred_ok_anc; apply asep_pred_ok_entails
      |symmetry; apply local_run|].
  all: apply unfocused_write.
Qed.
Lemma pair_next :
  anc guard (target 1 4) (owned_interp (project Child cfg)) Pure /\
  anc guard (target 2 6) (owned_interp (project Parent cfg)) Pure.
Proof. split; [exact (local_next Child)|exact (local_next Parent)]. Qed.
Example asynchronous_AN :
  anc (asep_sat (fun _ => True) guard guard)
    (fun t w => asep_sat (fun _ => True) (target 1 4) guard t w \/
      asep_sat (fun _ => True) guard (target 2 6) t w)
    (owned_interp cfg) Pure.
Proof.
  apply asep_anc_compose; try apply asep_pred_ok_entails.
  - exact asep_closed_true.
  - destruct pair_next as [HC HP].
    apply (asep_sat_intro _ _ _ initial), asep_at_intro;
      [exact initial_ok|exact I|exact HC|exact HP].
Qed.
(** Each lineage's own runner takes a live step. *)
Example asynchronous_AN_split :
  anc guard guard (owned_interp (project Child cfg)) Pure /\
  anc guard guard (owned_interp (project Parent cfg)) Pure.
Proof.
  assert (Hglobal : anc guard guard (owned_interp cfg) Pure).
  { destruct asynchronous_AN as (Hnow & Hcan & Hnext).
    split; [apply ticl_now; split; [constructor|exact (proj1 (asep_sat_pred_ok _ _ _) _ _ Hnow)]|].
    split; [exact Hcan|].
    intros t' w' HT; apply ticl_now; split; [constructor|].
    destruct (Hnext _ _ HT) as [H|H]; exact (proj1 (asep_sat_pred_ok _ _ _) _ _ H). }
  assert (Hlive : forall i, exists u v,
    ktrans (owned_interp (project i (as_cfg initial))) (as_local initial i) u v /\ not_done v).
  { intro i; destruct (local_next i) as (_ & (u & v & HT) & HN); exists u, v; split; [exact HT|].
    destruct i; exact (proj1 (asep_pred_ok_entails _) _ _ (HN _ _ HT)). }
  exact (asep_anc_split (fun _ => True) guard guard guard guard guard guard initial
    asep_closed_true (asep_pred_ok_entails _) (asep_pred_ok_entails _) (asep_pred_ok_entails _)
    (asep_entails_live _ _) (asep_entails_live _ _) (asep_entails_live _ _) (asep_entails_live _ _)
    (fun t u w H => H) (fun t u w H => H) initial_ok I (Hlive Child) (Hlive Parent) Hglobal).
Qed.
Example asynchronous_EN :
  enc (asep_sat (fun _ => True) guard guard)
    (fun t w => asep_sat (fun _ => True) (target 1 4) guard t w \/
      asep_sat (fun _ => True) guard (target 2 6) t w)
    (owned_interp cfg) Pure.
Proof.
  apply asep_enc_compose; try apply asep_pred_ok_entails.
  - exact asep_closed_true.
  - apply (asep_sat_intro _ _ _ initial), asep_at_intro; [exact initial_ok|exact I| |].
    + destruct (local_next Child) as (HG & (u & v & HT) & HN).
      split; [exact HG|exists u,v; split; [exact HT|apply HN; exact HT]].
    + destruct (local_next Parent) as (HG & (u & v & HT) & HN).
      split; [exact HG|exists u,v; split; [exact HT|apply HN; exact HT]].
Qed.
Lemma local_target_false i :
  ~ (match i with Child => target 1 4 | Parent => target 2 6 end)
      (owned_interp (project i cfg)) Pure.
Proof.
  destruct i; unfold target; rewrite local_run;
    rewrite interp_schedule_nd_select;
    rewrite (an_brS (b:=true) _ _ Fin.F1);
    intros (_ & H); specialize (H Fin.F1);
    apply ticl_ret in H as (x & HR & Hd & Hs & HN).
  - destruct (focused_write 1 3 4) as (_ & (u & v & HT) & HP).
    assert (Hv : not_done v) by (eapply ticl_not_done; exact (HP _ _ HT)).
    specialize (HN _ _ HT); inversion HN; subst; inversion Hv.
  - destruct (focused_write 2 5 6) as (_ & (u & v & HT) & HP).
    assert (Hv : not_done v) by (eapply ticl_not_done; exact (HP _ _ HT)).
    specialize (HN _ _ HT); inversion HN; subst; inversion Hv.
Qed.
Lemma retained_foreign_excludes_targets t w (s : AsepState) :
  ktrans (owned_interp cfg) Pure t w -> not_done w ->
  asep_frontier initial s -> t ~ owned_interp (as_cfg s) -> w = as_global s ->
  (owned_interp (project Child (as_cfg s)) ~ owned_interp (project Child cfg) /\
     as_local s Child = Pure \/
   owned_interp (project Parent (as_cfg s)) ~ owned_interp (project Parent cfg) /\
     as_local s Parent = Pure) ->
  ~ asep (local_obligation Child (target 1 4) s)
      (local_obligation Parent (target 2 6) s) (joined_heap (as_cfg s)).
Proof.
  intros HT Hw Hfront Et Ew Hforeign HI.
  pose proof (asep_closed_frontier (fun _ => True) initial s
    asep_closed_true initial_ok I Hfront) as [Hok _].
  apply (proj1 (asep_local_pinned s _ _ (proj1 (proj1 Hok)))) in HI.
  destruct Hforeign as [[E W]|[E W]], HI as [TC TP].
  - apply (local_target_false Child).
    rewrite W in TC.
    eapply asep_pred_transport; [apply asep_pred_ok_entails|exact E|exact TC].
  - apply (local_target_false Parent).
    rewrite W in TP.
    eapply asep_pred_transport; [apply asep_pred_ok_entails|exact E|exact TP].
Qed.
Example global_next_retains_failed_target t w :
  ktrans (owned_interp cfg) Pure t w -> not_done w ->
  exists s, asep_frontier initial s /\ t ~ owned_interp (as_cfg s) /\
    w = as_global s /\
    ~ asep (local_obligation Child (target 1 4) s)
        (local_obligation Parent (target 2 6) s) (joined_heap (as_cfg s)).
Proof.
  intros HT Hw.
  destruct (asep_visible_forward_owner initial t w initial_ok HT Hw)
    as (s & u & i & Hfront & Et & Ew & HC).
  exists s; split; [exact Hfront|split; [exact Et|split; [exact Ew|]]].
  eapply retained_foreign_excludes_targets;
    [exact HT|exact Hw|exact Hfront|exact Et|exact Ew|].
  destruct i; [right|left]; exact (proj2 (proj2 HC)).
Qed.
End AsyncNextRegression.
