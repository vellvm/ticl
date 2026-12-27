From Stdlib Require Import Fin Vector Program.Equality Morphisms.
From Coinduction Require Import all.
From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.Yield
  CTree.Events.State
  CTree.Events.Writer
  CTree.Interp.Yield.Mod
  Utils.Vectors.

Import CoindNotations VectorNotations.
Local Open Scope monad_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.

Generalizable All Variables.

(** * Pools up to [equ] *)
Section PoolEqu.
  Context {E B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).

  Definition pool_equ {n : nat} (v1 v2 : pool E B n) : Prop :=
    forall i, (v1 $ i) ≅ (v2 $ i).

  Lemma pool_equ_refl {n} (v : pool E B n) : pool_equ v v.
  Proof. intro j; reflexivity. Qed.

  Lemma replace_pool_equ {n} (v1 v2 : pool E B n) (i : Fin.t n)
        (t1 t2 : thread E B) :
    pool_equ v1 v2 ->
    t1 ≅ t2 ->
    pool_equ (v1 @ i := t1) (v2 @ i := t2).
  Proof.
    intros Hv Ht.
    exact (vector_replace_pointwise (fun a b : thread E B => a ≅ b)
      v1 v2 i t1 t2 (fun j _ => Hv j) Ht).
  Qed.

  Lemma remove_pool_equ {n} (v1 v2 : pool E B (S n)) (i : Fin.t (S n)) :
    pool_equ v1 v2 ->
    pool_equ (v1 -- i) (v2 -- i).
  Proof.
    intros Hv.
    exact (vector_remove_pointwise (fun a b : thread E B => a ≅ b) v1 v2 i
             (fun j _ => Hv j)).
  Qed.

  Lemma cons_pool_equ {n} (t1 t2 : thread E B) (v1 v2 : pool E B n) :
    t1 ≅ t2 ->
    pool_equ v1 v2 ->
    pool_equ ((t1 :: v1)%vector) ((t2 :: v2)%vector).
  Proof.
    exact (vector_cons_pointwise (fun a b : thread E B => a ≅ b) t1 t2 v1 v2).
  Qed.

  Lemma remove_replace_pool_equ {n} (v : pool E B (S n)) (i : Fin.t (S n))
        (a : thread E B) :
    pool_equ ((v @ i := a) -- i) (v -- i).
  Proof.
    refine (vector_remove_pointwise (fun a b : thread E B => a ≅ b) (v @ i := a) v i _).
    intros j Hij.
    rewrite Vector.nth_replace_neq by congruence. reflexivity.
  Qed.

  Lemma schedule_policy_no_focus_observe n (v : pool E B (S n)) st :
    observe (schedule_policy sch (S n) v None st) =
    observe (match sched_arity sch n st as a return
              (Fin.t (S a) -> Fin.t (S n) * sched_state sch) -> completed E B with
            | 0 => fun pick => let '(i, st') := pick Fin.F1 in
                Vis (inr1 (Scheduled (slot_index i)))
                  (fun _ => schedule_policy sch (S n) v (Some i) st')
            | S a => fun pick => Br (subevent _ (branchn (S (S a))))
                (fun x => let '(i, st') := pick x in
                  Vis (inr1 (Scheduled (slot_index i)))
                    (fun _ => schedule_policy sch (S n) v (Some i) st'))
            end (sched_pick sch n st)).
  Proof. reflexivity. Qed.

  Lemma schedule_policy_pool_proper n (v w : pool E B n) focus (st : sched_state sch) :
    pool_equ v w ->
    schedule_policy sch n v focus st ≅ schedule_policy sch n w focus st.
  Proof.
    revert n v w focus st.
    __coinduction_equ R CH.
    intros n v w focus st Hvw.
    destruct focus as [i |].
    - destruct n as [| n']; [ inversion i |].
      pose proof (Hvw i) as Hi.
      assert (Hgo : go (observe (v $ i)) ≅ go (observe (w $ i))).
      { rewrite <- !ctree_eta. exact Hi. }
      rewrite (ctree_eta (schedule_policy sch (S n') v (Some i) st)).
      rewrite (ctree_eta (schedule_policy sch (S n') w (Some i) st)).
      destruct (observe (v $ i)) as [r | | t | g | Y e k | Y c k] eqn:Hv;
      destruct (observe (w $ i)) as [r2 | | t2 | g2 | Y2 e2 k2 | Y2 c2 k2] eqn:Hw;
        try (step in Hgo; cbn -[Monad.bind] in Hgo; inversion Hgo; fail).
      + destruct r, r2.
        rewrite (schedule_policy_focused_ret sch n' v i st Hv).
        rewrite (schedule_policy_focused_ret sch n' w i st Hw).
        cbn -[Monad.bind]. constructor. apply CH. apply remove_pool_equ. exact Hvw.
      + rewrite (schedule_policy_focused_stuck sch n' v i st Hv).
        rewrite (schedule_policy_focused_stuck sch n' w i st Hw).
        cbn -[Monad.bind]. constructor.
      + apply equ_step_inv in Hgo.
        rewrite (schedule_policy_focused_step sch n' v i t st Hv).
        rewrite (schedule_policy_focused_step sch n' w i t2 st Hw).
        cbn -[Monad.bind]. constructor. apply CH.
        apply replace_pool_equ. exact Hvw. exact Hgo.
      + apply equ_guard_inv in Hgo.
        rewrite (schedule_policy_focused_guard sch n' v i g st Hv).
        rewrite (schedule_policy_focused_guard sch n' w i g2 st Hw).
        cbn -[Monad.bind]. constructor. apply CH.
        apply replace_pool_equ. exact Hvw. exact Hgo.
      + pose proof (equ_vis_invT _ _ _ _ Hgo) as HY; subst Y2.
        pose proof (equ_vis_invE _ _ _ _ Hgo) as [He Hke]; subst e2.
        destruct e as [yld | [frk | usr]].
        * destruct yld.
          rewrite (schedule_policy_focused_yield sch n' v i k st Hv).
          rewrite (schedule_policy_focused_yield sch n' w i k2 st Hw).
          cbn -[Monad.bind]. constructor. apply CH.
          apply replace_pool_equ. exact Hvw. apply (Hke tt).
        * destruct frk.
          rewrite (schedule_policy_focused_fork sch n' v i k st Hv).
          rewrite (schedule_policy_focused_fork sch n' w i k2 st Hw).
          cbn -[Monad.bind]. constructor. apply CH.
          apply cons_pool_equ.
          -- apply (Hke true).
          -- apply replace_pool_equ. exact Hvw. apply (Hke false).
        * rewrite (schedule_policy_focused_user_event sch n' v i usr k st Hv).
          rewrite (schedule_policy_focused_user_event sch n' w i usr k2 st Hw).
          cbn -[Monad.bind]. constructor. intro x. apply CH.
          apply replace_pool_equ. exact Hvw. apply (Hke x).
      + pose proof (equ_br_invT _ _ _ _ Hgo) as HY; subst Y2.
        pose proof (equ_br_invE _ _ _ _ Hgo) as [Hc Hke]; subst c2.
        rewrite (schedule_policy_focused_br sch n' v i c k st Hv).
        rewrite (schedule_policy_focused_br sch n' w i c k2 st Hw).
        cbn -[Monad.bind]. constructor. intro j. apply CH.
        apply replace_pool_equ. exact Hvw. apply Hke.
    - destruct n as [| n'].
      + rewrite (ctree_eta (schedule_policy sch 0 v None st)).
        rewrite (ctree_eta (schedule_policy sch 0 w None st)).
        rewrite !schedule_policy_empty_none.
        cbn -[Monad.bind]. reflexivity.
      + rewrite (ctree_eta (schedule_policy sch (S n') v None st)).
        rewrite (ctree_eta (schedule_policy sch (S n') w None st)).
        rewrite (schedule_policy_no_focus_observe n' v st), (schedule_policy_no_focus_observe n' w st).
        generalize (sched_pick sch n' st).
        destruct (sched_arity sch n' st) as [|a]; intros pick; cbn -[Monad.bind].
        * destruct (pick Fin.F1) as [i st']; cbn -[Monad.bind].
          constructor; intros []; apply CH; exact Hvw.
        * constructor; intro x; destruct (pick x) as [i st']; cbn -[Monad.bind].
          step; constructor; intros []; apply CH; exact Hvw.
  Qed.
End PoolEqu.


(** [translate_stuck] in the library takes a spurious inhabitant of the return type. *)
Lemma translate_stuck' {E F C X} (h : E ~> F) :
  translate h (Stuck : ctree E C X) ≅ Stuck.
Proof. now rewrite unfold_translate. Qed.

(** A state computation as a thread segment that neither yields nor forks. *)
Definition lift_thread {E B X} (t : ctree E B X) : ctree (yieldE +' (forkE +' E)) B X :=
  translate (fun _ e => inr1 (inr1 e)) t.

(** * Focused scheduler nodes up to [equ], in replace form *)
Section FocusEqu.
  Context {E B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).

  Lemma schedule_focus_ret n (v : pool E B (S n)) i st :
    schedule_policy sch (S n) (v @ i := Ret tt) (Some i) st ≅
    Guard (schedule_policy sch n (v -- i) None st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_ret sch n _ i st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    apply guard_equ_node, schedule_policy_pool_proper, remove_replace_pool_equ.
  Qed.

  Lemma schedule_focus_stuck n (v : pool E B (S n)) i st :
    schedule_policy sch (S n) (v @ i := Stuck) (Some i) st ≅ Stuck.
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_stuck sch n _ i st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    reflexivity.
  Qed.

  Lemma schedule_focus_guard n (v : pool E B (S n)) i t st :
    schedule_policy sch (S n) (v @ i := Guard t) (Some i) st ≅
    Guard (schedule_policy sch (S n) (v @ i := t) (Some i) st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_guard sch n _ i t st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  Lemma schedule_focus_step n (v : pool E B (S n)) i t st :
    schedule_policy sch (S n) (v @ i := Step t) (Some i) st ≅
    Step (schedule_policy sch (S n) (v @ i := t) (Some i) st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_step sch n _ i t st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  Lemma schedule_focus_br n (v : pool E B (S n)) i {Y} (c : B Y) k st :
    schedule_policy sch (S n) (v @ i := Br c k) (Some i) st ≅
    Br c (fun j => schedule_policy sch (S n) (v @ i := k j) (Some i) st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_br sch n _ i c k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    step; constructor; intro j.
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  Lemma schedule_focus_yield n (v : pool E B (S n)) i k st :
    schedule_policy sch (S n) (v @ i := Vis (inl1 Yield) k) (Some i) st ≅
    Guard (schedule_policy sch (S n) (v @ i := k tt) None st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_yield sch n _ i k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  Lemma schedule_focus_fork n (v : pool E B (S n)) i k st :
    schedule_policy sch (S n) (v @ i := Vis (inr1 (inl1 Fork)) k) (Some i) st ≅
    Guard (schedule_policy sch (S (S n)) ((k true :: v)%vector @ Fin.FS i := k false)
             (Some (Fin.FS i)) st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_fork sch n _ i k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  Lemma schedule_focus_user n (v : pool E B (S n)) i {Y} (e : E Y) k st :
    schedule_policy sch (S n) (v @ i := Vis (inr1 (inr1 e)) k) (Some i) st ≅
    Vis (inl1 e) (fun x => schedule_policy sch (S n) (v @ i := k x) (Some i) st).
  Proof.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_user_event sch n _ i e k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    apply vis_equ_node; intro x.
    rewrite Vector.replace_replace_eq; reflexivity.
  Qed.

  (** Slot [i] differs only by an [equ]. *)
  Lemma schedule_focus_proper n (v : pool E B (S n)) i t u st :
    t ≅ u ->
    schedule_policy sch (S n) (v @ i := t) (Some i) st ≅
    schedule_policy sch (S n) (v @ i := u) (Some i) st.
  Proof.
    intro Htu; apply schedule_policy_pool_proper, replace_pool_equ;
      [apply pool_equ_refl | exact Htu].
  Qed.

  (** A segment that neither yields nor forks commutes with scheduling. *)
  Lemma schedule_focus_prefix n (v : pool E B (S n)) i {X} (t0 : ctree E B X)
      (k : X -> thread E B) st :
    schedule_policy sch (S n) (v @ i := (lift_thread t0 >>= k)) (Some i) st ≅
    (translate (fun _ e => inl1 e) t0 >>= fun x =>
       schedule_policy sch (S n) (v @ i := k x) (Some i) st).
  Proof.
    revert t0.
    __coinduction_equ R CH.
    intros t0.
    pose proof (ctree_eta t0) as Ht0.
    destruct (observe t0) as [x | | t | t | Y e ke | Y c kc].
    - rewrite (schedule_focus_proper n v i _ (k x))
        by (unfold lift_thread; rewrite Ht0, translate_ret, bind_ret_l; reflexivity).
      rewrite Ht0, translate_ret, bind_ret_l; reflexivity.
    - rewrite (schedule_focus_proper n v i _ Stuck)
        by (unfold lift_thread; rewrite Ht0, translate_stuck', bind_stuck; reflexivity).
      rewrite schedule_focus_stuck, Ht0, translate_stuck', bind_stuck; reflexivity.
    - rewrite (schedule_focus_proper n v i _ (Step (lift_thread t >>= k)))
        by (unfold lift_thread; rewrite Ht0, translate_step, bind_step; reflexivity).
      rewrite schedule_focus_step, Ht0, translate_step, bind_step.
      constructor; apply CH.
    - rewrite (schedule_focus_proper n v i _ (Guard (lift_thread t >>= k)))
        by (unfold lift_thread; rewrite Ht0, translate_guard, bind_guard; reflexivity).
      rewrite schedule_focus_guard, Ht0, translate_guard, bind_guard.
      constructor; apply CH.
    - rewrite (schedule_focus_proper n v i _
          (Vis (inr1 (inr1 e)) (fun x => lift_thread (ke x) >>= k)))
        by (unfold lift_thread; rewrite Ht0, translate_vis, bind_vis; reflexivity).
      rewrite schedule_focus_user, Ht0, translate_vis, bind_vis.
      constructor; intro x; apply CH.
    - rewrite (schedule_focus_proper n v i _
          (Br c (fun x => lift_thread (kc x) >>= k)))
        by (unfold lift_thread; rewrite Ht0, translate_br, bind_br; reflexivity).
      rewrite schedule_focus_br, Ht0, translate_br, bind_br.
      constructor; intro x; apply CH.
  Qed.
End FocusEqu.

(** Interpreting the left summand of a relabelled tree. *)
Lemma interp_state_translate_inl {E F G B : Type -> Type} {S X : Type}
    (h : E ~> stateT S (ctree G B)) (h' : F ~> stateT S (ctree G B))
    (t : ctree E B X) (s : S) :
  interp_state (h_sum h h') (translate (fun _ e => inl1 e) t) s ≅ interp_state h t s.
Proof.
  revert t s.
  __coinduction_equ R CH.
  intros t s.
  rewrite (ctree_eta t).
  destruct (observe t) as [x | | u | u | Y e k | Y c k].
  - rewrite translate_ret, !interp_state_ret; reflexivity.
  - rewrite translate_stuck', !interp_state_stuck; reflexivity.
  - rewrite translate_step, !interp_state_step.
    constructor. step. constructor. apply CH.
  - rewrite translate_guard, !interp_state_guard.
    constructor; apply CH.
  - rewrite translate_vis, !interp_state_vis; cbn [h_sum].
    __upto_bind_equ_eq; intros [s' x].
    constructor; apply CH.
  - rewrite translate_br, !interp_state_br.
    __upto_bind_equ_eq; intros x.
    constructor; apply CH.
Qed.

(** * Instrumented pools *)

(** A scheduling selection is one silent step. *)
Definition h_sched {Σ B} : schedE ~> stateT Σ (ctreeW Σ B) :=
  fun _ e σ =>
    match e in schedE Y return ctreeW Σ B (Σ * Y) with
    | Scheduled _ => Step (Ret (σ, tt))
    end.

Definition h_pool {Σ B} : (stateE Σ +' schedE) ~> stateT Σ (ctreeW Σ B) :=
  h_sum h_stateW h_sched.

Definition instr_pool {Σ B} `{Bn -< B} (sch : Scheduler) (n : nat)
    (v : pool (stateE Σ) B n) (focus : option (Fin.t n))
    (st : sched_state sch) (σ : Σ) : ctreeW Σ B (Σ * unit) :=
  interp_state h_pool (schedule_policy sch n v focus st) σ.

(** The pool [v] with slot [i] running [t]. *)
Definition instr_focus {Σ B} `{Bn -< B} (sch : Scheduler) {n}
    (v : pool (stateE Σ) B (S n)) (i : Fin.t (S n)) (t : thread (stateE Σ) B)
    (st : sched_state sch) (σ : Σ) : ctreeW Σ B (Σ * unit) :=
  instr_pool sch (S n) (v @ i := t) (Some i) st σ.


Section InstrPool.
  Context {Σ : Type} {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation P := (pool (stateE Σ) B).
  Local Abbreviation T := (thread (stateE Σ) B).

  #[global] Instance instr_pool_equ n :
    Proper (pool_equ ==> eq ==> eq ==> eq ==> equ eq) (@instr_pool Σ B HB sch n).
  Proof.
    intros v w Hvw f ? <- st ? <- σ ? <-; unfold instr_pool.
    now rewrite (schedule_policy_pool_proper sch n v w f st Hvw).
  Qed.

  #[global] Instance instr_focus_equ n (v : P (S n)) i :
    Proper (equ eq ==> eq ==> eq ==> equ eq) (instr_focus sch v i).
  Proof.
    intros t u Htu st ? <- σ ? <-; unfold instr_focus.
    apply instr_pool_equ; auto.
    apply replace_pool_equ; [apply pool_equ_refl | exact Htu].
  Qed.

  Lemma instr_pool_empty (v : P 0) st σ :
    instr_pool sch 0 v None st σ ≅ Ret (σ, tt).
  Proof.
    unfold instr_pool.
    rewrite (ctree_eta (schedule_policy sch 0 v None st)), schedule_policy_empty_none.
    apply interp_state_ret.
  Qed.

  Lemma instr_pool_select n (v : P (S n)) st σ :
    instr_pool sch (S n) v None st σ ≃
    br_alts (sched_arity sch n st) (fun a =>
      Step (instr_pool sch (S n) v (Some (fst (sched_pick sch n st a)))
              (snd (sched_pick sch n st a)) σ)).
  Proof.
    unfold instr_pool.
    rewrite schedule_policy_no_focus_nonempty, interp_state_br_alts_sb.
    apply br_alts_sbisim; intro a.
    rewrite interp_state_vis; cbn -[Monad.bind].
    rewrite bind_step, bind_ret_l, sbisim_guard.
    reflexivity.
  Qed.

  Lemma instr_focus_ret n (v : P (S n)) i st σ :
    instr_focus sch v i (Ret tt) st σ ≃ instr_pool sch n (v -- i) None st σ.
  Proof.
    unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_ret sch n _ i st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_guard, sbisim_guard.
    now rewrite (schedule_policy_pool_proper sch n _ _ None st (remove_replace_pool_equ v i (Ret tt))).
  Qed.

  Lemma instr_focus_stuck n (v : P (S n)) i st σ :
    instr_focus sch v i Stuck st σ ≅ Stuck.
  Proof.
    unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_stuck sch n _ i st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    apply interp_state_stuck.
  Qed.

  Lemma instr_focus_guard n (v : P (S n)) i t st σ :
    instr_focus sch v i (Guard t) st σ ≃ instr_focus sch v i t st σ.
  Proof.
    unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_guard sch n _ i t st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_guard, sbisim_guard, Vector.replace_replace_eq.
    reflexivity.
  Qed.

  Lemma instr_focus_step n (v : P (S n)) i t st σ :
    instr_focus sch v i (Step t) st σ ≃ Step (instr_focus sch v i t st σ).
  Proof.
    unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_step sch n _ i t st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_step, Vector.replace_replace_eq.
    apply sbisim_step, sbisim_guard.
  Qed.

  Lemma instr_focus_yield n (v : P (S n)) i (k : T) st σ :
    instr_focus sch v i (yield ;; k) st σ ≃ instr_pool sch (S n) (v @ i := k) None st σ.
  Proof.
    assert (Heq : (yield ;; k : T) ≅ Vis (inl1 Yield) (fun _ => k)).
    { unfold yield, CTree.trigger; cbn -[Monad.bind]. rewrite bind_vis.
      apply vis_equ_node; intros []; now rewrite bind_ret_l. }
    rewrite Heq; unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_yield sch n _ i (fun _ => k) st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_guard, sbisim_guard, Vector.replace_replace_eq.
    reflexivity.
  Qed.

  Lemma instr_focus_fork n (v : P (S n)) i (k : bool -> T) st σ :
    instr_focus sch v i (b <- fork ;; k b) st σ ≃
    instr_focus sch (k true :: v)%vector (Fin.FS i) (k false) st σ.
  Proof.
    assert (Heq : (b <- fork ;; k b : T) ≅ Vis (inr1 (inl1 Fork)) k).
    { unfold fork, CTree.trigger; cbn -[Monad.bind]. rewrite bind_vis.
      apply vis_equ_node; intros b; now rewrite bind_ret_l. }
    rewrite Heq; unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_fork sch n _ i k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_guard, sbisim_guard, Vector.replace_replace_eq.
    reflexivity.
  Qed.

  Lemma instr_focus_get n (v : P (S n)) i (k : Σ -> T) st σ :
    instr_focus sch v i (s <- get ;; k s) st σ ≃ instr_focus sch v i (k σ) st σ.
  Proof.
    assert (Heq : (s <- get ;; k s : T) ≅ Vis (inr1 (inr1 Get)) k).
    { unfold get, CTree.trigger; cbn -[Monad.bind]. rewrite bind_vis.
      apply vis_equ_node; intros s; now rewrite bind_ret_l. }
    rewrite Heq; unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_user_event sch n _ i Get k st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_vis; cbn -[Monad.bind].
    rewrite bind_ret_l, sbisim_guard, Vector.replace_replace_eq.
    reflexivity.
  Qed.

  Lemma instr_focus_put n (v : P (S n)) i σ' (k : T) st σ :
    instr_focus sch v i (put σ' ;; k) st σ ≃ (log σ' ;; instr_focus sch v i k st σ').
  Proof.
    assert (Heq : (put σ' ;; k : T) ≅ Vis (inr1 (inr1 (Put σ'))) (fun _ => k)).
    { unfold put, CTree.trigger; cbn -[Monad.bind]. rewrite bind_vis.
      apply vis_equ_node; intros []; now rewrite bind_ret_l. }
    rewrite Heq; unfold instr_focus, instr_pool.
    rewrite (ctree_eta (schedule_policy sch (S n) _ (Some i) st)),
      (schedule_policy_focused_user_event sch n _ i (Put σ') (fun _ => k) st)
      by (rewrite Vector.nth_replace_eq; reflexivity).
    rewrite interp_state_vis; cbn -[Monad.bind].
    rewrite bind_bind.
    apply sbisim_clo_bind_eq; intros [].
    rewrite bind_ret_l, sbisim_guard, Vector.replace_replace_eq.
    reflexivity.
  Qed.
  Theorem instr_focus_prefix n (v : P (S n)) i {X} (t0 : ctree (stateE Σ) B X)
      (k : X -> T) st σ :
    instr_focus sch v i (lift_thread t0 >>= k) st σ ≃
    ('(σ', x) <- instr_stateE t0 σ ;; instr_focus sch v i (k x) st σ').
  Proof.
    unfold instr_focus, instr_pool, instr_stateE, h_pool.
    rewrite schedule_focus_prefix, interp_state_bind, interp_state_translate_inl.
    apply sbisim_clo_bind_eq; intros [σ' x]; reflexivity.
  Qed.
End InstrPool.
