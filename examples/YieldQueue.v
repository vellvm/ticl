From Stdlib Require Import Fin Vector Strings.String Lia List Arith.PeanoNat Arith.Wf_nat.
From ExtLib Require Import Structures.Maps Data.Map.FMapAList Data.String.
From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.State
  CTree.Events.Writer
  CTree.Events.Yield
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.Pool
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.Bind
  CTree.Logic.State
  CTree.Logic.Iter
  CTree.Logic.Yield
  Logic.Core
  Lang.Exp.Syntax
  Lang.Exp.Ticl
  Lang.Yield.Syntax
  Lang.Yield.Ticl
  Utils.Maps
  Utils.Vectors.

(** * A pool of workers popping from a ring queue in the heap

    The queue is a ring buffer in the heap: [len] payload cells starting
    at [base] and one cell [hd] holding the index of the head.  A pop reads the
    head payload into the variable ["x"] and advances the index, wrapping at
    [len].  Each worker pops and yields forever.

    For every scheduling policy and every payload in the queue, the pool
    always eventually pops that payload: [AG AF obs <p{ "x" =? nl }>].  No
    fairness is needed, because every worker's turn pops the head.  The proof
    cuts the run into turns ([ag_family_bind]): one selection followed by one
    pop, which no other thread can interrupt. *)
Generalizable All Variables.

Import CTreeNotations TiclNotations VectorNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope heapimp_scope.
Local Open Scope string_scope.

Section RingQueue.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Variables (base hd len : nat).

  Definition pop : YProg :=
    YSeq (YVarWrite "x" (CHeapRead (CAdd (CConst base) (CHeapRead (CConst hd)))))
         (YIf (CEq (CAdd (CHeapRead (CConst hd)) (CConst 1)) (CConst len))
              (YHeapWrite (CConst hd) (CConst 0))
              (YHeapWrite (CConst hd) (CAdd (CHeapRead (CConst hd)) (CConst 1)))).

  Definition worker : YProg :=
    YWhile (CEq (CConst 0) (CConst 0)) (YSeq pop YYield).

  Definition shared_queue : YProg := YFork worker (YFork worker YSkip).

  Local Abbreviation W := (ydenote (B:=B) worker).
  Local Abbreviation T := (thread memE B).
  Local Abbreviation P := (pool memE B).

  (** [vs] sits in cells [base .. base+len-1]; cell [hd] holds the head index [j]. *)
  Definition qrep (vs : list nat) (j : nat) (m : Mem) : Prop :=
    (List.length vs = len /\ j < len /\
     lookup hd (heap m) = Some j /\
     (forall d, d < len -> lookup (base + d) (heap m) = Some (List.nth d vs 0)) /\
     (hd < base \/ base + len <= hd))%nat.

  Definition advance (j : nat) : nat := if Nat.eqb (j + 1) len then 0 else j + 1.

  Definition popped (vs : list nat) (j : nat) (mem : Mem) : Mem :=
    update_heap hd (advance j) (update_store "x" (List.nth j vs 0) mem).

  Lemma qrep_popped vs j mem :
    qrep vs j mem -> qrep vs (advance j) (popped vs j mem).
  Proof.
    intros (Hlen & Hj & Hhd & Hcells & Hsep).
    unfold qrep, popped, advance, update_heap, update_store; cbn [heap store].
    split; [exact Hlen |]; split.
    - destruct (Nat.eqb (j + 1) len) eqn:He; [lia | apply Nat.eqb_neq in He; lia].
    - split; [apply heap_lookup_add_eq |]; split; [| exact Hsep].
      intros d Hd; rewrite heap_lookup_add_neq by lia; now apply Hcells.
  Qed.

  Lemma top_live {X} (t : ctreeW Mem B X) (w : WorldW Mem) :
    is_live w -> <( t, w |=L ⊤ )>.
  Proof. intro Hl; apply ticl_now; split; [exact I | exact Hl]. Qed.

  (** A pop logs the new ["x"], then the new head, and goes on. *)
  Lemma pop_focus n (v : P (S n)) i (k : T) st vs j mem :
    qrep vs j mem ->
    instr_focus sch v i (ydenote pop ;; k) st mem ≃
    (log (update_store "x" (List.nth j vs 0) mem) ;;
     log (popped vs j mem) ;;
     instr_focus sch v i k st (popped vs j mem)).
  Proof.
    intros (Hlen & Hj & Hhd & Hcells & Hsep); unfold pop, popped.
    set (mem1 := update_store "x" (List.nth j vs 0) mem).
    assert (Hhd1 : instr_exp (B:=B) (CHeapRead (CConst hd)) mem1 ≃
                   (Ret (mem1, j) : ctreeW Mem B (Mem * nat))).
    { eapply instr_exp_heap_read; [rewrite instr_exp_const; reflexivity | exact Hhd]. }
    rewrite yfocus_seq.
    rewrite (yfocus_var_write sch n v i "x" _ (List.nth j vs 0)).
    2: { eapply instr_exp_heap_read.
         - apply instr_exp_add; [rewrite instr_exp_const; reflexivity |].
           eapply instr_exp_heap_read; [rewrite instr_exp_const; reflexivity | exact Hhd].
         - now apply Hcells. }
    fold mem1; apply sbisim_clo_bind_eq; intros [].
    rewrite yfocus_ite.
    rewrite (instr_comp_eq _ _ mem1 (j + 1) len), bind_ret_l.
    2: { apply instr_exp_add; [exact Hhd1 | rewrite instr_exp_const; reflexivity]. }
    2: { rewrite instr_exp_const; reflexivity. }
    unfold advance; destruct (Nat.eqb (j + 1) len).
    - apply yfocus_heap_write; rewrite instr_exp_const; reflexivity.
    - apply yfocus_heap_write;
        [rewrite instr_exp_const; reflexivity
        | apply instr_exp_add; [exact Hhd1 | rewrite instr_exp_const; reflexivity]].
  Qed.

  (** A worker turn: one pop, then the worker parks behind the guard of its loop. *)
  Lemma worker_focus n (v : P (S n)) i st vs j mem :
    qrep vs j mem ->
    instr_focus sch v i W st mem ≃
    (log (update_store "x" (List.nth j vs 0) mem) ;;
     log (popped vs j mem) ;;
     instr_pool sch (S n) (v @ i := Guard W) None st (popped vs j mem)).
  Proof.
    intros Hq.
    rewrite (instr_focus_equ sch n v i _ _ (symmetry (bind_ret_tt W)) st st eq_refl mem mem eq_refl).
    unfold worker at 1; rewrite yfocus_while.
    assert (Hc : instr_comp (B:=B) (CEq (CConst 0) (CConst 0)) mem ≃ (Ret (mem, true) : ctreeW Mem B (Mem * bool))).
    { unfold instr_comp, instr_stateE; cbn.
      rewrite !bind_ret_l, interp_state_ret; reflexivity. }
    rewrite Hc, bind_ret_l.
    rewrite yfocus_seq, (pop_focus _ _ _ _ _ _ _ _ Hq).
    apply sbisim_clo_bind_eq; intros [].
    apply sbisim_clo_bind_eq; intros [].
    rewrite yfocus_yield.
    assert (Hp : pool_equ (v @ i := Guard (W ;; Ret tt)) (v @ i := Guard W)).
    { apply replace_pool_equ; [apply pool_equ_refl |].
      apply guard_equ_node, bind_ret_tt. }
    now rewrite (instr_pool_equ sch (S n) _ _ Hp None None eq_refl st st eq_refl _ _ eq_refl).
  Qed.

  Lemma comp_true mem (w : WorldW Mem) :
    is_live w ->
    <( {instr_comp (B:=B) (CEq (CConst 0) (CConst 0)) mem}, w |=R ret= {(mem, true)} w )>.
  Proof.
    intro Hl.
    assert (Hc : instr_comp (B:=B) (CEq (CConst 0) (CConst 0)) mem ≃
                 (Ret (mem, true) : ctreeW Mem B (Mem * bool))).
    { unfold instr_comp, instr_stateE; cbn.
      rewrite !bind_ret_l, interp_state_ret; reflexivity. }
    rewrite Hc; apply ret_ret; auto.
  Qed.

  (** ** A pool of [S n] workers *)
  Section Workers.
    Variable n : nat.

    Definition slots (v : P (S n)) : Prop :=
      forall i, (v $ i) ≅ W \/ (v $ i) ≅ Guard W.

    (** Focusing any slot starts a worker turn. *)
    Lemma slot_focus (v : P (S n)) i st mem :
      slots v ->
      instr_pool sch (S n) v (Some i) st mem ≃ instr_focus sch v i W st mem.
    Proof.
      intros Hv.
      transitivity (instr_focus sch v i (v $ i) st mem).
      { unfold instr_focus; now rewrite Vector.replace_id. }
      destruct (Hv i) as [Hi | Hi].
      - now rewrite (instr_focus_equ sch n v i _ _ Hi st st eq_refl mem mem eq_refl).
      - rewrite (instr_focus_equ sch n v i _ _ Hi st st eq_refl mem mem eq_refl).
        apply instr_focus_guard.
    Qed.

    (** A slot holds a fresh worker, or one parked behind the guard of its loop. *)
    Definition wthreads {m} (g : Vector.t bool m) : P m :=
      Vector.map (fun b : bool => if b then Guard W else W) g.

    Lemma wthreads_slots (g : Vector.t bool (S n)) : slots (wthreads g).
    Proof.
      intro i; unfold wthreads; rewrite (Vector.nth_map _ _ i i eq_refl).
      destruct (g $ i); [right | left]; reflexivity.
    Qed.

    Lemma wthreads_next (g : Vector.t bool (S n)) i :
      pool_equ (wthreads g @ i := Guard (W ;; Ret tt)) (wthreads (g @ i := true)).
    Proof.
      intro j; unfold wthreads; rewrite (Vector.nth_map _ _ j j eq_refl).
      destruct (Fin.eq_dec i j) as [<- | Hne].
      - rewrite !Vector.nth_replace_eq; apply guard_equ_node, bind_ret_tt.
      - rewrite !Vector.nth_replace_neq by (intros ->; now apply Hne).
        rewrite (Vector.nth_map _ _ j j eq_refl); reflexivity.
    Qed.

    Variables (vs : list nat) (nl p : nat).
    Hypothesis Hp : (p < len)%nat.
    Hypothesis Hnl : List.nth p vs 0 = nl.

    (** Pops left before [nl] is popped. *)
    Definition rank (j : nat) : nat := if Nat.leb j p then p - j else p + len - j.

    Lemma workers_af_pop : forall r (g : Vector.t bool (S n)) st mem j w,
      rank j = r -> qrep vs j mem -> is_active w ->
      <( {instr_pool sch (S n) (wthreads g) None st mem}, w |=L AF obs <p{ "x" =? nl }> )>.
    Proof.
      induction r as [r IH] using (well_founded_induction lt_wf).
      intros g st mem j w Hr Hq Hw.
      apply au_pool_select; [apply top_live; auto with ticl |]; intro a.
      rewrite (slot_focus _ _ _ mem (wthreads_slots g)).
      rewrite (instr_focus_equ sch n _ _ _ _ (symmetry (bind_ret_tt W)) _ _ eq_refl mem mem eq_refl).
      eapply (au_yprog_while_true sch (b:=false)); [apply comp_true; auto with ticl |].
      apply (au_yprog_seq sch (b:=false)).
      rewrite (pop_focus _ _ _ _ _ _ _ _ Hq).
      apply (au_log (b:=false)); auto using top_live with ticl.
      apply (au_log (b:=false)); auto using top_live with ticl.
      rewrite yfocus_yield.
      rewrite (instr_pool_equ sch (S n) _ _ (wthreads_next g _) None None eq_refl _ _ eq_refl _ _ eq_refl).
      pose proof Hq as (Hlen & Hj & _).
      destruct (Nat.eq_dec j p) as [-> | Hne].
      - cleft; apply var_eq; unfold popped, update_heap, update_store; cbn [store].
        rewrite Hnl; apply Ctx.lookup_add_eq.
      - eapply (IH (rank (advance j))); [| reflexivity | now apply qrep_popped | constructor].
        subst r; unfold rank, advance.
        destruct (Nat.eqb (j + 1) len) eqn:He;
          [apply Nat.eqb_eq in He | apply Nat.eqb_neq in He];
          destruct (Nat.leb j p) eqn:Hjp;
          [apply Nat.leb_le in Hjp | apply Nat.leb_gt in Hjp
          | apply Nat.leb_le in Hjp | apply Nat.leb_gt in Hjp]; cbn.
        all: repeat match goal with
               | |- context [Nat.leb ?x ?y] =>
                   let H := fresh in destruct (Nat.leb x y) eqn:H;
                   [apply Nat.leb_le in H | apply Nat.leb_gt in H]
               end; lia.
    Qed.

    (** The pool as a family: the pending guards, the policy state, the memory
        and the head index. *)
    Local Abbreviation Idx := (Vector.t bool (S n) * sched_state sch * Mem * nat)%type.

    Definition wpool (x : Idx) : ctreeW Mem B (Mem * unit) :=
      let '(g, st, mem, _) := x in instr_pool sch (S n) (wthreads g) None st mem.

    (** One turn: a selection, then one pop by the selected worker. *)
    Definition wseg (x : Idx) : ctreeW Mem B Idx :=
      let '(g, st, mem, j) := x in
      br_alts (sched_arity sch n st) (fun a =>
        Step (log (update_store "x" (List.nth j vs 0) mem) ;;
              log (popped vs j mem) ;;
              Ret (g @ fst (sched_pick sch n st a) := true,
                   snd (sched_pick sch n st a), popped vs j mem, advance j))).

    Definition winv (x : Idx) (w : WorldW Mem) : Prop :=
      let '(g, st, mem, j) := x in qrep vs j mem /\ is_active w.

    Lemma wpool_shape x w : winv x w -> wpool x ≃ (wseg x >>= wpool).
    Proof.
      destruct x as [[[g st] mem] j]; intros [Hq _]; cbn [wpool wseg].
      rewrite instr_pool_select, bind_br_alts.
      apply br_alts_sbisim; intro a.
      rewrite bind_step; apply sbisim_step.
      rewrite (slot_focus _ _ _ mem (wthreads_slots g)), (worker_focus _ _ _ _ _ _ _ Hq), bind_bind.
      apply sbisim_clo_bind_eq; intros [].
      rewrite bind_bind.
      apply sbisim_clo_bind_eq; intros [].
      rewrite bind_ret_l; cbn [wpool].
      assert (Hpool : pool_equ (wthreads g @ fst (sched_pick sch n st a) := Guard W)
                               (wthreads (g @ fst (sched_pick sch n st a) := true))).
      { intro q; etransitivity; [| apply wthreads_next].
        apply replace_pool_equ; [apply pool_equ_refl |].
        symmetry; apply guard_equ_node, bind_ret_tt. }
      now rewrite (instr_pool_equ sch (S n) _ _ Hpool None None eq_refl _ _ eq_refl _ _ eq_refl).
    Qed.

    Theorem workers_agaf_pop (g : Vector.t bool (S n)) st mem j w :
      qrep vs j mem -> is_active w ->
      <( {instr_pool sch (S n) (wthreads g) None st mem}, w |=L
         AG AF obs <p{ "x" =? nl }> )>.
    Proof.
      intros Hq Hw.
      change (instr_pool sch (S n) (wthreads g) None st mem) with (wpool (g, st, mem, j)).
      apply ag_family_bind with (seg:=wseg) (R:=winv) (φ:=<( ⊤ )>).
      - exact wpool_shape.
      - exact (proj2 (equiv_au_idem _ _)).
      - clear Hq Hw g st mem j w; intros [[[g st] mem] j] w (Hq & Hw); split.
        + eapply workers_af_pop; eauto.
        + cbn [wseg].
          apply (an_alts (b:=true)); [apply top_live; auto with ticl |]; intro a.
          apply (au_log (b:=true)); auto using top_live with ticl.
          apply (au_log (b:=true)); auto using top_live with ticl.
          cleft; apply ret_ret; [constructor |].
          split; [now apply qrep_popped | constructor].
      - split; [exact Hq | exact Hw].
    Qed.
  End Workers.

  Corollary shared_queue_agaf_pop st mem vs j p w :
    (p < len)%nat ->
    qrep vs j mem ->
    is_active w ->
    <( {instr_yprog (B:=B) sch shared_queue st mem}, w |=L
       AG AF obs <p{ "x" =? (List.nth p vs 0) }> )>.
  Proof.
    intros Hp Hq Hw.
    rewrite instr_yprog_focus.
    unfold shared_queue.
    rewrite yfocus_fork, yfocus_fork, yfocus_skip, instr_focus_ret.
    assert (Hpool : pool_equ
      (((W ;; Ret tt) :: ((W ;; Ret tt) :: [Ret tt]%vector))%vector -- Fin.FS (Fin.FS Fin.F1))
      (wthreads [false; false]%vector)).
    { intro i.
      repeat (apply (Fin.caseS' i); [| clear i; intro i]); cbn; try (inversion i);
        apply bind_ret_tt. }
    rewrite (instr_pool_equ sch 2 _ _ Hpool None None eq_refl _ _ eq_refl _ _ eq_refl).
    eapply workers_agaf_pop; eauto.
  Qed.
End RingQueue.
