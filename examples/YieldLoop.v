From Stdlib Require Import Fin Vector Strings.String Lia Arith.PeanoNat.
From stdpp Require base gmap fin_maps.
Import stdpp.base (lookup).
Import stdpp.gmap (gmap).
Import stdpp.fin_maps (lookup_insert_eq).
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
  CTree.Logic.Yield
  Logic.Core
  Lang.Exp.Syntax
  Lang.Exp.Ticl
  Lang.Yield.Syntax
  Lang.Yield.Ticl
  Utils.Vectors.

(** * Loops whose body yields

    Two one-thread programs for the loop rules of [Lang.Yield.Ticl].  In both
    the loop body yields, so every iteration goes through the scheduler:
    [ag_yprog_while] shows that a thread yielding forever never gets stuck, and
    [au_yprog_while] that a thread setting a heap flag exits with the flag set. *)
Generalizable All Variables.

Import TiclNotations VectorNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope heapimp_scope.
Local Open Scope yield_scope.

Section YieldLoop.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Definition spin : YProg := <y{ while (0 =? 0) do yield done }>.

  Lemma top_live {X} (t : ctreeW Mem B X) (w : WorldW Mem) : is_live w -> <( t, w |=L ⊤ )>.
  Proof. intro Hl; apply ticl_now; split; [exact I | exact Hl]. Qed.

  Lemma comp_true mem (w : WorldW Mem) :
    is_live w ->
    <( {instr_comp (B:=B) <b{ 0 =? 0 }> mem}, w |=R ret= {(mem, true)} w )>.
  Proof.
    intro Hl.
    assert (Hc : instr_comp (B:=B) <b{ 0 =? 0 }> mem ≃ (Ret (mem, true) : ctreeW Mem B (Mem * bool))).
    { unfold instr_comp, instr_stateE; cbn -[Monad.bind]. rewrite !bind_ret_l, interp_state_ret; reflexivity. }
    rewrite Hc; apply ret_ret; auto.
  Qed.

  (** One thread that yields forever never gets stuck. *)
  Lemma spin_ag st mem w :
    is_active w -> <( {instr_yprog (B:=B) sch spin st mem}, w |=L AG ⊤ )>.
  Proof.
    intros Hw; rewrite instr_yprog_focus; unfold spin.
    apply (ag_yprog_while sch _ _ _ <( ⊤ )> <( ⊤ )> (fun n _ _ _ _ w => n = 0 /\ is_active w)).
    - intros u z H; apply ticl_is_live in H; now apply top_live.
    - intros n v i st' mem' w' [-> Hw']; split; [apply top_live; auto with ticl |].
      split; [apply comp_true; auto with ticl |]; intros χ Hχ.
      apply (an_yprog_yield sch (b:=false)); [apply top_live; auto with ticl |]; intro a.
      cleft.
      rewrite (fin1_eq (fst (sched_pick sch 0 st' a))), <- (fin1_eq i).
      apply Hχ; split; auto.
    - split; auto.
  Qed.

  (** One thread that sets a heap flag, yields, and exits once the flag is set. *)
  Variable a : nat.
  Definition setflag : YProg :=
    <y{ while (!a =? 0) do !a := 1 ;;; yield done }>.

  Lemma flag_comp mem x (w : WorldW Mem) :
    lookup a (heap mem) = Some x -> is_live w ->
    <( {instr_comp (B:=B) <b{ !a =? 0 }> mem}, w |=R
       ret= {(mem, Nat.eqb x 0)} w )>.
  Proof.
    intros Hl Hw.
    rewrite (instr_comp_eq _ _ mem x 0).
    - apply ret_ret; auto.
    - eapply instr_exp_heap_read; [rewrite instr_exp_const; reflexivity | exact Hl].
    - rewrite instr_exp_const; reflexivity.
  Qed.

  Lemma setflag_af st mem w x :
    is_active w -> lookup a (heap mem) = Some x -> (x <= 1)%nat ->
    <( {instr_yprog (B:=B) sch setflag st mem}, w |=R
       AF ret {fun '(m, _) _ => lookup a (heap m) = Some 1} )>.
  Proof.
    intros Hw Hx Hle; rewrite instr_yprog_focus; unfold setflag.
    apply (au_yprog_while sch (b:=true) _ _ _ <( ⊤ )> _
             (fun n _ _ _ m w => n = 0 /\ is_active w /\
                (lookup a (heap m) = Some 0 \/ lookup a (heap m) = Some 1))
             (fun _ _ _ _ m => match lookup a (heap m) with Some 0 => 1 | _ => 0 end)).
    - intros n v i st' mem' w' (-> & Hw' & [H0 | H1]).
      + exists true; split; [exact (flag_comp mem' 0 w' H0 ltac:(auto with ticl)) |].
        intros IH.
        apply (au_yprog_seq sch (b:=true)).
        eapply (au_yprog_heap_write sch (b:=true)) with (addr:=a) (val:=1);
          try (apply axr_cexp_const; auto with ticl); auto using top_live with ticl.
        apply (au_yprog_yield sch (b:=true)); [apply top_live; auto with ticl |]; intro pk.
        rewrite (fin1_eq (fst (sched_pick sch 0 st' pk))), <- (fin1_eq i).
        apply IH.
        * split; [reflexivity | split; [constructor | right]].
          unfold update_heap; cbn [heap]; apply lookup_insert_eq.
        * unfold update_heap; cbn [heap]; rewrite (lookup_insert_eq (heap mem')), H0; auto.
      + exists false; split; [exact (flag_comp mem' 1 w' H1 ltac:(auto with ticl)) |].
        rewrite (fin1_eq i); apply (ticl_yprog_exit_last sch (b:=true)).
        cleft; apply ret_ret; auto with ticl.
    - split; [reflexivity | split; [exact Hw |]].
      destruct x as [|[|x]]; [left | right | lia]; exact Hx.
  Qed.
End YieldLoop.
