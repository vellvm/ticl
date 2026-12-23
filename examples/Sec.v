From Stdlib Require Import
  Arith.PeanoNat.

From TICL Require Import
  CTree.Core
  CTree.Events.Writer
  Logic.Core
  CTree.Logic.Trans
  CTree.Logic.AF
  CTree.Logic.AX
  CTree.Logic.AG
  CTree.Logic.State
  CTree.Logic.Bind
  CTree.Logic.CanStep
  CTree.Interp.State.Mod
  CTree.Events.State
  Lang.MeS.

From ExtLib Require Import
  Structures.MonadState
  Data.Monads.StateMonad
  Structures.Maps.

Generalizable All Variables.

Import CTree CTreeNotations TiclNotations.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope nat_scope.

Module Sec.
  Include ME.

  Existing Instance sec_lte_refl. 
  Existing Instance sec_lt_trans. 

  (* Alice (H) writes [secret] to odd addresses *)
  Definition alice (secret: nat)(i: Addr): CProg unit :=
    CIf (Nat.Even_Odd_dec i)
      (CWrite H (S i) secret)
      (CWrite H i secret).

  Definition bob (i: Addr): CProg unit :=
    CBind
      (CIf (Nat.Even_Odd_dec i)
         (CRead L i)
         (CRead L (S i)))
      (fun _=> CRet tt).

  Definition sched (secret: nat): SProg unit :=
    SLoop 0
      (fun i =>
         SBr
           (SBind (SCall (alice secret i))
              (fun _ => SRet (1 + i)))
           (SBind (SCall (bob i))
              (fun _ => SRet (1 + i)))).
  
  Definition no_leak(i: Addr) (σ: St): Prop :=
    Nat.Even i -> exists v, lookup i σ = Some (L, v).

  (** The observation, pending or answered, is safe. *)
  Local Ltac safe_now :=
    solve [csplit; eauto using sec_lte_L with ticl | cleft; csplit; eauto using sec_lte_L with ticl | cright; csplit; eauto using sec_lte_L with ticl].

  (* Safety property: All memory labels [ml] accessed by label [al] satisfy [al ≺ ml] *)
  Theorem ag_safety_sec {B: Type -> Type} `{HB: B2 -< B}: forall (secret: nat) (m: St),
      (forall i, no_leak i m) ->
      <( {instr_sprog (B:=B) (sched secret) m}, {Observed {| ml := L; al := L |} }
           |=L AG (pas {fun _ '(Log o) => o.(al) ⪯ o.(ml)} \/ obs {fun o => o.(al) ⪯ o.(ml)}) )>.
  Proof.
    intros.    
    unfold sched. 
    eapply ag_sprog_invariance with
      (R:=fun _ m o => o.(al) ⪯ o.(ml) /\ forall i, no_leak i m); [| apply impll_au_self |]; eauto with ticl.
    unfold no_leak in *.
    intros i m' s' (Hobs & Hm0).
    split;[safe_now|].
    apply (an_sprog_br (suffix:=true)).
    - safe_now.
    - (* Alice goes *)
      unfold alice.
      eapply (au_sprog_bind_r (b:=true)) with (R:=fun 'tt m (w: World _) => exists s'0 : SecObs,
                                             w = Observed s'0 /\ al s'0 ⪯ ml s'0
                                             /\ (forall i0 : Addr, no_leak i0 m)); eauto with ticl. 
      + intros [] * HR.
        cleft.
        unfold instr_sprog; cbn.
        apply axr_state_ret; eauto with ticl.
        destruct HR as (s_ & -> & ?); eauto with ticl.
      + apply (ticl_sprog_call (b:=true)), (ticl_cprog_if (b:=true)).
        destruct (Nat.Even_Odd_dec i); unfold instr_cprog; cbn.
        * (* Alice runs, [i] is even *)
          rewrite interp_state_trigger; cbn.
          change (Monad.bind ?a ?b) with (CTree.bind a b).
          rewrite bind_ret_l, sbisim_guard.
          cleft; apply ret_ret; eauto with ticl.
          exists s'; intuition.
             intros Heven.
             destruct (Hm0 i0 Heven) as (v & ?); exists v.
             destruct (Nat.eq_dec i0 (S i)).
             ++ (* i0 = S i *)
               rewrite e0 in Heven.
               exfalso.
               apply Nat.Even_succ in Heven.
               apply Nat.Even_Odd_False with i; eauto with ticl.
             ++ (* i0 <> i *)
               rewrite OF.(mapsto_lookup).
               apply mapsto_add_neq with (R:=eq); auto.
               now rewrite <- mapsto_lookup.
        * (* Alice runs, [i] is odd *)
          rewrite interp_state_trigger; cbn.
          change (Monad.bind ?a ?b) with (CTree.bind a b).
          rewrite bind_ret_l, sbisim_guard.
          cleft; apply ret_ret; eauto with ticl.
          exists s'; intuition.
             intros Heven.
             destruct (Hm0 i0 Heven) as (v & ?); exists v.
             destruct (Nat.eq_dec i0 i).
             ++ (* i0 = i *)
               rewrite e in Heven.
               exfalso.
               apply Nat.Even_Odd_False with i; eauto with ticl.
             ++ (* i0 <> i *)
               rewrite OF.(mapsto_lookup).
               apply mapsto_add_neq with (R:=eq); auto.
               now rewrite <- mapsto_lookup.
    - (* Bob runs, [i] is even *)
      unfold bob.
      eapply (au_sprog_bind_r (b:=true)) with (R:=fun 'tt m (w: World _) => exists s'0 : SecObs,
                                           w = Observed s'0 /\ al s'0 ⪯ ml s'0
                                           /\ (forall i0 : Addr, no_leak i0 m)); eauto with ticl.
      + intros [] * HR.
        cleft.
        apply axr_state_ret; eauto with ticl.
        destruct HR as (s_ & -> & ?); eauto with ticl.
      + eapply (ticl_sprog_call (b:=true)).        
        eapply (au_cprog_bind_r (b:=true)) with (R:=fun _ m (w: World _) =>
                                           exists s'0 : SecObs,
                                             w = Observed s'0 /\ al s'0 ⪯ ml s'0
                                             /\ (forall i0 : Addr, no_leak i0 m)); eauto with ticl.
        * intros.
          cleft.
          apply axr_state_ret; eauto with ticl.
          destruct H1 as (? & -> & ?); eauto with ticl.
        * apply (ticl_cprog_if (b:=true)).          
          destruct (Nat.Even_Odd_dec i); unfold instr_cprog; cbn.
          -- (* Bob runs, [i] is even *)
             rewrite interp_state_trigger; cbn.
             destruct (Hm0 _ e) as (v & ?).
             rewrite H1.
             change (Monad.bind ?a ?b) with (CTree.bind a b).
             rewrite bind_bind.
             eapply (au_log (b:=true)); [auto with ticl | safe_now | safe_now |].
             rewrite bind_ret_l, sbisim_guard.
             cleft.
             apply ret_ret; eauto with ticl.
          -- (* Bob runs, [i] is odd *)
            rewrite interp_state_trigger; cbn.
            change (Monad.bind ?a ?b) with (CTree.bind a b).
            destruct (lookup (S i) m') eqn:Hlook.
            ++ destruct p as (l, a).
               rewrite bind_bind.
               eapply (au_log (b:=true)); [auto with ticl | safe_now | safe_now |].
               rewrite bind_ret_l, sbisim_guard.
               cleft.
               apply ret_ret; eauto with ticl.
               eexists; intuition; eauto with ticl.
               apply sec_lte_L.
            ++ rewrite bind_ret_l, sbisim_guard.
               cleft.
               apply ret_ret; eauto with ticl.
  Qed.
  Print Assumptions ag_safety_sec.
End Sec.
