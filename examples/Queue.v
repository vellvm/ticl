From TICL Require Import
  CTree.Core
  Logic.Core
  CTree.Logic.Trans
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.Bind
  CTree.Logic.State
  CTree.Logic.CanStep
  CTree.Interp.State.Mod
  CTree.Events.State
  CTree.Events.Writer
  Lang.MeQ
  Utils.Lists.

From Stdlib Require Import
  Lia
  List.

From stdpp Require base decidable.
Import stdpp.base (EqDecision).
Import stdpp.decidable (bool_decide, bool_decide_eq_true, bool_decide_eq_false, bool_decide_eq_false_2).
(* [EqDecision] provides [Decision] through this class field, an export instance. *)
#[local] Existing Instance stdpp.base.decide_rel.

Generalizable All Variables.

Import CTree TiclNotations ListNotations.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.
Local Open Scope list_scope.

Module Queue.
  Include ME.

  (* Ex2: Rotate a queue (pop an element from head, add it to tail) *)
  Definition rotate: CProg unit :=
    CUntilNone
      (CBind CPop
         (fun opt =>
            CBind
              (CIfSome opt (fun x => CPush x))
              (fun 'tt => CRet (Some tt)))).
              

  Section Rotate.
  Context `{HDec : EqDecision T}.
  Local Abbreviation payload_eqb := (fun x y : T => bool_decide (x = y)).

  Theorem rotate_agaf_pop {B: Type -> Type}: forall q i (nl: T),
      find_index payload_eqb nl q = Some i ->
      <( {instr_prog (B:=B) rotate q}, Pure |=L AG AF obs {fun h => h = nl} )>.
  Proof.
    intros.
    unfold rotate; cbn. 
    apply ag_qprog_invariance with (φ:=<( ⊤ )>)
      (R:= fun q w => is_active w /\ exists h ts, q = h :: ts /\ (h = nl \/ (h <> nl /\ exists i, find_index payload_eqb nl ts = Some i))); eauto with ticl.
    - split; [constructor|].
      destruct q; try solve [ inv H ].
      exists t, q; intuition.
      rewrite find_index_cons in H.
      destruct (bool_decide (t = nl)) eqn:Hnl; inv H.
      + apply bool_decide_eq_true in Hnl.
        left; eauto with ticl.
      + right.
        destruct (find_index payload_eqb nl q) eqn:Hq, i; inv H1.
        apply bool_decide_eq_false in Hnl; split; eauto with ticl.
    - exact (proj2 (equiv_au_idem _ _)).
    - clear H q.
      intros q w (Ha & h & ts & -> & [-> | (Hnl & Hi)]) Hd.
      + (* h = nl *)
        split.
        * (* iter |=L AF *)
          apply aul_qprog_until_now.
          eapply (au_qprog_bind_r (b:=false)).
          -- eapply aur_pop_cons; eauto with ticl; csplit; eauto with ticl.
          -- cleft.
             apply ticl_act; eauto with ticl.
        * (* body variant/invariant *)
          eapply (ax_qprog_bind_r_eq (B:=B) (b:=true)).
          -- apply axr_pop_cons; eauto with ticl; csplit; eauto with ticl.
          -- eapply (au_qprog_bind_r (b:=true)).
             ++ apply (equiv_ifsome_some (b:=true)).
                cleft.
                apply axr_push; eauto with ticl.
             ++ cbn; cleft.
                apply axr_qprog_ret; eauto with ticl.
                split2; [reflexivity | constructor |].
                split; [constructor|].
                (* Low-level list proof starts here *)
                destruct ts.
                ** exists nl, []; eauto with ticl.
                ** exists t, (ts ++ [nl]); split; eauto with ticl.
                   destruct (bool_decide (t = nl)) eqn:Hnl.
                   --- left.
                       now apply bool_decide_eq_true in Hnl.
                   --- right.
                       apply bool_decide_eq_false in Hnl; split; eauto with ticl.
                       apply (find_index_last_ex payload_eqb (fun x y : T => bool_decide_eq_true (x = y))).
      + (* h <> nl *)
        clear i.
        destruct Hi as (i & Hi).
        split.
        * eapply aul_qprog_eventually with
            (Ri:=fun q w =>
                   is_active w /\
                   exists h ts, q = h :: ts /\ (h = nl \/ (h <> nl /\ exists i, find_index payload_eqb nl ts = Some i)))
            (f:=fun q =>
                  match find_index payload_eqb nl q with
                  | None => length q
                  | Some v => v
                  end); eauto with ticl.
          -- split; [assumption|].
             exists h, ts; split; eauto with ticl.
          -- intros q w' (Ha' & h' & ts' & -> & [-> | (Hnl' & ?)]) Hd'.
             ++ right.
                eapply (au_qprog_bind_r (b:=false)).
                ** apply aur_pop_cons; eauto with ticl; csplit; eauto with ticl.
                ** eapply (au_qprog_bind_r (b:=false)).
                   --- apply (equiv_ifsome_some (b:=true)).
                       cleft.
                       apply axr_push; eauto with ticl.
                   --- cleft.
                       csplit; eauto with ticl.
             ++ left.
                destruct H as (i' & Hi').
                eapply (au_qprog_bind_r (b:=true)).
                ** apply aur_pop_cons; eauto with ticl; csplit; eauto with ticl.
                ** eapply (au_qprog_bind_r (b:=true)).
                   --- apply (equiv_ifsome_some (b:=true)).
                       cleft.
                       apply axr_push; eauto with ticl.
                   --- cbn.
                       cleft.
                       apply axr_qprog_ret; eauto with ticl.
                       exists tt; split2; eauto with ticl.
                       split.
                       +++ split; [constructor|].
                           destruct ts'; cbn; try solve [inv Hi'].
                           exists t, (ts' ++ [h']); split; eauto with ticl.
                           rewrite find_index_cons in Hi'.
                           destruct (bool_decide (t = nl)) eqn:Hnl''; inv Hi'.
                           *** apply bool_decide_eq_true in Hnl''; subst.
                               now left.
                           *** right; split.
                               ---- now apply bool_decide_eq_false in Hnl''.
                               ---- destruct (find_index payload_eqb nl ts') eqn:Hts'; inv H0.
                                    exists n.
                                    now apply find_index_app_l.
                       +++ (* variant *)
                         pose proof (bool_decide_eq_false_2 (h' = nl) Hnl') as Hmiss.
                         rewrite Hmiss, Hi'; cbn.
                         erewrite find_index_app_l; eauto with ticl.
        * eapply (ax_qprog_bind_r_eq (B:=B) (b:=true)).
          -- apply axr_pop_cons; eauto with ticl; csplit; eauto with ticl.
          -- eapply (au_qprog_bind_r (b:=true)).
             ++ eapply (equiv_ifsome_some (b:=true)).
                cleft.
                eapply axr_push; eauto with ticl.
             ++ cbn.
                cleft.
                apply axr_qprog_ret; eauto with ticl.
                split2; [reflexivity | constructor |].
                split; [constructor|].
                destruct ts; try solve [inv Hi].
                exists t, (ts ++ [h]); intuition.
                destruct (bool_decide (t = nl)) eqn:Hnl'; inv Hi.
                ** apply bool_decide_eq_true in Hnl'; subst; eauto with ticl.
                ** right.
                   rewrite Hnl' in H0.
                   destruct (find_index payload_eqb nl ts) eqn:Hts; inv H0.
                   split.
                   --- now apply bool_decide_eq_false in Hnl'.
                   --- exists n.
                       now apply find_index_app_l.
  Qed.
  End Rotate.
End Queue.

