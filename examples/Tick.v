From TICL Require Import
  CTree.Core
  Logic.Core
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.EG
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.Trans
  CTree.Logic.Bind
  CTree.Logic.Iter
  CTree.Logic.CanStep.

From Coinduction Require Import all.

Generalizable All Variables.

Import CTree TiclNotations.
Local Open Scope ctree_scope.
Local Open Scope ticl_scope.

Variant tickE: Type -> Type :=
  | Tick : tickE unit
  | Tock : tickE unit.

Definition tick: ctree tickE B2 unit := CTree.trigger Tick.
Definition tock: ctree tickE B2 unit := CTree.trigger Tock.

Section TickTock.
  (** * Example 1: Non-det loop calling tick *)
  (** The choices are observable scheduling choices, hence visible ([brS2]). *)
  Definition tocker: ctree tickE B2 unit :=
    CTree.iter
      (fun _ : unit =>
         CTree.map inl
           (brS2
              (brS2 tick tock)
              tick))
      tt.

  (** * Specification *)
  (** There exists an infinite path that will allways [tock]: every world is
      either waiting on [Tock] or has just received its answer. *)
  Local Ltac tock_now :=
    solve [csplit; auto with ticl | cleft; csplit; auto with ticl | cright; csplit; auto with ticl].

  Example eg_tock:
    <( tocker, {Act Tock tt} |=L EG (pas {fun _ e => existT _ _ e = existT _ _ Tock}
                                  \/ act {fun _ e _ => existT _ _ e = existT _ _ Tock}) )>.
  Proof.
    unfold tocker.
    apply eg_iter with (R:=fun 'tt (w: World _) => w = Act Tock tt); auto with ticl.
    intros [] w ->.
    split.
    - tock_now.
    - unfold CTree.map, brS2; fold_monad_bind.
      rewrite bind_br; setoid_rewrite bind_step.
      apply (en_brS (b:=true)); split; [tock_now|].
      exists true; cbn -[Monad.bind].
      rewrite bind_br; setoid_rewrite bind_step.
      apply (eu_brS (b:=true)).
      right; split; [tock_now|].
      exists false; cbn -[Monad.bind].
      unfold tock, CTree.trigger.
      rewrite bind_vis.
      apply (eu_vis_ask (b:=true)); [constructor|].
      right; split; [tock_now|].
      apply (eu_vis_rcv (b:=true)).
      right; split; [tock_now|].
      exists tt.
      rewrite bind_ret_l.
      apply (eu_ret (b:=true)).
      cleft.
      apply ret_ret; [constructor |].
      exists tt; intuition.
  Qed.
End TickTock.
