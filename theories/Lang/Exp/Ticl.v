From Stdlib Require Import
  Nat
  Strings.String
  Arith.PeanoNat.

From stdpp Require base.
Import stdpp.base (lookup).

From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.State
  CTree.Events.Writer
  CTree.Logic.Trans
  Logic.Core
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.Bind
  CTree.Logic.CanStep
  CTree.Logic.State
  Lang.Exp.Syntax
  Utils.Maps.

Generalizable All Variables.

Import CTree TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope nat_scope.
Local Open Scope heapimp_scope.
Local Open Scope string_scope.

(** * Temporal lemmas for expressions, comparisons and store observations *)
Import Ctx.

Section Lemmas.
  Context {B: Type -> Type}.
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  Local Abbreviation instr_stateE := (@instr_stateE Mem B).

  (** Utility lemmas *)
  Lemma var_eq{X}: forall (p: ctreeW Mem B X) c v m,
      lookup c (store m) = Some v ->
      <( p, {Observed m} |=L obs <p{ c =? v }> )>.
  Proof.
    intros.
    apply ticl_act; eauto with ticl.
  Qed.

  Lemma var_ge{X}: forall (p: ctreeW Mem B X) c v v' m,
      v' >= v ->
      lookup c (store m) = Some v' ->
      <( p, {Observed m} |=L obs <p{ c >=? v }> )>.
  Proof.
    intros.
    apply ticl_act; eauto with ticl.
    constructor.
    exists v'; intuition.
  Qed.

  Lemma var_le{X}: forall (p: ctreeW Mem B X) c v v' m,
      v' <= v ->
      lookup c (store m) = Some v' ->
      <( p, {Observed m} |=L obs <p{ c <=? v }> )>.
  Proof.
    intros.
    apply ticl_act; eauto with ticl.
    constructor.
    exists v'; intuition.
  Qed.

  (** An interpreted [Ret] returns its value and the unchanged state in one step
      with a native pre-return postcondition. Generic in [E]/[h] so its universes
      stay flexible. *)
  Lemma axr_state_ret_eq{E Σ W X} (h: E ~> stateT Σ (ctreeW W B)): forall (x: X) σ (w: WorldW W),
      is_live w ->
      <( {interp_state h (Ret x: ctree E B X) σ}, w |=R ret= {(σ, x)} w )>.
  Proof.
    intros.
    rewrite interp_state_ret.
    apply ret_ret; eauto with ticl.
  Qed.

  (** Comparing [x] and [c] returns a boolean [b] in one step *)
  Lemma axr_ccomp_lt: forall x (c: string) b mem w (v: nat),
      lookup c (store mem) = Some v ->
      b = Nat.ltb x v ->
      is_live w ->
      <( {instr_comp <b{ x <? c }> mem}, {w} |=R ret= {(mem, b)} {w} )>.
  Proof.
    intros; subst b.
    Opaque Nat.ltb.
    unfold instr_comp, instr_stateE; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
            rewrite interp_state_get || rewrite bind_ret_l).
    cbn -[Monad.bind lookup].
    rewrite H; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
    apply ret_ret; eauto with ticl.
  Qed.

  (** Constant expressions are evaluated to the constant in one step *)
  Lemma axr_cexp_const: forall (v v': nat) mem mem' w w',
      v = v' ->
      mem = mem' ->
      w = w' ->
      is_live w ->
      <( {instr_exp <e{ v }> mem}, w |=R ret= {(mem', v')} w' )>.
  Proof.
    intros; subst.
    unfold instr_exp, instr_stateE; cbn -[Monad.bind lookup].
    now apply axr_state_ret_eq.
  Qed.

  (** Adding [v1] to [c] returns [v2] in one step *)
  Lemma axr_cexp_add: forall (c: string) (v0 v1 v2: nat) mem mem' w w',
      lookup c (store mem) = Some v0  ->
      v2 = v0 + v1 ->
      mem = mem' ->
      w = w' ->
      is_live w ->
      <( {instr_exp <e{ c + v1 }> mem}, w |=R ret= {(mem', v2)} w' )>.
  Proof.
    intros; subst.
    unfold instr_exp, instr_stateE; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
            rewrite interp_state_get || rewrite bind_ret_l).
    cbn -[Monad.bind lookup]; rewrite H; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
    apply ret_ret; eauto with ticl.
  Qed.

  (** Subtracting [v1] from [c] returns [v2] in one step *)
  Lemma axr_cexp_sub: forall (c: string) (v0 v1 v2: nat) mem mem' w w',
      lookup c (store mem) = Some v0  ->
      v2 = v0 - v1 ->
      mem = mem' ->
      w = w' ->
      is_live w ->
      <( {instr_exp <e{ c - v1 }> mem}, w |=R ret= {(mem', v2)} w' )>.
  Proof.
    intros; subst.
    unfold instr_exp, instr_stateE; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
            rewrite interp_state_get || rewrite bind_ret_l).
    cbn -[Monad.bind lookup]; rewrite H; cbn -[Monad.bind lookup].
    repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
    apply ret_ret; eauto with ticl.
  Qed.
End Lemmas.
