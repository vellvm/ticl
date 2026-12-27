From Stdlib Require Import
  Relations
  Program.Basics
  Classes.Morphisms.

From TICL Require Export
  Logic.World.

From TICL Require Import
  Utils.Utils.

Generalizable All Variables.

(** * Ticl Kripke model *)
(** We define Ticl abstractly over a family of models [M] parametrized by an indexed event
    signature [E] and a branch signature [B].
    The models are equipped with a transition relation [ktrans], a notion of world [World E] and a notion of done [is_live].

    The abstract model is extensible, for example if we want to define Ticl in terms of a new coinductive tree
    we can simply give an instance of the Kripke class for the new coinductive tree and obtain a new Ticl logic.
*)
Class Kripke (M: (Type -> Type) -> (Type -> Type) -> Type -> Type) (E B: Type -> Type) := {

    (* - [ktrans] the transition relation over [M X * W] *)
    ktrans {X}: M E B X -> World E -> M E B X -> World E -> Prop;

    (* - [ktrans] only if [is_live] *)
    ktrans_is_live {X}: forall (t t': M E B X) (w w': World E),
      ktrans t w t' w' ->
      is_live w;
  }.

Declare Scope ticl_scope.
Local Open Scope ticl_scope.
Delimit Scope ticl_scope with ticl.

(** * Transition relation notation *)
(** Level 0 would clash with [|] in other term notations. *)
#[warnings="-closed-notation-not-level-0"]
Notation "| t , w | ↦ | t' , w' | " :=
  (ktrans t w t' w')
    (at level 48,
      right associativity): ticl_scope.

(** * [can_step] relation *)
(** [can_step] is the relation that says that a model [m] can step from world [w],
if there exists a model [m'] and a world [w'] such that [m] can step to [m'] from [w] to [w']. *)
Definition can_step `{Kripke M E B} {X} (m: M E B X) (w: World E): Prop :=
  exists m' w', | m,w |  ↦ | m',w' |.

Lemma can_step_is_live `{Kripke M E B} {X}: forall (t: M E B X) w,
    can_step t w ->
    is_live w.
Proof.
  intros.
  destruct H0 as (t' & w' & TR).
  now apply ktrans_is_live in TR.
Qed.
Global Hint Resolve can_step_is_live: ticl.

(** [kripke_step next current] is [ktrans] with the successor first, the
    orientation [Acc]/[well_founded] expect. *)
Definition kripke_step `{Kripke M E B} {X}
    (next current : M E B X * World E) : Prop :=
  ktrans (fst current) (snd current) (fst next) (snd next).

Ltac world_inv :=
  match goal with
  | [H: @Live ?E ?o = ?w |- _] => dependent destruction H
  | [H: @Done ?E ?X ?o ?x = ?w |- _] => dependent destruction H
  | [H: ?w = @Live ?E ?o |- _] => dependent destruction H
  | [H: ?w = @Done ?E ?X ?o ?x |- _] => dependent destruction H
  | [H: @Pure ?E = ?o |- _] => dependent destruction H
  | [H: @Pas ?E ?Y ?e = ?o |- _] => dependent destruction H
  | [H: @Act ?E ?Y ?e ?v = ?o |- _] => dependent destruction H
  | [H: ?o = @Pure ?E |- _] => dependent destruction H
  | [H: ?o = @Pas ?E ?Y ?e |- _] => dependent destruction H
  | [H: ?o = @Act ?E ?Y ?e ?v |- _] => dependent destruction H
  end.
Global Hint Extern 2 => world_inv: ticl.

Ltac ktrans_inv :=
  match goal with
  | [H: | ?t, ?w | ↦ | ?t', ?w' | |- can_step ?t ?w] =>
      exists t', w'; apply H
  | [H: | ?t, ?w | ↦ | ?t', ?w' | |- is_live ?w] =>
      apply ktrans_is_live with t t' w'; apply H
  end.
Global Hint Extern 2 => ktrans_inv: ticl.
