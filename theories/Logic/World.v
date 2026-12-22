From Stdlib Require Import
  Relations
  Program.Equality
  Classes.Morphisms.

From TICL Require Import
  Utils.Utils.

Generalizable All Variables.

(** * Kripke worlds over an indexed event signature [E : Type -> Type] *)

(** What the environment last saw: nothing ([Pure]), a question [e] whose
    answer is pending ([Pas e]), or the answer [v] to question [e] ([Act e v]). *)
Variant Obs (E: Type -> Type) :=
  | Pure
  | Pas {Y} (e : E Y)
  | Act {Y} (e : E Y) (v : Y).
Create HintDb ticl.
Global Hint Constructors Obs: ticl.

Arguments Pure {E}.
Arguments Pas {E} {Y} e.
Arguments Act {E} {Y} e v.

(** A world is an observation plus the returned value once the computation is
    done: [Live o] is "(o, no return yet)", [Done o x] is "(o, returned x)". *)
Variant World (E: Type -> Type) :=
  | Live (o : Obs E)
  | Done {X} (o : Obs E) (x : X).
Global Hint Constructors World: ticl.

Arguments Live {E} o.
Arguments Done {E} {X} o x.
Coercion Live : Obs >-> World.

Variant act_with {E} (R: forall Y, E Y -> Y -> Prop) : World E -> Prop :=
  | ActWith {Y}: forall (e: E Y) (v: Y),
      R Y e v -> act_with R (Live (Act e v)).
Global Hint Constructors act_with: ticl.

Variant pas_with {E} (R: forall Y, E Y -> Prop) : World E -> Prop :=
  | PasWith {Y}: forall (e: E Y),
      R Y e -> pas_with R (Live (Pas e)).
Global Hint Constructors pas_with: ticl.

Variant done_with {E} {X} (R: X -> World E -> Prop): World E -> Prop :=
  | DoneWith (o: Obs E) (x: X): R x (Live o) -> done_with R (Done o x).
Global Hint Constructors done_with: ticl.

(** Terminal postconditions are covariant without changing their predecessor world. *)
Lemma done_with_mono {E X} (P Q : X -> World E -> Prop) :
  (forall x w, P x w -> Q x w) ->
  forall wd, done_with P wd -> done_with Q wd.
Proof.
  intros HPQ wd H; destruct H; constructor; now apply HPQ.
Qed.

Definition done_eq {E} {X} (x: X): World E -> Prop :=
  @done_with E X (fun x' w' => x = x').

Variant done_of {E} {X} (x: X): relation (World E) :=
  | DoneOf (o: Obs E): done_of x (Live o) (Done o x).
Global Hint Constructors done_of: ticl.

Lemma done_of_eq {E} {X}: forall (x: X) (w wd: World E),
    done_of x w wd <-> done_with (fun x' w' => x = x' /\ w = w') wd.
Proof.
  split; intros H; inversion H; intuition auto with ticl; subst; constructor.
Qed.

Global Hint Unfold done_eq: ticl.

Variant not_done {E}: World E -> Prop :=
  | NotDone (o: Obs E): not_done (Live o).
Global Hint Constructors not_done: ticl.

Variant is_done {E} X: World E -> Prop :=
  | IsDone (o: Obs E) (x: X): is_done X (Done o x).
Global Hint Constructors is_done: ticl.

(** Active worlds can ask a new question: nothing is pending. *)
Variant is_active {E}: World E -> Prop :=
  | ActivePure: is_active (Live Pure)
  | ActiveAct {Y} (e: E Y) (v: Y): is_active (Live (Act e v)).
Global Hint Constructors is_active: ticl.

Lemma is_active_not_done {E}: forall (w: World E),
    is_active w -> not_done w.
Proof. intros w H; destruct H; constructor. Qed.
Global Hint Resolve is_active_not_done: ticl.

Definition not_done_dec {E}: forall (w: World E),
    {not_done w} + {exists X, is_done X w}.
Proof.
  destruct w.
  - left; constructor.
  - right; eexists; constructor.
Qed.
