(** * TICL-side facade over the [ctrees] library.

    TICL's model is [ctree E B X] from the [ctrees] library (opam package
    [rocq-ctree], branch [rocq9.3]).  This module re-exports everything a TICL development needs
    (the datatype and its combinators, [equ]/[sbisim]/[ssim] and the LTS
    [trans], the [fold]/[interp]/[interp_state] interpreters, the event
    sums and subevent machinery of [CTree.Event]) and adds the few TICL-only notations. *)
#[global] Set Warnings "-intuition-auto-with-star".
(** [ctrees] is universe polymorphic throughout; every TICL definition over
    [ctree] must be too, otherwise monomorphic universe instances fail to
    unify with the polymorphic lemmas (e.g. [sbisim_bind_eq]). *)
#[global] Set Universe Polymorphism.
(** Without this, a definition of type [ctree E B nat] gets its value universe
    minimised to [Set], which then cannot unify with the (monomorphic) [Kripke]
    class universe when the tree is used in a TICL formula. *)
#[global] Unset Universe Minimization ToSet.
From Stdlib Require Import Fin.

From ExtLib Require Import
  Structures.Functor
  Structures.Monad.

From CTree Require Export
  CTree
  Eq
  Interp.Fold
  Interp.FoldCTree
  Interp.FoldStateT.

From TICL Require Export Utils.Utils.

(** ctrees' state transformer [stateT S M A := S -> M (S * A)] (in [CTree.Utils.Iteration],
    copied from ITrees), used by the ctrees interpreters. *)
Export CTree.Utils.Iteration.Monads.
Export CTreeNotations EquNotations SBisimNotations SSimNotations.

Generalizable All Variables.

(** ctrees' [stateE S]: make [S] implicit on [Get] as it is on [Put]. *)
Arguments Get {S}.

(** [get]/[put] triggers for [stateE S]. These shadow ctrees' definitions of
    the same name (identical unfolding) but leave the result universe of the
    tree free: ctrees' [put] pins it to [Set], which rejects the dependent
    handler matches [fun _ e => match e in heapE X return ctree E B X with ...]
    whose index universe lies above [Set]. *)
Definition put {S E B} `{stateE S -< E} (s: S) : ctree E B unit :=
  CTree.trigger (subevent _ (Put s)).
Definition get {S E B} `{stateE S -< E} : ctree E B S :=
  CTree.trigger (subevent _ (@Get S)).

(** The library's LTS states [CTree.Eq.Main.Trans.S] shadow [nat]'s successor; restore it. *)
Abbreviation S := Datatypes.S.
Abbreviation fin' n := (Fin.t (S n)).

Create HintDb ctree.

Local Open Scope ctree_scope.

(** TICL-only loop notations, kept from the previous TICL core. *)
Notation "'continue'" :=
  (Ret (inl tt))
    (at level 60): ctree_scope.

Notation "'break'" :=
  (Ret (inr tt))
    (at level 60): ctree_scope.

Notation "'for' i 'to' '∞' b" :=
  (CTree.forever
     (fun (x: nat) =>
        b%ctree x ;;
        Ret (S x)) i%nat) (at level 64, right associativity): ctree_scope.

Notation "'loop' b" :=
  (@CTree.iter _ _ unit unit
     (fun 'tt => b) tt) (at level 64): ctree_scope.

Ltac desobs t :=
  let H := fresh "Heqt" in destruct (observe t) eqn:H.

(** Case analysis on an event sum: handler for [E1 +' E2] from handlers for each. *)
Definition h_sum {E1 E2: Type -> Type} {M: Type -> Type}
  (h1: E1 ~> M) (h2: E2 ~> M): E1 +' E2 ~> M :=
  fun _ e => match e with
          | inl1 e => h1 _ e
          | inr1 e => h2 _ e
          end.
Lemma guard_equ_node {E B X} (t u : ctree E B X) :
  t ≅ u -> Guard t ≅ Guard u.
Proof. apply guard_equ. Qed.

Lemma vis_equ_node {E B X Y} (e : E Y) (k1 k2 : Y -> ctree E B X) :
  (forall x, k1 x ≅ k2 x) -> Vis e k1 ≅ Vis e k2.
Proof. intro Hk. step. constructor. exact Hk. Qed.
Fixpoint guards {E B} {X} (n : nat) (t : ctree E B X) : ctree E B X :=
  match n with 0 => t | S n => Guard (guards n t) end.
Lemma bind_guards {E B : Type -> Type} {X Y : Type} n (t : ctree E B X) (k : X -> ctree E B Y) :
  (guards n t >>= k) ≅ guards n (t >>= k).
Proof.
  induction n; cbn [guards]; [reflexivity | rewrite bind_guard; apply guard_equ_node; exact IHn].
Qed.

Lemma guards_sbisim {E B : Type -> Type} {X : Type} n (t : ctree E B X) :
  guards n t ≃ t.
Proof. induction n; cbn [guards]; [reflexivity | rewrite sbisim_guard; exact IHn]. Qed.
Lemma translate_guards {E F B : Type -> Type} {X : Type} (f : E ~> F) k (t : ctree E B X) :
  translate f (guards k t) ≅ guards k (translate f t).
Proof.
  induction k as [|k IH]; cbn [guards]; [reflexivity|].
  rewrite translate_guard; apply guard_equ_node; exact IH.
Qed.

(** Pure silent divergence is preserved by execution and event relabelling. *)
Lemma bind_spin {E B : Type -> Type} {X Y : Type} (k : X -> ctree E B Y) :
  ((CTree.spin : ctree E B X) >>= k) ≅ CTree.spin.
Proof.
  __coinduction_equ R IH.
  change (equb eq (elem R) (GuardF ((CTree.spin : ctree E B X) >>= k)) (GuardF CTree.spin)).
  constructor; exact IH.
Qed.

Lemma translate_spin {E F B : Type -> Type} {X : Type} (f : E ~> F) :
  translate f (CTree.spin : ctree E B X) ≅ CTree.spin.
Proof.
  __coinduction_equ R IH.
  change (equb eq (elem R) (GuardF (translate f (CTree.spin : ctree E B X))) (GuardF CTree.spin)).
  constructor; exact IH.
Qed.

(** A tree raw-equivalent to its own guard is pure silent divergence. *)
Lemma guard_fixed_spin {E B : Type -> Type} {X : Type} (t : ctree E B X) :
  t ≅ Guard t -> t ≅ CTree.spin.
Proof.
  revert t; __coinduction_equ R CIH; intros t Ht.
  pose proof Ht as Ht0.
  step in Ht; cbn in Ht.
  change (equb eq (equ eq) (observe t) (GuardF t)) in Ht.
  change (equb eq (elem R) (observe t) (GuardF (CTree.spin : ctree E B X))).
  remember (GuardF t) as g eqn:Hg; destruct Ht; try discriminate.
  injection Hg as <-; constructor.
  apply CIH; rewrite REL; exact Ht0.
Qed.

(** The same holds for any positive number of guards per unfolding. *)
Lemma guards_fixed_spin {E B : Type -> Type} {X : Type} k (t : ctree E B X) :
  t ≅ guards (S k) t -> t ≅ CTree.spin.
Proof.
  assert (Hp : forall n (u v : ctree E B X), u ≅ v -> guards n u ≅ guards n v).
  { induction n as [|n IH]; intros u v H; cbn [guards]; [exact H|apply guard_equ_node, IH, H]. }
  assert (Hg : forall n (u : ctree E B X), guards n (Guard u) = Guard (guards n u)).
  { induction n as [|n IH]; intro u; cbn [guards]; [reflexivity|now rewrite IH]. }
  revert t; __coinduction_equ R CIH; intros t Ht.
  pose proof Ht as Ht0.
  step in Ht; cbn [guards] in Ht.
  change (equb eq (equ eq) (observe t) (GuardF (guards k t))) in Ht.
  change (equb eq (elem R) (observe t) (GuardF (CTree.spin : ctree E B X))).
  remember (GuardF (guards k t)) as g eqn:Hgk in Ht; destruct Ht; try discriminate.
  injection Hgk as ->; constructor.
  apply CIH.
  transitivity (guards k t); [exact REL|].
  transitivity (guards k (guards (S k) t)); [apply Hp, Ht0|].
  cbn [guards]; rewrite Hg; apply guard_equ_node, Hp; symmetry; exact REL.
Qed.
