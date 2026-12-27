
From Stdlib Require Import
  Nat
  Strings.String.

From stdpp Require gmap strings.
Import stdpp.base (lookup, insert).
Import stdpp.gmap (gmap).
Import stdpp.fin_maps (lookup_insert_eq, lookup_insert_ne).

From TICL Require Import Utils.

(** * Utility lemmas about maps over strings *)
Module Ctx.
  Definition Ctx := gmap string nat.

  Definition assert1 c (m: Ctx) (p: nat -> Prop) :=
    exists v, lookup c m = Some v /\ p v.

  Definition assert2 c1 c2 (m: Ctx) (r: nat -> nat -> Prop) :=
    exists v1 v2, lookup c1 m = Some v1 /\ lookup c2 m = Some v2 /\ r v1 v2.

  Lemma assert1_add_eq: forall c (v: nat) (m: Ctx) p,
      p v ->
      assert1 c (insert c v m) p.
  Proof.
    intros; exists v; split; [apply lookup_insert_eq | assumption].
  Qed.

  Lemma assert1_add_neq: forall c1 c2 (v: nat) (m: Ctx) p,
      assert1 c1 m p ->
      c1 <> c2 ->
      assert1 c1 (insert c2 v m) p.
  Proof.
    intros * (v1 & Hc1 & Hv1) Hne.
    exists v1; split; [| exact Hv1].
    rewrite (lookup_insert_ne m); [exact Hc1 | now apply not_eq_sym].
  Qed.

  Lemma assert2_add_l: forall c1 c2 (v1 v2: nat) (m: Ctx) p,
      c1 <> c2 ->
      p v1 v2 ->
      assert2 c1 c2 (insert c1 v1 (insert c2 v2 m)) p.
  Proof.
    intros * Hne Hp.
    exists v1, v2; split; [apply lookup_insert_eq | split; [| exact Hp]].
    rewrite (lookup_insert_ne (insert c2 v2 m)) by exact Hne.
    apply lookup_insert_eq.
  Qed.
End Ctx.
