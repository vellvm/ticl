From Stdlib Require Import
  Basics
  Classes.Morphisms
  Arith.PeanoNat
  Lia.

From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  Logic.Kripke
  CTree.Logic.Trans
  CTree.Logic.CanStep
  Logic.Setoid
  CTree.Logic.EX
  Logic.Core.

Generalizable All Variables.

Import CTreeNotations TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.

(** * TICL logic lemmas on ctrees and the exists-always [EG] operator *)
Section BasicLemmas.
  Context {E B: Type -> Type} {X: Type}.

  (** A visible event in an active world satisfies [EG φ] if and only if it satisfies [φ] and, having asked, satisfies [EG φ]. *)
  Lemma eg_vis_ask: forall {Y} (e: E Y) (k: Y -> ctree E B X) w (φ : ticll E),
      is_active w ->
      (<( {Vis e k}, w |=L φ )> /\ <( {Vis e k}, {Pas e} |=L EG φ )>) <->
         <( {Vis e k}, w |=L EG φ )>.
  Proof.
    intros * Ha; ticl_normalize.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; [exact Hφ|].
      exists (Vis e k), (Pas e); split; [apply ktrans_vis_ask; auto | exact H].
    - cdestruct H.
      split; [eauto with ticl|].
      apply ktrans_vis_ask in TR as (-> & Heqt); auto.
      now rewrite Heqt in H.
  Qed.

  (** A visible event that asked satisfies [EG φ] if and only if it satisfies [φ] and its continuation [k v] satisfies [EG φ] for some answer [v]. *)
  Lemma eg_vis_rcv: forall {Y} (e: E Y) (k: Y -> ctree E B X) (φ : ticll E),
      (<( {Vis e k}, {Pas e} |=L φ )> /\ exists v, <( {k v}, {Act e v} |=L EG φ )>) <->
         <( {Vis e k}, {Pas e} |=L EG φ )>.
  Proof.
    ticl_normalize.
    split; intros.
    - destruct H as (Hφ & v & H).
      csplit; [exact Hφ|].
      exists (k v), (Act e v); split; [apply ktrans_vis_rcv; exists v; auto | exact H].
    - cdestruct H.
      split; [eauto with ticl|].
      apply ktrans_vis_rcv in TR as (v & -> & Heqt).
      rewrite Heqt in H; exists v; exact H.
  Qed.

  (** A visible branch satisfies [EG φ] if and only if it satisfies [φ] and its continuation [k y] satisfies [EG φ] for some [y]. *)
  Lemma eg_brS: forall {Y} (c: B Y) (k: Y -> ctree E B X) w (φ : ticll E),
      (<( {BrS c k}, w |=L φ )> /\ exists (y: Y), <( {k y}, w |=L EG φ )>) <->
        <( {BrS c k}, w |=L EG φ )>.
  Proof.
    ticl_normalize.
    split; intros.
    - destruct H as (Hφ & y & H).
      csplit; eauto with ticl.
      exists (k y), w; split; eauto with ticl.
      apply ticl_not_done in Hφ.
      apply ktrans_brS.
      exists y; eauto with ticl.
    - cdestruct H.
      apply ktrans_brS in TR as (y & Heqt & -> & ?).
      split; eauto with ticl.
      rewrite Heqt in H.
      exists y.
      apply H.
  Qed.

  (** A visible step satisfies [EG φ] if and only if it satisfies [φ] and its continuation satisfies [EG φ]. *)
  Lemma eg_step: forall (t: ctree E B X) w (φ : ticll E),
      (<( {Step t}, w |=L φ )> /\ <( t, w |=L EG φ )>) <->
        <( {Step t}, w |=L EG φ )>.
  Proof.
    ticl_normalize.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; eauto with ticl.
      exists t, w; split; eauto with ticl.
      apply ticl_not_done in Hφ.
      apply ktrans_step; eauto with ticl.
    - cdestruct H.
      apply ktrans_step in TR as (Heqt & -> & ?).
      split; eauto with ticl.
      now rewrite Heqt in H.
  Qed.

  (** A hidden branch satisfies [EG φ] if it satisfies [φ] and some branch has
      a successor satisfying [EG φ]. *)
  Lemma eg_br: forall {Y} (c: B Y) (k: Y -> ctree E B X) w (φ : ticll E),
      <( {Br c k}, w |=L φ )> ->
      (exists y t' w', |k y, w| ↦ |t', w'| /\ <( t', w' |=L EG φ )>) ->
      <( {Br c k}, w |=L EG φ )>.
  Proof.
    ticl_normalize.
    intros * Hφ (y & t' & w' & TR & H).
    csplit; eauto with ticl.
    exists t', w'; split; eauto with ticl.
    apply ktrans_br; eauto with ticl.
  Qed.

  (** Inversion of [EG φ] at a hidden branch: some branch has a successor satisfying [EG φ]. *)
  Lemma eg_br_inv: forall {Y} (c: B Y) (k: Y -> ctree E B X) w (φ : ticll E),
      <( {Br c k}, w |=L EG φ )> ->
      <( {Br c k}, w |=L φ )> /\
      (exists y t' w', |k y, w| ↦ |t', w'| /\ <( t', w' |=L EG φ )>).
  Proof.
    ticl_normalize.
    intros * H.
    cdestruct H; split; eauto with ticl.
    apply ktrans_br in TR as (y & TR); eauto with ticl.
  Qed.

  (** A stuck tree does not satisfy [EG φ]; it does not step. *)
  Lemma eg_stuck: forall w (φ : ticll E),
      ~ <( {Stuck: ctree E B X}, w |=L EG φ )>.
  Proof.
    intros * H.
    cdestruct H; subst.
    now apply ktrans_stuck in TR.
  Qed.

  (** A return tree does not satisfy [EG φ]; it does not infinitely step. *)
  Lemma eg_ret: forall (x: X) w (φ : ticll E),
      ~ <( {Ret x: ctree E B X}, w |=L EG φ )>.
  Proof.
    intros * H.
    cdestruct H.
    assert(Hd: not_done w) by now apply ticl_not_done in Hp.
    destruct Hd as [o].
    apply ktrans_done in TR as (-> & Heqt).
    rewrite Heqt in H.
    now apply eg_stuck in H.
  Qed.

End BasicLemmas.
