From Stdlib Require Import
  Basics
  Arith.Wf_nat
  Classes.Morphisms.

From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  CTree.Logic.Trans
  CTree.Logic.CanStep
  Logic.Core
  CTree.Logic.EX.

Set Implicit Arguments.
Generalizable All Variables.

Import CTreeNotations TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
  
(** * TICL logic lemmas on ctrees and the exists-until [EU] operator *)
Section BasicLemmas.
  Context {E B: Type -> Type} {X: Type}.

  (** A stuck tree satisfies [φ EU ψ] if and only if it satisfies [ψ]. *)
  Lemma eu_stuck: forall {b: bool} w (φ: ticll E) (ψ: ticl E (opt X b)),
      <( {Stuck: ctree E B X}, w |= φ EU ψ )> <->
      <( {Stuck: ctree E B X}, w |= ψ )>.
  Proof.
    split; intros.
    - cdestruct H; auto with ticl.
      cdestruct H.
      now apply ktrans_stuck in TR.
    - now cleft.
  Qed.

  (** A return tree satisfies [φ EU ψ] if and only if it satisfies [ψ] or [φ EN ψ]. *)
  Lemma eu_ret: forall {b: bool} (r: X) w (φ: ticll E) (ψ: ticl E (opt X b)),
      <( {Ret r: ctree E B X}, w |= ψ \/ φ EN ψ )> <->
      <( {Ret r: ctree E B X}, w |= φ EU ψ )>.
  Proof.
    intros b r w φ ψ; split; intro H; cdestruct H.
    - now cleft.
    - exfalso; eapply (en_ret (b:=b)); exact H.
    - now cleft.
    - exfalso; eapply (en_ret (b:=b)); exact H.
  Qed.

  (** A hidden branch satisfies [φ EU ψ] if it satisfies [φ] and some
      successor of some branch satisfies [φ EU ψ]. *)
  Lemma eu_br: forall {b: bool} {Y} (c: B Y) (k: Y -> ctree E B X)
      w (φ: ticll E) (ψ: ticl E (opt X b)),
      <( {Br c k}, w |=L φ )> ->
      (exists (y: Y) t' w', |k y, w| ↦ |t', w'| /\
        <( t', w' |= φ EU ψ )>) ->
      <( {Br c k}, w |= φ EU ψ )>.
  Proof.
    intros b Y c k w φ ψ Hφ Hnext.
    cright; apply (en_br (b:=b)); split; assumption.
  Qed.

  (** A visible choice satisfies [φ EU ψ] if and only if it satisfies [ψ]
      or it satisfies [φ] and some branch satisfies [φ EU ψ]. *)
  Lemma eu_brS: forall {b: bool} {Y} (c: B Y) (k: Y -> ctree E B X)
      w (φ: ticll E) (ψ: ticl E (opt X b)),
      (<( {BrS c k}, w |= ψ )> \/
         <( {BrS c k}, w |=L φ )> /\
           exists (y: Y), <( {k y}, w |= φ EU ψ )>) <->
        <( {BrS c k}, w |= φ EU ψ )>.
  Proof.
    intros; symmetry.
    rewrite (equiv_eu_en (b:=b)) at 1.
    now rewrite ticl_or, (en_brS (b:=b)).
  Qed.

  (** A visible step satisfies [φ EU ψ] if and only if it satisfies [ψ]
      or it satisfies [φ] and its continuation satisfies [φ EU ψ]. *)
  Lemma eu_step: forall {b: bool} (t: ctree E B X)
      w (φ: ticll E) (ψ: ticl E (opt X b)),
      (<( {Step t}, w |= ψ )> \/
         <( {Step t}, w |=L φ )> /\ <( t, w |= φ EU ψ )>) <->
        <( {Step t}, w |= φ EU ψ )>.
  Proof.
    intros; symmetry.
    rewrite (equiv_eu_en (b:=b)) at 1.
    now rewrite ticl_or, (en_step (b:=b)).
  Qed.

  (** A visible event in an active world satisfies [φ EU ψ] if and only if it
      satisfies [ψ] or it satisfies [φ] and, having asked, satisfies [φ EU ψ]. *)
  Lemma eu_vis_ask: forall {b: bool} {Y} (e: E Y) (k: Y -> ctree E B X)
      w (φ: ticll E) (ψ: ticl E (opt X b)),
      is_active w ->
      (<( {Vis e k}, w |= ψ )> \/
         <( {Vis e k}, w |=L φ )> /\
           <( {Vis e k}, {Pas e} |= φ EU ψ )>) <->
        <( {Vis e k}, w |= φ EU ψ )>.
  Proof.
    intros * Ha; symmetry.
    rewrite (equiv_eu_en (b:=b)) at 1.
    now rewrite ticl_or, en_vis_ask by exact Ha.
  Qed.

  (** A visible event that asked satisfies [φ EU ψ] if and only if it satisfies [ψ]
      or it satisfies [φ] and some answer satisfies [φ EU ψ]. *)
  Lemma eu_vis_rcv: forall {b: bool} {Y} (e: E Y) (k: Y -> ctree E B X)
      (φ: ticll E) (ψ: ticl E (opt X b)),
      (<( {Vis e k}, {Pas e} |= ψ )> \/
         <( {Vis e k}, {Pas e} |=L φ )> /\
           exists (v: Y), <( {k v}, {Act e v} |= φ EU ψ )>) <->
        <( {Vis e k}, {Pas e} |= φ EU ψ )>.
  Proof.
    intros; symmetry.
    rewrite (equiv_eu_en (b:=b)) at 1.
    now rewrite ticl_or, (en_vis_rcv (b:=b)).
  Qed.
End BasicLemmas.
