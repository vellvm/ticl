From Stdlib Require Import
  Basics
  Classes.Morphisms.

From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  Logic.Core.

Generalizable All Variables.

Import CTreeNotations TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.

(** * Lemmas on the structure of ctrees and the always [AG] operator *)
Section BasicLemmas.
  Context {E B: Type -> Type} {X: Type}.

  (** Vis iff lemma for always [AG]: a visible event first asks from an active world. *)
  Lemma ag_vis_ask: forall {Y} (e: E Y) (k: Y -> ctree E B X) w (φ : ticll E),
      is_active w ->
      (<( {Vis e k}, w |=L φ )> /\ <( {Vis e k}, {Pas e} |=L AG φ )>) <->
         <( {Vis e k}, w |=L AG φ )>.
  Proof.
    intros * Ha.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; [exact Hφ | now apply can_step_vis_ask |].
      intros t' w' TR.
      apply ktrans_vis_ask in TR as (-> & Heq); auto.
      now rewrite Heq.
    - cdestruct H.
      split; [eauto with ticl|].
      apply H; apply ktrans_vis_ask; auto.
  Qed.

  (** Vis iff lemma for always [AG]: a visible event that asked receives any answer. *)
  Lemma ag_vis_rcv: forall {Y} (e: E Y) (k: Y -> ctree E B X) (v: Y) (φ : ticll E),
      (<( {Vis e k}, {Pas e} |=L φ )> /\ forall v, <( {k v}, {Act e v} |=L AG φ )>) <->
         <( {Vis e k}, {Pas e} |=L AG φ )>.
  Proof.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; [exact Hφ | now apply (can_step_vis_rcv e k v) |].
      intros t' w' TR.
      apply ktrans_vis_rcv in TR as (v' & -> & Heq).
      rewrite Heq; apply H.
    - cdestruct H.
      split; [eauto with ticl|].
      intro v'; apply H; apply ktrans_vis_rcv; exists v'; auto.
  Qed.

  (** Visible branch iff lemma for always [AG] *)
  Lemma ag_brS: forall {Y} (c: B Y) (k: Y -> ctree E B X) (y: Y) w (φ : ticll E),
      (<( {BrS c k}, w |=L φ )> /\ forall (y: Y), <( {k y}, w |=L AG φ )>) <->
        <( {BrS c k}, w |=L AG φ )>.
  Proof.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; eauto with ticl.
      + apply ticl_is_live in Hφ.
        apply (can_step_brS c k y); eauto with ticl.
      + intros t' w' TR.
        apply ktrans_brS in TR as (y' & Heq & -> & Hd).
        rewrite Heq; apply H.
    - cdestruct H.
      split; [eauto with ticl|].
      intro y'.
      apply H, ktrans_brS; exists y'; eauto with ticl.
  Qed.

  (** Visible step iff lemma for always [AG] *)
  Lemma ag_step: forall (t: ctree E B X) w (φ : ticll E),
      (<( {Step t}, w |=L φ )> /\ <( t, w |=L AG φ )>) <->
        <( {Step t}, w |=L AG φ )>.
  Proof.
    split; intros.
    - destruct H as (Hφ & H).
      csplit; eauto with ticl.
      + apply ticl_is_live in Hφ.
        apply can_step_step; eauto with ticl.
      + intros t' w' TR.
        apply ktrans_step in TR as (Heq & -> & Hd).
        now rewrite Heq.
    - cdestruct H.
      split; [eauto with ticl|].
      apply H, ktrans_step; eauto with ticl.
  Qed.

  (** Hidden branch lemma for always [AG]: all successors of all branches
      satisfy [AG φ] and at least one branch can step. *)
  Lemma ag_br: forall {Y} (c: B Y) (k: Y -> ctree E B X) w (φ : ticll E),
      <( {Br c k}, w |=L φ )> ->
      (exists y, can_step (k y) w) ->
      (forall y t' w', |k y, w| ↦ |t', w'| -> <( t', w' |=L AG φ )>) ->
      <( {Br c k}, w |=L AG φ )>.
  Proof.
    intros * Hφ Hs Hk; csplit; eauto with ticl.
    - now apply can_step_br.
    - intros t' w' TR.
      apply ktrans_br in TR as (y & TR); eauto with ticl.
  Qed.

  (** Stuckness lemma for always [AG]: no AG formula for stuck as it doesn't step *)
  Lemma ag_stuck: forall w (φ : ticll E),
      ~ <( {Stuck: ctree E B X}, w |=L AG φ )>.
  Proof.
    intros * H.
    cdestruct H; subst.
    now apply can_step_stuck in Hs.
  Qed.

  (** Return lemma for always [AG]: no AG formula for return as it doesn't step always *)
  Lemma ag_ret: forall (x: X) w (φ : ticll E),
      ~ <( {Ret x: ctree E B X}, w |=L AG φ )>.
  Proof.
    intros * H.
    cdestruct H.
    destruct Hs as (t' & w' & TR).
    specialize (H _ _ TR).
    apply ticl_is_live in Hp.
    destruct Hp as [o].
    apply ktrans_done in TR as (-> & ?).
    rewrite H0 in H.
    now apply ag_stuck in H.
  Qed.

End BasicLemmas.

(** Silent divergence has no productive global derivation. *)
Lemma guard_fixed_no_ag {E B : Type -> Type} {X : Type} (t : ctree E B X) w φ :
  t ≅ Guard t -> ~ <( t, w |=L AG φ )>.
Proof.
  intros Ht H; cdestruct H.
  destruct Hs as (t' & w' & TR).
  rewrite (guard_fixed_spin t Ht) in TR.
  apply ktrans_inv in TR as
      [(_ & _ & TR) | [(? & ? & ? & _ & _ & TR & _)
                     | [(? & ? & ? & ? & _ & _ & TR & _) | (? & _ & TR & _)]]];
    eapply spin_is_stuck; exact TR.
Qed.

(** * Finite unfoldings of [AG] *)
(** [ag_upto φ n]: [φ] holds now and for [n] more steps along every path.
    [AG φ] is the limit of its unfoldings, which reduces an invariance proof to
    an induction on [n] over plain formulas. *)
Fixpoint ag_upto {E : Type -> Type} (φ : ticll E) (n : nat) : ticll E :=
  match n with
  | 0 => φ
  | S n => <( φ AN {ag_upto φ n} )>
  end.

Section AgUpto.
  Context {E B: Type -> Type} {X: Type}.

  Lemma ag_upto_now (φ : ticll E) n : forall (t: ctree E B X) w,
      <( t, w |=L {ag_upto φ n} )> -> <( t, w |=L φ )>.
  Proof.
    destruct n; cbn [ag_upto]; intros t w H; [exact H |].
    now apply (ticl_an X false) in H as (H & _).
  Qed.

  Lemma ag_upto_le (φ : ticll E) n : forall (t: ctree E B X) w,
      <( t, w |=L {ag_upto φ (S n)} )> -> <( t, w |=L {ag_upto φ n} )>.
  Proof.
    induction n as [|n IH]; intros t w H.
    - now apply ag_upto_now in H.
    - cbn [ag_upto] in H |- *.
      apply (ticl_an X false) in H as (Hφ & Hs & Hn).
      apply (ticl_an X false); split; [exact Hφ | split; [exact Hs |]].
      intros t' w' TR; apply IH, Hn, TR.
  Qed.

  Lemma ag_upto_ag (φ : ticll E) : forall (t: ctree E B X) w,
      (forall n, <( t, w |=L {ag_upto φ n} )>) -> <( t, w |=L AG φ )>.
  Proof.
    setoid_rewrite unfold_entails_ag.
    coinduction R CIH; intros t w H.
    pose proof (H 1) as H1; cbn [ag_upto] in H1.
    apply (ticl_an X false) in H1 as (Hφ & Hs & _).
    split; [exact Hφ | split; [exact Hs |]].
    intros t' w' TR; apply CIH; intro n.
    pose proof (H (S n)) as Hn; cbn [ag_upto] in Hn.
    apply (ticl_an X false) in Hn as (_ & _ & Hn); apply Hn, TR.
  Qed.

  (** A formula that absorbs a [φ]-prefix does so at every unfolding. *)
  Lemma au_ag_upto (φ ψ : ticll E) n :
    (forall (u: ctree E B X) z, <( u, z |=L φ AU ψ )> -> <( u, z |=L ψ )>) ->
    forall (t: ctree E B X) w,
      <( t, w |=L φ AU {ag_upto ψ n} )> -> <( t, w |=L {ag_upto ψ n} )>.
  Proof.
    intros Hidem; destruct n as [|n]; [exact Hidem |].
    intros t w H.
    apply (ticl_au X false) in H; induction H as [t w H | t w Hau (_ & Hs & IH)].
    - exact H.
    - cbn [ag_upto]; apply (ticl_an X false); split; [| split; [exact Hs |]].
      + apply Hidem, (ticl_au X false).
        eapply auc_mono_r; [| apply StepA; exact Hau].
        intros u z; apply (ag_upto_now ψ (S n)).
      + intros t' w' TR; apply ag_upto_le, IH, TR.
  Qed.
End AgUpto.
