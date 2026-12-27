From Coinduction Require Import all.

From TICL Require Import
  CTree.Core
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.EG
  CTree.Logic.Bind
  CTree.Logic.Ret
  Logic.Core.

From Stdlib Require Import Arith.Wf_nat.

Generalizable All Variables.

Import TiclNotations CoindNotations.
Local Open Scope monad_scope.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.

(** * TICL logic iteration lemmas for ctrees and different Ticl operators.*)
(** This section introduces the structural loop lemmas for the iteration of ctrees. 
    Those are the main structural lemmas and the big contribution of this work.
    Examples of the lemmas are: a termination lemma, a loop invariant lemma, a loop invariant lemma with a well-founded relation,
    a loop invariant lemma with a well-founded relation and a post-condition etc.

    The lemmas in this section internalize complex inductive and coinductive proof techniques to simple lemma application.

    The [ret]-premised lemmas require the loop body to return a single value at
    each leaf; immediate exits establish the suffix postcondition at that leaf.
*)
Section IterLemmas.
  Context {E B: Type -> Type}.


  (** Actual-run cutpoints: finite body segments either establish the target or
      reach a bisimilar family member at a strictly smaller configuration. *)
  Lemma au_family_wf {X I b} (T Body: I -> ctree E B X)
    (Inv: I -> World E -> Prop) (Rv: relation (I * World E))
    (phi: ticll E) (psi: ticl E (opt X b)) :
    (forall i, T i ≃ Body i) -> well_founded Rv ->
    (forall i w, Inv i w ->
      auc ⟦phi⟧L
        (fun t z => <( t, z |= psi )> \/
          exists j, Inv j z /\ Rv (j,z) (i,w) /\ t ≃ T j)
        (Body i) w) ->
    forall i w, Inv i w -> <( {T i}, w |= phi AU psi )>.
  Proof.
    intros Hshape WfR Hbody i w.
    remember (i,w) as iw eqn:Heq.
    revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hinv; inversion Heq; subst i w.
    rewrite (Hshape s); apply ticl_au; apply auc_join.
    eapply auc_mono_r; [|exact (Hbody s z Hinv)].
    intros t w [Hpsi | (j & Hj & Hv & Ht)].
    - now apply MatchA.
    - pose proof (IH (j,w) Hv j w eq_refl Hj) as Hnext.
      rewrite <- Ht in Hnext; now apply ticl_au in Hnext.
  Qed.

  Lemma eu_family_wf {X I b} (T Body: I -> ctree E B X)
    (Inv: I -> World E -> Prop) (Rv: relation (I * World E))
    (phi: ticll E) (psi: ticl E (opt X b)) :
    (forall i, T i ≃ Body i) -> well_founded Rv ->
    (forall i w, Inv i w ->
      euc ⟦phi⟧L
        (fun t z => <( t, z |= psi )> \/
          exists j, Inv j z /\ Rv (j,z) (i,w) /\ t ≃ T j)
        (Body i) w) ->
    forall i w, Inv i w -> <( {T i}, w |= phi EU psi )>.
  Proof.
    intros Hshape WfR Hbody i w.
    remember (i,w) as iw eqn:Heq.
    revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hinv; inversion Heq; subst i w.
    rewrite (Hshape s); apply ticl_eu; apply euc_join.
    eapply euc_mono_r; [|exact (Hbody s z Hinv)].
    intros t w [Hpsi | (j & Hj & Hv & Ht)].
    - now apply MatchE.
    - pose proof (IH (j,w) Hv j w eq_refl Hj) as Hnext.
      rewrite <- Ht in Hnext; now apply ticl_eu in Hnext.
  Qed.

  (** Finite until is closed at every stage of the global final chain. These
      local tower facts let cutpoint rules use finite bodies during coinduction. *)
  Local Lemma auc_family_chain {X} (P: ctree E B X -> World E -> Prop)
    {R: Chain (agcF P)} :
    forall t w, auc P (`R) t w -> `R t w.
  Proof.
    apply tower.
    - intros ? INC t w Hau ? ?.
      apply INC; auto.
      eapply auc_mono_r; [|exact Hau].
      intros u z Hu; apply leq_infx in H; now apply H.
    - intros R' IH t w Hau.
      destruct Hau as [t w HR | t w Hstep]; [exact HR |].
      eapply anc_mono_r; [|exact Hstep].
      intros u z Hu; apply IH.
      eapply auc_mono_r; [|exact Hu].
      intros v y Hv; now apply (b_chain R').
  Qed.

  Local Lemma euc_family_chain {X} (P: ctree E B X -> World E -> Prop)
    {R: Chain (egcF P)} :
    forall t w, euc P (`R) t w -> `R t w.
  Proof.
    apply tower.
    - intros ? INC t w Heu ? ?.
      apply INC; auto.
      eapply euc_mono_r; [|exact Heu].
      intros u z Hu; apply leq_infx in H; now apply H.
    - intros R' IH t w Heu.
      destruct Heu as [t w HR | t w Hstep]; [exact HR |].
      eapply enc_mono_r; [|exact Hstep].
      intros u z Hu; apply IH.
      eapply euc_mono_r; [|exact Hu].
      intros v y Hv; now apply (b_chain R').
  Qed.

  (** The leading next judgment requires actual progress before another loop
      cutpoint; a silent guard-only or fork-only cycle is not sufficient. *)
  Lemma ag_family {X I} (T Body: I -> ctree E B X)
    (Inv: I -> World E -> Prop) (phi: ticll E) :
    (forall i, T i ≃ Body i) ->
    (forall i w, Inv i w ->
      anc ⟦phi⟧L
        (auc ⟦phi⟧L
          (fun t z => (exists j, Inv j z /\ t ≃ T j) \/
            agc ⟦phi⟧L t z)) (Body i) w) ->
    forall i w, Inv i w -> <( {T i}, w |=L AG phi )>.
  Proof.
    intros Hshape Hbody.
    setoid_rewrite unfold_entails_ag.
    pattern (agc (entails (M:=ctree) (B:=B) X false phi)); apply gfp_prop; intro R.
    apply_ptower R O; intros CIH i w Hinv.
    rewrite (Hshape i).
    eapply anc_mono_r; [|exact (Hbody i w Hinv)].
    intros t z Hcut; eapply auc_family_chain.
    eapply auc_mono_r; [|exact Hcut].
    intros u y [(j & Hj & Ht) | HG].
    - rewrite Ht; now apply CIH.
    - apply (gfp_chain R); exact HG.
  Qed.

  Lemma eg_family {X I} (T Body: I -> ctree E B X)
    (Inv: I -> World E -> Prop) (phi: ticll E) :
    (forall i, T i ≃ Body i) ->
    (forall i w, Inv i w ->
      enc ⟦phi⟧L
        (euc ⟦phi⟧L
          (fun t z => (exists j, Inv j z /\ t ≃ T j) \/
            egc ⟦phi⟧L t z)) (Body i) w) ->
    forall i w, Inv i w -> <( {T i}, w |=L EG phi )>.
  Proof.
    intros Hshape Hbody.
    setoid_rewrite unfold_entails_eg.
    pattern (egc (entails (M:=ctree) (B:=B) X false phi)); apply gfp_prop; intro R.
    apply_ptower R O; intros CIH i w Hinv.
    rewrite (Hshape i).
    eapply enc_mono_r; [|exact (Hbody i w Hinv)].
    intros t z Hcut; eapply euc_family_chain.
    eapply euc_mono_r; [|exact Hcut].
    intros u y [(j & Hj & Ht) | HG].
    - rewrite Ht; now apply CIH.
    - apply (gfp_chain R); exact HG.
  Qed.
  (** Continuation-parametric rules let different decreasing body leaves
      converge to one native result without requiring one immediate return. *)
  Lemma ret_iter_wf {X I}
    (Ri: I -> World E -> Prop) (Rv: relation (I * World E))
    (body: I -> ctree E B (I + X)) (P: X -> World E -> Prop) :
    well_founded Rv ->
    (forall i w, Ri i w -> forall cont: I -> ctree E B X,
      (forall j z, Ri j z -> Rv (j,z) (i,w) ->
        <( {cont j}, z |=R ret P )>) ->
      <( {body i >>= fun lr => match lr with
          | inl j => Guard (cont j) | inr x => Ret x end}, w |=R ret P )>) ->
    forall i w, Ri i w -> <( {CTree.iter body i}, w |=R ret P )>.
  Proof.
    intros WfR Hbody i w.
    remember (i,w) as iw eqn:Heq; revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hinv; inversion Heq; subst i w.
    rewrite unfold_iter; apply Hbody; [exact Hinv |].
    intros j y Hj Hv; exact (IH (j,y) Hv j y eq_refl Hj).
  Qed.

  (** Visible iteration retains the real [Step] at every continuing leaf;
      both path quantifiers and both endpoint modes share this rule. *)
  Lemma u_iterS_wf {X I b} (q: ticlq)
    (Ri: I -> World E -> Prop) (Rv: relation (I * World E))
    (body: I -> ctree E B (I + X))
    (phi: ticll E) (psi: ticl E (opt X b)) :
    well_founded Rv ->
    (forall i w, Ri i w -> forall cont: I -> ctree E B X,
      (forall j z, Ri j z -> Rv (j,z) (i,w) ->
        <( {cont j}, z |= {Cu q phi psi} )>) ->
      <( {body i >>= fun lr => match lr with
          | inl j => Step (cont j) | inr x => Ret x end}, w |= {Cu q phi psi} )>) ->
    forall i w, Ri i w -> <( {CTree.iterS body i}, w |= {Cu q phi psi} )>.
  Proof.
    intros WfR Hbody i w.
    remember (i,w) as iw eqn:Heq; revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hinv; inversion Heq; subst i w.
    assert (Hunf: CTree.iterS body s ≅
      (body s >>= fun lr => match lr with
        | inl j => Step (CTree.iterS body j) | inr x => Ret x end)) by (now step).
    rewrite Hunf; apply Hbody; [exact Hinv |].
    intros j y Hj Hv; exact (IH (j,y) Hv j y eq_refl Hj).
  Qed.

  (** [u_iterS_wf] at [AU]. *)
  Lemma au_iterS_wf {X I b}
    (Ri: I -> World E -> Prop) (Rv: relation (I * World E))
    (body: I -> ctree E B (I + X))
    (phi: ticll E) (psi: ticl E (opt X b)) :
    well_founded Rv ->
    (forall i w, Ri i w -> forall cont: I -> ctree E B X,
      (forall j z, Ri j z -> Rv (j,z) (i,w) ->
        <( {cont j}, z |= phi AU psi )>) ->
      <( {body i >>= fun lr => match lr with
          | inl j => Step (cont j) | inr x => Ret x end}, w |= phi AU psi )>) ->
    forall i w, Ri i w -> <( {CTree.iterS body i}, w |= phi AU psi )>.
  Proof. apply (u_iterS_wf (b:=b) Q_A). Qed.

  (** [u_iterS_wf] at [EU]. *)
  Lemma eu_iterS_wf {X I b}
    (Ri: I -> World E -> Prop) (Rv: relation (I * World E))
    (body: I -> ctree E B (I + X))
    (phi: ticll E) (psi: ticl E (opt X b)) :
    well_founded Rv ->
    (forall i w, Ri i w -> forall cont: I -> ctree E B X,
      (forall j z, Ri j z -> Rv (j,z) (i,w) ->
        <( {cont j}, z |= phi EU psi )>) ->
      <( {body i >>= fun lr => match lr with
          | inl j => Step (cont j) | inr x => Ret x end}, w |= phi EU psi )>) ->
    forall i w, Ri i w -> <( {CTree.iterS body i}, w |= phi EU psi )>.
  Proof. apply (u_iterS_wf (b:=b) Q_E). Qed.

  (** ** Prefix iteration for either next quantifier *)
  (** The body either already satisfies the next formula or returns an [inl]
      state along a finite decreasing chain in the well-founded relation [Rv]. *)
  Lemma n_iter_prefix {X I} (q: ticlq) Ri (Rv: relation I) (i: I) w
    (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    Ri i w ->
    (forall (i: I) w,
        Ri i w ->
        <( {k i}, w |=L {Cx q phi psi} )> \/
        <( {k i}, w |=R
          ret {fun lr w' => exists i', lr = inl i' /\ Ri i' w' /\ Rv i' i} )>) ->
    <( {iter k i}, w |=L {Cx q phi psi} )>.
  Proof.
    intros WfR Hi H.
    generalize dependent k.
    generalize dependent w.
    induction i using (well_founded_induction WfR).
    rename H into HindWf.
    intros.
    unfold iter, MonadIter_ctree.
    rewrite unfold_iter.
    destruct (H _ _ Hi) as [Hnext | Hret].
    - now eapply ticll_bind_l.
    - eapply (ticl_bind_ret (b:=false)) with
        (R:=fun (lr: I + X) (w': World E) =>
              exists i' : I, lr = inl i' /\ Ri i' w' /\ Rv i' i).
      + exact Hret.
      + intros lr w' (j & -> & Hi' & Hv).
        rewrite sbisim_guard.
        apply HindWf; auto with ticl.
  Qed.

  (** [n_iter_prefix] at [AN]. *)
  Lemma an_iter_prefix {X I} Ri (Rv: relation I) (i: I) w
    (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    Ri i w ->
    (forall (i: I) w,
        Ri i w ->
        <( {k i}, w |=L phi AN psi )> \/
        <( {k i}, w |=R
          ret {fun lr w' => exists i', lr = inl i' /\ Ri i' w' /\ Rv i' i} )>) ->
    <( {iter k i}, w |=L phi AN psi )>.
  Proof. apply (n_iter_prefix Q_A). Qed.

  (** [n_iter_prefix] at [EN]. *)
  Lemma en_iter_prefix {X I} Ri (Rv: relation I) (i: I) w
    (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    Ri i w ->
    (forall (i: I) w,
        Ri i w ->
        <( {k i}, w |=L phi EN psi )> \/
        <( {k i}, w |=R
          ret {fun lr w' => exists i', lr = inl i' /\ Ri i' w' /\ Rv i' i} )>) ->
    <( {iter k i}, w |=L phi EN psi )>.
  Proof. apply (n_iter_prefix Q_E). Qed.

  (** One unfolding of an until proof whose body returns a continuing state. *)
  Lemma u_iter_next{X I b} (q: ticlq) R (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    <( {k i}, w |=R
      {Cu q phi <( ret {fun lr w => exists i', lr = inl i' /\ R i' w} )>} )> ->
    (forall i w, R i w -> <( {iter k i}, w |= {Cu q phi psi} )>) ->
    <( {iter k i}, w |= {Cu q phi psi} )>.
  Proof.
    unfold iter, MonadIter_ctree.
    intros Hbody Hnext.
    rewrite unfold_iter.
    eapply (u_bind_r (b:=b) q) with
      (R:=fun lr w => exists i', lr = inl i' /\ R i' w).
    - exact Hbody.
    - intros ? ? (i' & -> & HR).
      rewrite sbisim_guard; now apply Hnext.
  Qed.

  (** [u_iter_next] at [AU]. *)
  Lemma au_iter_next{X I b} R (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    <( {k i}, w |=R
      phi AU ret {fun lr w => exists i', lr = inl i' /\ R i' w} )> ->
    (forall i w, R i w -> <( {iter k i}, w |= phi AU psi )>) ->
    <( {iter k i}, w |= phi AU psi )>.
  Proof. apply (u_iter_next (b:=b) Q_A). Qed.

  (** [u_iter_next] at [EU]. *)
  Lemma eu_iter_next{X I b} R (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    <( {k i}, w |=R
      phi EU ret {fun lr w => exists i', lr = inl i' /\ R i' w} )> ->
    (forall i w, R i w -> <( {iter k i}, w |= phi EU psi )>) ->
    <( {iter k i}, w |= phi EU psi )>.
  Proof. apply (u_iter_next (b:=b) Q_E). Qed.

  (** Split liveness between an established region and a decreasing continuation. *)
  Lemma u_iter_split{X I b} (q: ticlq) R Ri
      (Rv: relation (I * World E)) (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall i w, is_live w -> Ri i w ->
      <( {iter k i}, w |= {Cu q phi psi} )>) ->
    (forall i w, is_live w -> R i w ->
      <( {k i}, w |=R
        {Cu q phi <( ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ Ri i' w'} )>} )> \/
      <( {k i}, w |=R
        {Cu q phi <( ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ R i' w' /\ Rv (i', w') (i, w)} )>} )>) ->
    <( {iter k i}, w |= {Cu q phi psi} )>.
  Proof.
    intros WfR.
    revert i w.
    intros i w.
    remember (i, w) as iw eqn:Heq.
    revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hd HR Hregion Hbody.
    inversion Heq; subst i w.
    destruct (Hbody s z Hd HR) as [Htransfer | Hrecur].
    - eapply (u_iter_next (b:=b) q) with (R:=fun i w => is_live w /\ Ri i w).
      + exact Htransfer.
      + intros j w' [Hd' Hj]; now apply Hregion.
    - eapply (u_iter_next (b:=b) q) with
        (R:=fun j w' => is_live w' /\ R j w' /\ Rv (j, w') (s, z)).
      + exact Hrecur.
      + intros j w' (Hd' & Hj & Hv).
        eapply (IH (j, w') Hv j w' eq_refl); eauto.
  Qed.

  (** [u_iter_split] at [AU]. *)
  Lemma au_iter_split{X I b} R Ri
      (Rv: relation (I * World E)) (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall i w, is_live w -> Ri i w ->
      <( {iter k i}, w |= phi AU psi )>) ->
    (forall i w, is_live w -> R i w ->
      <( {k i}, w |=R
        phi AU ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ Ri i' w'} )> \/
      <( {k i}, w |=R
        phi AU ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ R i' w' /\ Rv (i', w') (i, w)} )>) ->
    <( {iter k i}, w |= phi AU psi )>.
  Proof. apply (u_iter_split (b:=b) Q_A). Qed.

  (** [u_iter_split] at [EU]. *)
  Lemma eu_iter_split{X I b} R Ri
      (Rv: relation (I * World E)) (i: I) w
      (k: I -> ctree E B (I + X)) (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall i w, is_live w -> Ri i w ->
      <( {iter k i}, w |= phi EU psi )>) ->
    (forall i w, is_live w -> R i w ->
      <( {k i}, w |=R
        phi EU ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ Ri i' w'} )> \/
      <( {k i}, w |=R
        phi EU ret {fun lr w' => exists i', lr = inl i' /\
          is_live w' /\ R i' w' /\ Rv (i', w') (i, w)} )>) ->
    <( {iter k i}, w |= phi EU psi )>.
  Proof. apply (u_iter_split (b:=b) Q_E). Qed.
      
  (** ** Direct-body prefix iteration for either until quantifier *)
  (** The body either already satisfies the prefix until formula, without having
      to return, or returns an [inl] state preserving the invariant and decreasing
      the well-founded rank. This is distinct from return-driven iteration. *)
  Lemma u_iter_prefix {X I} (q: ticlq) R (Rv: relation (I * World E))
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall (i: I) w,
        is_live w ->
        R i w ->
        <( {k i}, w |=L {Cu q phi psi} )> \/
        <( {k i}, w |=R
          {Cu q phi <( ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ R i' w' /\
              Rv (i', w') (i, w)} )>} )>) ->
    <( {iter k i}, w |=L {Cu q phi psi} )>.
  Proof.
    intros WfR.
    revert i w.
    intros i w.
    remember (i, w) as iw eqn:Heq.
    revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hd Hi Hbody.
    inversion Heq; subst i w.
    unfold iter, MonadIter_ctree.
    rewrite unfold_iter.
    destruct (Hbody s z Hd Hi) as [Hprefix | Hret].
    - now eapply ticll_bind_l.
    - eapply (u_bind_r (b:=false) q) with
        (R:=fun lr w' =>
          exists j, lr = inl j /\ is_live w' /\ R j w' /\
            Rv (j, w') (s, z)).
      + exact Hret.
      + intros lr w' (j & -> & Hd' & Hj & Hv).
        rewrite sbisim_guard.
        eapply (IH (j, w') Hv j w' eq_refl); eauto.
  Qed.

  (** [u_iter_prefix] at [AU]. *)
  Lemma au_iter_prefix {X I} R (Rv: relation (I * World E))
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall (i: I) w,
        is_live w ->
        R i w ->
        <( {k i}, w |=L phi AU psi )> \/
        <( {k i}, w |=R
          phi AU ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ R i' w' /\
              Rv (i', w') (i, w)} )>) ->
    <( {iter k i}, w |=L phi AU psi )>.
  Proof. apply (u_iter_prefix Q_A). Qed.

  (** [u_iter_prefix] at [EU]. *)
  Lemma eu_iter_prefix {X I} R (Rv: relation (I * World E))
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    well_founded Rv ->
    is_live w ->
    R i w ->
    (forall (i: I) w,
        is_live w ->
        R i w ->
        <( {k i}, w |=L phi EU psi )> \/
        <( {k i}, w |=R
          phi EU ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ R i' w' /\
              Rv (i', w') (i, w)} )>) ->
    <( {iter k i}, w |=L phi EU psi )>.
  Proof. apply (u_iter_prefix Q_E). Qed.

  (** Natural-number ranks instantiate the same direct-body prefix algorithm. *)
  Lemma u_iter_prefix_nat {X I} (q: ticlq) Ri (f: I -> World E -> nat)
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    is_live w ->
    Ri i w ->
    (forall (i: I) w,
        is_live w ->
        Ri i w ->
        <( {k i}, w |=L {Cu q phi psi} )> \/
        <( {k i}, w |=R
          {Cu q phi <( ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ Ri i' w' /\
              f i' w' < f i w} )>} )>) ->
    <( {iter k i}, w |=L {Cu q phi psi} )>.
  Proof.
    intros.
    eapply (u_iter_prefix q Ri (ltof _ (fun '(i, w) => f i w))); auto.
    apply well_founded_ltof.
  Qed.

  (** [u_iter_prefix_nat] at [AU]. *)
  Lemma au_iter_prefix_nat {X I} Ri (f: I -> World E -> nat)
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    is_live w ->
    Ri i w ->
    (forall (i: I) w,
        is_live w ->
        Ri i w ->
        <( {k i}, w |=L phi AU psi )> \/
        <( {k i}, w |=R
          phi AU ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ Ri i' w' /\
              f i' w' < f i w} )>) ->
    <( {iter k i}, w |=L phi AU psi )>.
  Proof. apply (u_iter_prefix_nat Q_A). Qed.

  (** [u_iter_prefix_nat] at [EU]. *)
  Lemma eu_iter_prefix_nat {X I} Ri (f: I -> World E -> nat)
    (i: I) w (k: I -> ctree E B (I + X)) (phi psi: ticll E):
    is_live w ->
    Ri i w ->
    (forall (i: I) w,
        is_live w ->
        Ri i w ->
        <( {k i}, w |=L phi EU psi )> \/
        <( {k i}, w |=R
          phi EU ret {fun lr w' =>
            exists i', lr = inl i' /\ is_live w' /\ Ri i' w' /\
              f i' w' < f i w} )>) ->
    <( {iter k i}, w |=L phi EU psi )>.
  Proof. apply (u_iter_prefix_nat Q_E). Qed.

  (** Return-driven iteration: continuing returns decrease the rank, while exiting
      returns establish the indexed target at the output tree's result type. *)
  Lemma u_iter{X I b} (q: ticlq) Inv (Rv: relation (I * World E))
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R {Cu q phi <( ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ Rv (s', w') (s, w)
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>} )>) ->
    <( {iter k i}, w |= {Cu q phi psi} )>.
  Proof.
    intros WfR.
    revert i w.
    intros i w.
    remember (i, w) as iw eqn:Heq.
    revert i w Heq.
    induction iw as [[s z] IH] using (well_founded_induction WfR).
    intros i w Heq Hinv Hbody.
    inversion Heq; subst i w.
    unfold iter, MonadIter_ctree.
    rewrite unfold_iter.
    eapply (u_bind_r (b:=b) q) with
      (R:=fun lr w' =>
        match lr with
        | inl s' => Inv s' w' /\ Rv (s', w') (s, z)
        | inr r => entails X b psi (Ret r : ctree E B X) w'
        end).
    - now apply Hbody.
    - intros [s' | r] w' Hret.
      + destruct Hret as [Hinv' Hv].
        rewrite sbisim_guard.
        eapply (IH (s', w') Hv s' w' eq_refl); eauto.
      + destruct q; cleft; exact Hret.
  Qed.

  (** [u_iter] at [AU]. *)
  Lemma au_iter{X I b} Inv (Rv: relation (I * World E))
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R phi AU ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ Rv (s', w') (s, w)
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>) ->
    <( {iter k i}, w |= phi AU psi )>.
  Proof. apply (u_iter (b:=b) Q_A). Qed.

  (** [u_iter] at [EU]. *)
  Lemma eu_iter{X I b} Inv (Rv: relation (I * World E))
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    well_founded Rv ->
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R phi EU ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ Rv (s', w') (s, w)
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>) ->
    <( {iter k i}, w |= phi EU psi )>.
  Proof. apply (u_iter (b:=b) Q_E). Qed.

  (** Natural-valued ranks for the return-driven algorithm. *)
  Lemma u_iter_nat{X I b} (q: ticlq) Inv (f: I -> World E -> nat)
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R {Cu q phi <( ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ f s' w' < f s w
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>} )>) ->
    <( {iter k i}, w |= {Cu q phi psi} )>.
  Proof.
    intros Hinv Hbody.
    eapply (u_iter (b:=b) q Inv (ltof _ (fun '(s, w) => f s w))).
    - apply well_founded_ltof.
    - exact Hinv.
    - exact Hbody.
  Qed.

  (** [u_iter_nat] at [AU]. *)
  Lemma au_iter_nat{X I b} Inv (f: I -> World E -> nat)
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R phi AU ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ f s' w' < f s w
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>) ->
    <( {iter k i}, w |= phi AU psi )>.
  Proof. apply (u_iter_nat (b:=b) Q_A). Qed.

  (** [u_iter_nat] at [EU]. *)
  Lemma eu_iter_nat{X I b} Inv (f: I -> World E -> nat)
      (i: I) w (k: I -> ctree E B (I + X))
      (phi: ticll E) (psi: ticl E (opt X b)):
    Inv i w ->
    (forall s w, Inv s w ->
      <( {k s}, w |=R phi EU ret {fun lr w' =>
          match lr with
          | inl s' => Inv s' w' /\ f s' w' < f s w
          | inr r => <( {Ret r : ctree E B X}, w' |= psi )>
          end} )>) ->
    <( {iter k i}, w |= phi EU psi )>.
  Proof. apply (u_iter_nat (b:=b) Q_E). Qed.
  
  
  (** ** Iteration lemmas for the coinductive [AG] operator *)

  (** A loop [iter k i] satisfies [AG ψ] if [ψ] holds at the start of every round and
      [k i] satisfies [φ] until it returns to the loop invariant [R], with [lr = inl i'].
      The states inside a round are states of the loop, so they satisfy [φ AU ψ]; the
      second premise turns that into [ψ]. Take [φ := ψ] for a state formula
      ([impll_au_self]) and [φ := ⊤] for [ψ := AF χ] ([equiv_au_idem]).
      This lemma internalizes powerful coinductive proof techniques to simple lemma application. *)
  Lemma ag_iter{X I} (R: rel I (World E)) (i: I) w (k: I -> ctree E B (I + X)) (φ ψ: ticll E):
    R i w ->
    (forall (t: ctree E B X) w, <( t, w |=L φ AU ψ )> -> <( t, w |=L ψ )>) ->
    (forall (i: I) w,
        R i w ->
        <( {iter k i}, w |=L ψ)> /\
          <( {k i}, w |=R AX (φ AU ret
                      {fun (lr: I + X) (w': World E) =>
                         exists (i': I), lr = inl i' /\ R i' w'}) )>) ->
    <( {iter k i}, w |=L AG ψ )>.
  Proof.
    intros HR Habs H.
    (* coinductive case *)
    generalize dependent i.
    generalize dependent w.
    unfold iter, MonadIter_ctree.
    coinduction RR CIH; intros.
    pose proof (H _ _ HR) as (Hψ & H').
    cdestruct H'.
    split2.
    - apply Hψ.
    - destruct Hs as (k' & wk & TR).
      rewrite unfold_iter.
      apply can_step_bind_l with k' wk; auto with ticl.
      specialize (H' _ _ TR).
      now apply ticl_is_live in H'.
    - intros t' w' TR.
      rewrite unfold_iter in TR.
      apply ktrans_bind_inv in TR as
          [(t0' & TR0 & Hd_ & Heq) | (x' & w0 & TRt0 & Hd & TRk)].
      + (* [k i] steps: induction on the rest of the round *)
        rewrite Heq; clear Heq t'.
        specialize (H' _ _ TR0); apply ticl_au in H'; clear TR0 Hd_.
        induction H' as [u z Hr | u z Hstep IH].
        * (* the round returned: same successors as the next round *)
          apply ret_same_step in Hr as ([l | r] & (i' & Hinv & HR') & Hss); inv Hinv.
          eapply (agc_chain_same_step _ (entails_same_step false ψ) RR);
            [apply same_step_sym, Hss |].
          rewrite sbisim_guard.
          apply CIH; auto with ticl.
        * (* a state inside the round *)
          pose proof Hstep as (Hpu & Hsu & Hnext); destruct IH as (_ & _ & IH).
          apply (b_chain RR); split3.
          -- apply Habs; apply (au_bind_r (b:=false)) with
               (R:=fun (lr: I+X) (w0: World E) => exists i' : I, lr = inl i' /\ R i' w0);
               [apply ticl_au; now apply StepA |].
             intros [l | r] z' (i' & Hinv & HR'); inv Hinv.
             rewrite sbisim_guard; apply ticl_au, MatchA; now apply H.
          -- destruct Hsu as (u' & z' & TR); apply can_step_bind_l with u' z'; [exact TR |].
             eapply ticl_is_live, ticl_au, Hnext, TR.
          -- intros v y TR; apply ktrans_bind_inv in TR as
                 [(u' & TR & Hd' & Heq) | (x & wr & TR & Hd' & TRk)].
             ++ rewrite Heq; apply IH, TR.
             ++ specialize (Hnext _ _ TR); apply ticl_au, ticl_is_live in Hnext; inv Hd'; inv Hnext.
      + (* [k i] returns *)
        specialize (H' _ _ TRt0) as HAN.
        apply (au_stuck (b:=true)) in HAN; cdestruct HAN; exfalso; eapply can_step_stuck; eauto.
  Qed.

  (** A loop [iter k i] satisfies [EG φ] if [k i] always terminates with loop invariant [R],
      while the return value of the iteration is always the left-injection [lr = inl i'].
      This lemma internalizes powerful coinductive proof techniques to simple lemma application. *)
  Lemma eg_iter{X I} R (i: I) w (k: I -> ctree E B (I + X)) (φ: ticll E):
    R i w ->
    (forall (i: I) w,
        R i w ->
        <( {iter k i}, w |=L φ)> /\
        <( {k i}, w |=R EX (φ EU ret
                    {fun (lr: I + X) (w': World E) =>
                       exists (i': I), lr = inl i' /\ R i' w'}) )>) ->
    <( {iter k i}, w |=L EG φ )>.
  Proof.
    intros.
    (* coinductive case *)
    generalize dependent i.
    generalize dependent w.
    unfold iter, MonadIter_ctree.
    coinduction RR CIH; intros.
    specialize (H0 _ _ H) as (Hφ & H0').
    cdestruct H0'.
    split.
    - apply Hφ.
    - exists (lr <- t;; match lr with
                 | inl l => Guard (CTree.iter k l)
                 | inr r => Ret r
                  end), w0; split.
      + rewrite unfold_iter.
        apply ktrans_bind_l; auto with ticl.
        now apply ticl_is_live in H0'.
      + (* induction on the rest of the witness path of the round *)
        apply ticl_eu in H0'; clear TR.
        induction H0' as [u z Hr | u z (Hpu & u' & z' & TR & Heu & IH)].
        * (* the round returned: same successors as the next round *)
          apply ret_same_step in Hr as ([l | r] & (i' & Hinv & HR') & Hss); inv Hinv.
          eapply (egc_chain_same_step _ (entails_same_step false φ) RR);
            [apply same_step_sym, Hss |].
          rewrite sbisim_guard.
          apply CIH; auto with ticl.
        * (* a state inside the round *)
          apply (b_chain RR); split; [now apply ticll_bind_l |].
          exists (lr <- u';; match lr with
                       | inl l => Guard (CTree.iter k l)
                       | inr r => Ret r
                       end), z'; split; [| exact IH].
          apply ktrans_bind_l; [exact TR |].
          eapply ticl_is_live, ticl_eu, Heu.
  Qed.


  (** A family whose members run a segment that returns the next member. The
      analogue of [ag_iter] for trees that are not literally an [iter]. *)
  Lemma ag_family_bind {X I} (T: I -> ctree E B X) (seg: I -> ctree E B I)
    (R: I -> World E -> Prop) (φ ψ: ticll E) :
    (forall i w, R i w -> T i ≃ (seg i >>= T)) ->
    (forall (t: ctree E B X) w, <( t, w |=L φ AU ψ )> -> <( t, w |=L ψ )>) ->
    (forall i w, R i w ->
      <( {T i}, w |=L ψ )> /\
      <( {seg i}, w |=R AX (φ AU ret {fun (j: I) (w': World E) => R j w'}) )>) ->
    forall i w, R i w -> <( {T i}, w |=L AG ψ )>.
  Proof.
    intros Hshape Habs H i w HR.
    generalize dependent i.
    generalize dependent w.
    coinduction RR CIH; intros.
    rewrite (Hshape i w HR).
    pose proof (H _ _ HR) as (Hψ & H').
    rewrite (Hshape i w HR) in Hψ.
    cdestruct H'.
    split2.
    - apply Hψ.
    - destruct Hs as (k' & wk & TR).
      apply can_step_bind_l with k' wk; auto with ticl.
      specialize (H' _ _ TR).
      now apply ticl_is_live in H'.
    - intros t' w' TR.
      apply ktrans_bind_inv in TR as
          [(t0' & TR0 & Hd_ & Heq) | (x' & w0 & TRt0 & Hd & TRk)].
      + rewrite Heq; clear Heq t'.
        specialize (H' _ _ TR0); apply ticl_au in H'; clear TR0 Hd_.
        induction H' as [u z Hr | u z Hstep IH].
        * apply ret_same_step in Hr as (j & HR' & Hss).
          eapply (agc_chain_same_step _ (entails_same_step false ψ) RR);
            [apply same_step_sym, Hss |].
          apply CIH; auto with ticl.
        * pose proof Hstep as (Hpu & Hsu & Hnext); destruct IH as (_ & _ & IH).
          apply (b_chain RR); split3.
          -- apply Habs; apply (au_bind_r (b:=false)) with
               (R:=fun (j: I) (w0: World E) => R j w0);
               [apply ticl_au; now apply StepA |].
             intros j z' HR'.
             apply ticl_au, MatchA; now apply H.
          -- destruct Hsu as (u' & z' & TR); apply can_step_bind_l with u' z'; [exact TR |].
             eapply ticl_is_live, ticl_au, Hnext, TR.
          -- intros v y TR; apply ktrans_bind_inv in TR as
                 [(u' & TR & Hd' & Heq) | (x & wr & TR & Hd' & TRk)].
             ++ rewrite Heq; apply IH, TR.
             ++ specialize (Hnext _ _ TR); apply ticl_au, ticl_is_live in Hnext; inv Hd'; inv Hnext.
      + specialize (H' _ _ TRt0) as HAN.
        apply (au_stuck (b:=true)) in HAN; cdestruct HAN; exfalso; eapply can_step_stuck; eauto.
  Qed.
End IterLemmas.
