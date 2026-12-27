From Stdlib Require Import
  Nat
  Strings.String
  Arith.PeanoNat.

From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.State
  CTree.Events.Writer
  CTree.Logic.Trans
  Logic.Core
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.Bind
  CTree.Logic.CanStep
  CTree.Logic.State
  Lang.Exp.Syntax
  Lang.Exp.Ticl
  Lang.Heap.Syntax
  Utils.Maps.

Generalizable All Variables.

Import CTree TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope nat_scope.
Local Open Scope heapimp_scope.
Local Open Scope string_scope.

(** * Structural temporal lemmas for Heap programs *)
(** The sequential and loop lemmas of [CTree.Logic.State], stated on the
    constructs of [CProg]. *)
Import Ctx.

Section Lemmas.
  Context {B: Type -> Type}.
  (** Fix the branch signature of the denotations for this section. *)
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  Local Abbreviation instr_prog := (@instr_prog B).
  Local Abbreviation instr_stateE := (@instr_stateE Mem B).
  Local Abbreviation log := (@log Mem B).

  (** * Variable assignment: structural temporal lemmas *)
  (** A variable write reaches an indexed endpoint after logging the new context. *)
  Lemma au_cprog_var_write {b : bool}: forall x a mem r w
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) b)),
      let mem' := update_store x r mem in
      <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
      is_active w ->
      <( {log mem'}, w |=L φ )> ->
      <( {log mem'}, {Wait mem'} |=L φ )> ->
      <( {Ret (mem', tt): ctreeW Mem B (Mem * unit)}, {Observed mem'} |= ψ )> ->
      <( {instr_prog <{ x := a }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_exp.
    intros; cbn -[Monad.bind].
    eapply (au_state_bind_r_eq _ _ (b:=b)).
    - cleft; eauto with ticl.
    - eapply (au_state_bind_r_eq _ _ (b:=b)).
      + cleft; apply axr_get; eauto with ticl.
      + apply (au_put _ (b:=b)); eauto with ticl.
  Qed.

  (** * Heap write: structural temporal lemmas *)
  (** A heap write reaches an indexed endpoint after logging the updated heap. *)
  Lemma au_cprog_heap_write {b : bool}: forall ae ve mem addr val w
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) b)),
      let mem' := update_heap addr val mem in
      <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
      <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
      is_active w ->
      <( {log mem'}, w |=L φ )> ->
      <( {log mem'}, {Wait mem'} |=L φ )> ->
      <( {Ret (mem', tt): ctreeW Mem B (Mem * unit)}, {Observed mem'} |= ψ )> ->
      <( {instr_prog <{ !ae := ve }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_exp.
    intros; cbn -[Monad.bind].
    eapply (au_state_bind_r_eq _ _ (b:=b)).
    - cleft; eauto with ticl.
    - eapply (au_state_bind_r_eq _ _ (b:=b)).
      + cleft; eauto with ticl.
      + eapply (au_state_bind_r_eq _ _ (b:=b)).
        * cleft; apply axr_get; eauto with ticl.
        * apply (au_put _ (b:=b)); eauto with ticl.
  Qed.

  (** * Heap free: structural temporal lemmas *)
  (** A heap free reaches an indexed endpoint after logging the updated heap. *)
  Lemma au_cprog_heap_free {b : bool}: forall ae mem addr w
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) b)),
      let mem' := free_heap addr mem in
      <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
      is_active w ->
      <( {log mem'}, w |=L φ )> ->
      <( {log mem'}, {Wait mem'} |=L φ )> ->
      <( {Ret (mem', tt): ctreeW Mem B (Mem * unit)}, {Observed mem'} |= ψ )> ->
      <( {instr_prog <{ free ae }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_exp.
    intros; cbn -[Monad.bind].
    eapply (au_state_bind_r_eq _ _ (b:=b)).
    - cleft; eauto with ticl.
    - eapply (au_state_bind_r_eq _ _ (b:=b)).
      + cleft; apply axr_get; eauto with ticl.
      + apply (au_put _ (b:=b)); eauto with ticl.
  Qed.

  (** * Sequence: structural temporal lemmas *)
  (** Sequential composition  [a ;;; b] lemmas *)
  Lemma anr_cprog_seq: forall a b mem mem' w w' (φ : ticlrW Mem (Mem * unit)) (ψ : ticllW Mem),
      <( {instr_prog a mem}, w |=R ret= {(mem', tt)} w' )> ->
      <( {instr_prog b mem'}, w' |=R ψ AN φ )> ->
      <( {instr_prog <{ a ;;; b }> mem}, w |=R ψ AN φ )>.
  Proof.
    unfold instr_prog.
    intros; cbn -[Monad.bind].
    eapply (an_state_bind_r_eq _ _ (b:=true)); eauto.
  Qed.

  Lemma au_cprog_seq {suffix : bool}: forall a b mem mem' w w'
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) suffix)),
      <( {instr_prog a mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
      <( {instr_prog b mem'}, w' |= φ AU ψ )> ->
      <( {instr_prog <{ a ;;; b }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog.
    intros; cbn -[Monad.bind].
    eapply (au_state_bind_r_eq _ _ (b:=suffix)); eauto.
  Qed.

  (** The first premise is the one of [ag_state_bind_r_eq]: take [φ := ψ] for a state
      formula ([impll_au_self]) and [φ := ⊤] for [ψ := AF χ] ([equiv_au_idem]). *)
  Lemma ag_cprog_seq: forall a b mem mem' w w' (φ ψ : ticllW Mem),
      (forall (u: ctreeW Mem B (Mem * unit)) z, <( u, z |=L φ AU ψ )> -> <( u, z |=L ψ )>) ->
      <( {instr_prog a mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
      <( {instr_prog b mem'}, w' |=L AG ψ )> ->
      <( {instr_prog <{ a ;;; b }> mem}, w |=L AG ψ )>.
  Proof.
    unfold instr_prog.
    intros; cbn -[Monad.bind].
    eapply ag_state_bind_r_eq with (φ:=φ); eauto.
  Qed.

  (** * Conditional: structural temporal lemmas *)
  (** If-then-else [if c then t else f] lemmas *)
  Lemma au_cprog_ite {suffix : bool}: forall c mem w
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) suffix)) (b: bool) t f,
      <( {instr_comp c mem}, w |=R ret= {(mem, b)} w )> ->
      (if b then
         <( {instr_prog t mem}, w |= φ AU ψ )>
       else
         <( {instr_prog f mem}, w |= φ AU ψ )>) ->
      <( {instr_prog <{ if c then t else f }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_comp.
    intros; cbn -[Monad.bind].
    eapply (au_state_bind_r_eq _ _ (b:=suffix)).
    - cleft; eauto with ticl.
    - destruct b; eauto with ticl.
  Qed.

  (** * While loops *)
  (** Unroll one iteration of the while loop if [c] evaluates to [true] *)
  Lemma au_cprog_while_true {b : bool}: forall c t w w'
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) b)) mem mem',
      <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
      <( {instr_prog t mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
      <( {instr_prog <{ while c do t done }> mem'}, w' |= φ AU ψ )> ->
      <( {instr_prog <{ while c do t done }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_comp; cbn -[Monad.bind]; intros.
    apply (au_state_iter_next_eq _ _ (b:=b)) with tt w' mem'; eauto with ticl.
    - eapply (au_state_bind_r_eq _ _ (b:=true)).
      + cleft; eauto with ticl.
      + cbn -[Monad.bind]; apply ticl_is_live in H1.
        eapply (au_state_bind_r_eq _ _ (b:=true)); eauto with ticl.
        cleft; apply axr_state_ret_eq; eauto with ticl.
    - apply ticl_is_live in H1; eauto with ticl.
  Qed.

  (** The loop terminates if [c] evaluates to [false] *)
  Lemma au_cprog_while_false {b : bool}: forall c t w
      (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) b)) mem,
      <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
      <( {Ret (mem, tt): ctreeW Mem B (Mem * unit)}, w |= ψ )> ->
      <( {instr_prog <{ while c do t done }> mem}, w |= φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_comp; cbn -[Monad.bind]; intros.
    unfold instr_stateE; rewrite interp_state_unfold_iter.
    eapply (au_bind_r_eq (b:=b)).
    - eapply (au_state_bind_r_eq _ _ (b:=true)).
      + cleft; eauto with ticl.
      + apply ticl_is_live in H0.
        cleft; apply axr_state_ret_eq; eauto with ticl.
    - cleft; eauto with ticl.
  Qed.

  (** Termination lemma for a while loop, lifts the [au_state_iter_prefix_nat] lemma from [State.v]
      to the level of Heap programs. *)
  Theorem aul_cprog_while mem (t: CProg) Ri f c (φ ψ : ticllW Mem):
    Ri mem ->
    <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, true)} {Observed mem} )> ->
    (forall mem,
        Ri mem ->
        exists (b: bool), <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, b)} {Observed mem} )> /\
          if b then
            <( {instr_prog t mem}, {Observed mem} |=L φ AU ψ )> \/
              <( {instr_prog t mem}, {Observed mem} |=R φ AU ret {fun '(mem', _) w' =>
                                            w' = Observed mem' /\ Ri mem' /\ f mem' < f mem} )>
          else
            <( {Ret (mem, inr unit tt): ctreeW Mem B (Mem * (unit + unit))}, {Observed mem} |=L ψ )>) ->
      <( {instr_prog <{ while c do t done }> mem}, {Observed mem} |=L φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_comp.
    intros HR Hb H.
    eapply au_state_iter_prefix_nat with
      (Ri:=fun 'tt (mem : Mem) (w : WorldW Mem) =>
             w = Observed mem /\
             exists (b: bool),
               entails (Mem * bool) true (CRet (fun y z => (mem, b) = y /\ w = z)) (instr_stateE (cdenote_comp c) mem) w /\
                 if b then
                   entails (Mem * unit) false (Cu Q_A φ ψ) (instr_stateE (cdenote_prog t) mem) w \/
                     entails (Mem * unit) true
                       (Cu Q_A φ (CRet (fun '(mem', _) w' =>
                         w' = Observed mem' /\ Ri mem' /\ f mem' < f mem)))
                       (instr_stateE (cdenote_prog t) mem) w
                 else
                   entails (Mem * (unit + unit)) false ψ (Ret (mem, inr unit tt): ctreeW Mem B (Mem * (unit + unit))) w)
      (f:= fun _ mem _ => f mem); eauto with ticl.
    - intros [] mem' w' _ (-> & b' & Hb' & HR').
      destruct b'.
      + (* true *)
        destruct HR'.
        * left.
          eapply (au_state_bind_r_eq _ _ (b:=false)); eauto with ticl.
          -- cleft; eauto with ticl.
          -- eapply ticll_state_bind_l; eauto with ticl.
        * right.
          eapply (au_state_bind_r_eq _ _ (b:=true)); eauto with ticl.
          -- cleft; eauto with ticl.
          -- eapply (au_state_bind_r _ _ (b:=true)) with (R:=fun _ mem'0 (w': World _) => w' = Observed mem'0 /\ Ri mem'0 /\ f mem'0 < f mem'); eauto with ticl.
             intros [] mem_ w_ (-> & HR_ & Hf).
             destruct (H _ HR_) as (b_ & Hb_ & HR'_).
             apply (au_state_ret _ _ (b:=true)), ret_ret; eauto with ticl.
             exists tt; cbn -[Monad.bind]; intuition (eauto with ticl).
      + (* false *)
        left.
        eapply (au_state_bind_r_eq _ _ (b:=false)); eauto with ticl.
        * cleft; eauto with ticl.
        * cbn -[Monad.bind].
          apply (au_state_ret _ _ (b:=false)); eauto with ticl.
  Qed.

  (** Termination lemma for a while loop (suffix version) lifts the [au_state_iter_nat] lemma from [State.v]
      to the level of Heap programs. *)
  Theorem aur_cprog_while_termination mem (t: CProg) Ri f c
      (φ : ticllW Mem) (ψ : ticlrW Mem (Mem * unit)) b:
      Ri mem ->
      <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, b)} {Observed mem} )> ->
      (forall mem,
          Ri mem ->
          exists (b: bool), <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, b)} {Observed mem} )> /\
          if b then
            <( {instr_prog t mem}, {Observed mem} |=R φ AU ret {fun '(mem', _) w' => w' = Observed mem' /\ Ri mem' /\ f mem' < f mem} )>
          else
            <( {Ret (mem, tt): ctreeW Mem B (Mem * unit)}, {Observed mem} |=R ψ )>) ->
      <( {instr_prog <{ while c do t done }> mem}, {Observed mem} |=R φ AU ψ )>.
  Proof.
    unfold instr_prog, instr_comp; intros.
    eapply (au_state_iter_nat _ _ (b:=true)) with
      (Ri:=fun 'tt (mem : Mem) (w : WorldW Mem) =>
             w = Observed mem /\
             exists b : bool,
               entails (Mem * bool) true (CRet (fun y z => (mem, b) = y /\ @eq (World _) (Observed mem) z)) (instr_stateE (cdenote_comp c) mem) (Observed mem) /\
                 (if b
                  then
                    entails (Mem * unit) true
                      (Cu Q_A φ (CRet (fun '(mem', _) w' =>
                        w' = Observed mem' /\ Ri mem' /\ f mem' < f mem)))
                      (instr_stateE (cdenote_prog t) mem) (Observed mem)
                  else entails (Mem * unit) true ψ (Ret (mem, tt): ctreeW Mem B (Mem * unit)) (Observed mem)))
      (f:= fun _ mem _ => f mem); eauto with ticl.
    - intros [] mem' w' Hd (-> & b' & Hb' & HR).
      eapply (au_state_bind_r_eq _ _ (b:=true)); eauto with ticl.
      + cleft; eauto with ticl.
      + destruct b'.
        * (* true *)
          eapply (au_state_bind_r _ _ (b:=true)) with (R:=fun _ mem'0 (w': World _) => w' = Observed mem'0 /\ Ri mem'0 /\ f mem'0 < f mem'); eauto with ticl.
          intros [] mem_ w_ (-> & HR_ & Hf).
          destruct (H1 _ HR_) as (b_ & Hb_ & HR'_).
          apply (au_state_ret _ _ (b:=true)), ret_ret; cbn -[Monad.bind]; intuition (eauto with ticl).
        * (* false *)
          apply (au_state_ret _ _ (b:=true)), ret_ret; intuition (eauto with ticl).
  Qed.

  (** Invariance lemma for an infinite while loop, lifts the [ag_state_iter] lemma from [State.v]
      to the level of Heap programs. The second premise is the one of [ag_state_iter]. *)
  Lemma ag_cprog_while: forall c (t: CProg) (R : Mem -> Prop) mem (φ ψ : ticllW Mem),
      R mem ->
      (forall (u: ctreeW Mem B (Mem * unit)) w, <( u, w |=L φ AU ψ )> -> <( u, w |=L ψ )>) ->
      (forall mem,
          R mem ->
          <( {instr_prog <{ while c do t done }> mem}, {Observed mem} |=L ψ )> /\
          <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, true)} {Observed mem} )>  /\
          <( {instr_prog t mem}, {Observed mem} |=R AX (φ AU ret {fun '(mem', _) w' => w' = Observed mem' /\ R mem'}) )>) ->
    <( {instr_prog <{ while c do t done }> mem}, {Observed mem} |=L AG ψ )>.
  Proof.
    unfold instr_prog, instr_comp.
    intros; subst.
    eapply ag_state_iter with (φ:=φ) (R:=fun 'tt (mem : Mem) (w : WorldW Mem) =>
                                    w = Observed mem /\
                                    entails (Mem * unit) false ψ (instr_prog <{ while c do t done }> mem) w /\
                                    entails (Mem * bool) true (CRet (fun y z => (mem, true) = y /\ w = z)) (instr_comp c mem) w /\
                                    entails (Mem * unit) true
                                      (Cx Q_A (CNow (fun _ => True))
                                        (Cu Q_A φ (CRet (fun '(mem', _) w' =>
                                          w' = Observed mem' /\ R mem'))))
                                      (instr_prog t mem) w); eauto with ticl.
    - intros [] mem' w' Hd (-> & Ht & Hc & HR); intuition.
      rewrite interp_state_bind.
      eapply (ticl_bind_ret_eq (b:=true)); eauto with ticl.
      cbn -[Monad.bind]; rewrite interp_state_bind.
      eapply (ax_au_bind_r (b:=true)); [exact HR |].
      intros [mem_ []] w'' (Hd'' & HR').
      destruct (H1 _ HR') as (? & ? & ?).
      apply (au_state_ret _ _ (b:=true)), ret_ret; eauto with ticl.
      exists tt; subst; cbn -[Monad.bind]; intuition (eauto with ticl).
  Qed.
End Lemmas.
