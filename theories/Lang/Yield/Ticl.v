From Stdlib Require Import Fin Vector Strings.String Arith.Wf_nat.
From TICL Require Import
  CTree.Core
  CTree.Events.State
  CTree.Events.Writer
  CTree.Events.Yield
  CTree.Interp.State.Mod
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.Pool
  CTree.Logic.Trans
  CTree.Logic.CanStep
  CTree.Logic.AX
  CTree.Logic.AF
  CTree.Logic.AG
  CTree.Logic.EX
  CTree.Logic.EF
  CTree.Logic.EG
  CTree.Logic.Bind
  CTree.Logic.State
  CTree.Logic.Yield
  Logic.Core
  Lang.Exp.Syntax
  Lang.Yield.Syntax
  Utils.Vectors.

Generalizable All Variables.

Import TiclNotations VectorNotations.
Local Open Scope monad_scope.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.
Local Open Scope heapimp_scope.
Local Open Scope yield_scope.

(** * Structural temporal lemmas for Yield *)
(** Every lemma is about a pool [v] whose slot [i] is running [ydenote s ;; k]:
    the statement [s] followed by the rest [k] of that thread.  Each construct
    has one lemma per modality ([an_], [au_], [ag_], [en_], [eu_], [eg_]).

    - [skip], sequencing, conditionals, loop unrolling and [fork] take no step:
      their six lemmas are instances of one rule for an arbitrary formula
      ([ticl_yprog_*]).
    - A memory write is two steps, the request and the acknowledgement of its
      log ([*_yprog_var_write], [*_yprog_heap_write], [*_yprog_heap_free]).
    - [yield] and thread exit hand the pool to the scheduling policy, which
      takes one silent step to each of its alternatives: all of them for the
      [A] modalities, one of them for the [E] modalities.
    - A loop is unrolled ([*_yprog_while_true], [*_yprog_while_false]), or
      proved by a decreasing measure ([au_yprog_while]) or an invariant
      ([ag_yprog_while]) over the loop heads of the pool. *)
Section Rules.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation T := (thread memE B).
  Local Abbreviation P := (pool memE B).
  Local Abbreviation F b := (ticl (writerE Mem) (opt (Mem * unit) b)).
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  (** The pool after the policy takes alternative [a]. *)
  Local Abbreviation picked n v st mem a :=
    (instr_pool sch (S n) v (Some (fst (sched_pick sch n st a)))
       (snd (sched_pick sch n st a)) mem).

  (** ** Formula-generic rules for the silent constructs *)
  Lemma ticl_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w (p : F b) :
    <( {instr_focus sch v i k st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |= p )>.
  Proof. now rewrite yfocus_skip. Qed.

  Lemma ticl_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w (p : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |= p )>.
  Proof. now rewrite yfocus_seq. Qed.

  Lemma ticl_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool) (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_ite.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_while.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_while.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w (p : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |= p )>.
  Proof. now rewrite yfocus_fork. Qed.

  Lemma ticl_yfocus_guard {b} n (v : P (S n)) i (t : T) st mem w (p : F b) :
    <( {instr_focus sch v i t st mem}, w |= p )> <->
    <( {instr_focus sch v i (Guard t) st mem}, w |= p )>.
  Proof. now rewrite instr_focus_guard. Qed.

  (** ** The six modalities of each silent construct *)
  (** [skip] *)
  Lemma an_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma au_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma ag_yprog_skip n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i k st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_skip (b:=false)). Qed.

  Lemma en_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma eu_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma eg_yprog_skip n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i k st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_skip (b:=false)). Qed.

  (** Sequencing *)
  Lemma an_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma au_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma ag_yprog_seq n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_seq (b:=false)). Qed.

  Lemma en_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma eu_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma eg_yprog_seq n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_seq (b:=false)). Qed.

  (** Conditional *)
  Lemma an_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma au_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma ag_yprog_ite n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_ite (b:=false)). Qed.

  Lemma en_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma eu_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma eg_yprog_ite n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_ite (b:=false)). Qed.

  (** Loop: one more iteration *)
  Lemma an_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma au_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma ag_yprog_while_true n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_while_true (b:=false)). Qed.

  Lemma en_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma eu_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma eg_yprog_while_true n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote <y{ while c do t done }> ;; k)) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_while_true (b:=false)). Qed.

  (** Loop: exit *)
  Lemma an_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma au_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma ag_yprog_while_false n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_while_false (b:=false)). Qed.

  Lemma en_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma eu_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma eg_yprog_while_false n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ while c do t done }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_while_false (b:=false)). Qed.

  (** [fork] *)
  Lemma an_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma au_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma ag_yprog_fork n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_fork (b:=false)). Qed.

  Lemma en_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma eu_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma eg_yprog_fork n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_fork (b:=false)). Qed.

  (** ** Memory writes *)
  (** A write evaluates its operands at once, logs the new memory and goes on
      in it ([yfocus_var_write], [yfocus_heap_write], [yfocus_heap_free]).  The
      side conditions on the prefix formula are stated on the writing pool
      itself, before and after the log is requested. *)
  (** Variable write [x := a] *)
  Lemma an_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_var_write n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply ag_log.
  Qed.

  Lemma en_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_var_write n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_var_write sch _ _ _ _ _ _ _ _ _ Ha).
    now apply eg_log.
  Qed.

  (** Heap write [!a := v] *)
  Lemma an_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply ag_log.
  Qed.

  Lemma en_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (yfocus_heap_write sch _ _ _ _ _ _ _ _ _ _ Ha Hv).
    now apply eg_log.
  Qed.

  (** Heap free *)
  Lemma an_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_heap_free n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply ag_log.
  Qed.

  Lemma en_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_heap_free n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (yfocus_heap_free sch _ _ _ _ _ _ _ _ Ha).
    now apply eg_log.
  Qed.

  (** ** [yield] *)
  (** The thread parks its continuation and the policy selects the next slot. *)
  Lemma an_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |= ψ )>) ->
    <( t, w |= φ AN ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply an_pool_select. Qed.

  Lemma au_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |= φ AU ψ )>) ->
    <( t, w |= φ AU ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply au_pool_select. Qed.

  Lemma ag_yprog_yield n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |=L AG φ )>) ->
    <( t, w |=L AG φ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply ag_pool_select. Qed.

  Lemma en_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v @ i := k) st mem a}, w |= ψ )>) ->
    <( t, w |= φ EN ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply en_pool_select. Qed.

  Lemma eu_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v @ i := k) st mem a}, w |= φ EU ψ )>) ->
    <( t, w |= φ EU ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply eu_pool_select. Qed.

  Lemma eg_yprog_yield n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v @ i := k) st mem a}, w |=L EG φ )>) ->
    <( t, w |=L EG φ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply eg_pool_select. Qed.

  (** ** Thread exit *)
  (** The last thread returns the final memory; otherwise the slot is removed
      and the policy selects among the remaining ones. *)
  Lemma ticl_yprog_exit_last {b} (v : P 1) st mem w (p : F b) :
    <( {Ret (mem, tt) : ctreeW Mem B (Mem * unit)}, w |= p )> ->
    <( {instr_focus sch v Fin.F1 (Ret tt) st mem}, w |= p )>.
  Proof. now rewrite instr_focus_ret, instr_pool_empty. Qed.

  Lemma an_yprog_exit {b} n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v -- i) st mem a}, w |= ψ )>) ->
    <( t, w |= φ AN ψ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply an_pool_select. Qed.

  Lemma au_yprog_exit {b} n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v -- i) st mem a}, w |= φ AU ψ )>) ->
    <( t, w |= φ AU ψ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply au_pool_select. Qed.

  Lemma ag_yprog_exit n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v -- i) st mem a}, w |=L AG φ )>) ->
    <( t, w |=L AG φ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply ag_pool_select. Qed.

  Lemma en_yprog_exit {b} n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v -- i) st mem a}, w |= ψ )>) ->
    <( t, w |= φ EN ψ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply en_pool_select. Qed.

  Lemma eu_yprog_exit {b} n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v -- i) st mem a}, w |= φ EU ψ )>) ->
    <( t, w |= φ EU ψ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply eu_pool_select. Qed.

  Lemma eg_yprog_exit n (v : P (S (S n))) i st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (Ret tt) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v -- i) st mem a}, w |=L EG φ )>) ->
    <( t, w |=L EG φ )>.
  Proof. intros t; subst t; rewrite instr_focus_ret; apply eg_pool_select. Qed.

  (** ** Loops: measure and invariant *)
  (** A loop head is a pool whose focused slot is about to test the condition
      of [<y{ while c do t done }>], with [k] to run after the loop.  The body may yield and
      fork, so the invariant and the measure range over whole loop heads: the
      pool, the focused slot, the policy state, the memory and the world.  The
      body is run in front of the next loop head, [Guard (ydenote <y{ while c do t done }> ;; k)],
      and its premise assumes the goal at the loop heads it may reach. *)
  Local Abbreviation wloop c t k := (ydenote (B:=B) <y{ while c do t done }> ;; k).

  (** Termination: every iteration reaches the goal or a smaller loop head. *)
  Theorem au_yprog_while {b} c t (k : T) (φ : ticllW Mem) (ψ : F b)
      (Ri : forall n, P (S n) -> Fin.t (S n) -> sched_state sch -> Mem -> WorldW Mem -> Prop)
      (f : forall n, P (S n) -> Fin.t (S n) -> sched_state sch -> Mem -> nat) :
    (forall n (v : P (S n)) i st mem w,
        Ri n v i st mem w ->
        exists bv : bool,
          <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> /\
          if bv then
            (forall n' (v' : P (S n')) i' st' mem' w',
                Ri n' v' i' st' mem' w' ->
                (f n' v' i' st' mem' < f n v i st mem)%nat ->
                <( {instr_focus sch v' i' (Guard (wloop c t k)) st' mem'}, w' |= φ AU ψ )>) ->
            <( {instr_focus sch v i (ydenote t ;; Guard (wloop c t k)) st mem}, w |= φ AU ψ )>
          else
            <( {instr_focus sch v i k st mem}, w |= φ AU ψ )>) ->
    forall n (v : P (S n)) i st mem w,
      Ri n v i st mem w ->
      <( {instr_focus sch v i (wloop c t k) st mem}, w |= φ AU ψ )>.
  Proof.
    intros H n v i st mem w HR.
    remember (f n v i st mem) as m eqn:Hm.
    revert n v i st mem w HR Hm.
    induction m as [m IH] using (well_founded_induction lt_wf).
    intros n v i st mem w HR ->.
    destruct (H _ _ _ _ _ _ HR) as ([|] & Hc & Hb).
    - eapply (ticl_yprog_while_true (b:=b)); [exact Hc |].
      apply Hb; intros n' v' i' st' mem' w' HR' Hlt.
      apply -> (ticl_yfocus_guard (b:=b)).
      eapply IH; [exact Hlt | exact HR' | reflexivity].
    - eapply (ticl_yprog_while_false (b:=b)); [exact Hc | exact Hb].
  Qed.

  (** Invariance of a loop that never exits.  The first premise is the one of
      [ag_bind_r]: take [φ := ψ] for a state formula and [φ := ⊤] for
      [ψ := AF χ].  The body takes a step and then reaches a loop head, stated
      for an arbitrary goal [χ] assumed at the loop heads. *)
  Theorem ag_yprog_while c t (k : T) (φ ψ : ticllW Mem)
      (R : forall n, P (S n) -> Fin.t (S n) -> sched_state sch -> Mem -> WorldW Mem -> Prop) :
    (forall (u : ctreeW Mem B (Mem * unit)) z, <( u, z |=L φ AU ψ )> -> <( u, z |=L ψ )>) ->
    (forall n (v : P (S n)) i st mem w,
        R n v i st mem w ->
        <( {instr_focus sch v i (wloop c t k) st mem}, w |=L ψ )> /\
        <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> /\
        forall χ : ticllW Mem,
          (forall n' (v' : P (S n')) i' st' mem' w',
              R n' v' i' st' mem' w' ->
              <( {instr_focus sch v' i' (Guard (wloop c t k)) st' mem'}, w' |=L χ )>) ->
          <( {instr_focus sch v i (ydenote t ;; Guard (wloop c t k)) st mem}, w |=L AX (φ AU χ) )>) ->
    forall n (v : P (S n)) i st mem w,
      R n v i st mem w ->
      <( {instr_focus sch v i (wloop c t k) st mem}, w |=L AG ψ )>.
  Proof.
    intros Hidem H n v i st mem w HR.
    apply ag_upto_ag; intro m; revert n v i st mem w HR.
    induction m as [|m IH]; intros n v i st mem w HR;
      destruct (H _ _ _ _ _ _ HR) as (Hψ & Hc & Hbody); cbn [ag_upto]; [exact Hψ |].
    assert (Hax : <( {instr_focus sch v i (wloop c t k) st mem}, w |=L AX (φ AU {ag_upto ψ m}) )>).
    { eapply (ticl_yprog_while_true (b:=false)); [exact Hc |].
      apply Hbody; intros n' v' i' st' mem' w' HR'.
      apply -> (ticl_yfocus_guard (b:=false)); now apply IH. }
    apply (ticl_an (Mem * unit) false) in Hax as (_ & Hs & Hnext).
    apply (ticl_an (Mem * unit) false); split; [exact Hψ | split; [exact Hs |]].
    intros t' w' TR; apply (au_ag_upto _ _ _ Hidem), Hnext, TR.
  Qed.

End Rules.
