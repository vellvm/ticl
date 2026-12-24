From Stdlib Require Import Fin Vector Strings.String.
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
  Lang.HeapImp
  Lang.Yield.Lang
  Utils.Vectors.

Generalizable All Variables.

Import CTreeNotations TiclNotations VectorNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.

(** * Structural temporal lemmas for Yield *)
(** Every lemma is about a pool [v] whose slot [i] is running [ydenote s ;; k]:
    the statement [s] followed by the rest [k] of that thread.  Each construct
    has one lemma per modality ([an_], [au_], [ag_], [en_], [eu_], [eg_]).

    - [skip], sequencing, conditionals, loop unrolling and [fork] take no step:
      their six lemmas are instances of one rule for an arbitrary formula
      ([ticl_yprog_*]).
    - A HeapImp command runs to completion in the focused thread
      ([*_yprog_atom]); a memory write is two steps, the request and the
      acknowledgement of its log ([*_yprog_var_write], [*_yprog_heap_write],
      [*_yprog_heap_free]).
    - [yield] and thread exit hand the pool to the scheduling policy, which
      takes one silent step to each of its alternatives: all of them for the
      [A] modalities, one of them for the [E] modalities. *)
Section Rules.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation T := (thread memE B).
  Local Abbreviation P := (pool memE B).
  Local Abbreviation F b := (ticl (writerE Mem) (opt (Mem * unit) b)).
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  Local Abbreviation instr_prog := (@instr_prog B).
  (** The pool after the policy takes alternative [a]. *)
  Local Abbreviation picked n v st mem a :=
    (instr_pool sch (S n) v (Some (fst (sched_pick sch n st a)))
       (snd (sched_pick sch n st a)) mem).

  (** ** Formula-generic rules for the silent constructs *)
  Lemma ticl_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w (p : F b) :
    <( {instr_focus sch v i k st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |= p )>.
  Proof. now rewrite yfocus_skip. Qed.

  Lemma ticl_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w (p : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |= p )>.
  Proof. now rewrite yfocus_seq. Qed.

  Lemma ticl_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool) (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_ite.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_while.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w (p : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= p )>.
  Proof.
    intros Hc Hk; rewrite yfocus_while.
    eapply ticl_bind_ret_eq; [exact Hc | exact Hk].
  Qed.

  Lemma ticl_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w (p : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= p )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |= p )>.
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
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma au_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma ag_yprog_skip n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i k st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_skip (b:=false)). Qed.

  Lemma en_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma eu_yprog_skip {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i k st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_skip (b:=b)). Qed.

  Lemma eg_yprog_skip n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i k st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote YSkip ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_skip (b:=false)). Qed.

  (** Sequencing *)
  Lemma an_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma au_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma ag_yprog_seq n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_seq (b:=false)). Qed.

  Lemma en_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma eu_yprog_seq {b} n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_seq (b:=b)). Qed.

  Lemma eg_yprog_seq n (v : P (S n)) i a c (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_seq (b:=false)). Qed.

  (** Conditional *)
  Lemma an_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma au_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma ag_yprog_ite n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_ite (b:=false)). Qed.

  Lemma en_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma eu_yprog_ite {b} n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_ite (b:=b)). Qed.

  Lemma eg_yprog_ite n (v : P (S n)) i c t e (k : T) st mem w (bv : bool)
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, bv)} w )> ->
    <( {instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_ite (b:=false)). Qed.

  (** Loop: one more iteration *)
  Lemma an_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma au_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma ag_yprog_while_true n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_while_true (b:=false)). Qed.

  Lemma en_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma eu_yprog_while_true {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_while_true (b:=b)). Qed.

  Lemma eg_yprog_while_true n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, true)} w )> ->
    <( {instr_focus sch v i (ydenote t ;; Guard (ydenote (YWhile c t) ;; k)) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_while_true (b:=false)). Qed.

  (** Loop: exit *)
  Lemma an_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma au_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma ag_yprog_while_false n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_while_false (b:=false)). Qed.

  Lemma en_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma eu_yprog_while_false {b} n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_while_false (b:=b)). Qed.

  Lemma eg_yprog_while_false n (v : P (S n)) i c t (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_comp c mem}, w |=R ret= {(mem, false)} w )> ->
    <( {instr_focus sch v i k st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YWhile c t) ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_while_false (b:=false)). Qed.

  (** [fork] *)
  Lemma an_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma au_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |= φ AU ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma ag_yprog_fork n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |=L AG φ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |=L AG φ )>.
  Proof. apply (ticl_yprog_fork (b:=false)). Qed.

  Lemma en_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma eu_yprog_fork {b} n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |= φ EU ψ )>.
  Proof. apply (ticl_yprog_fork (b:=b)). Qed.

  Lemma eg_yprog_fork n (v : P (S n)) i t1 t2 (k : T) st mem w
      (φ : ticllW Mem) :
    <( {instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem}, w |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem}, w |=L EG φ )>.
  Proof. apply (ticl_yprog_fork (b:=false)). Qed.

  (** ** Atomic HeapImp commands *)
  Lemma ticll_yprog_atom_l n (v : P (S n)) i p (k : T) st mem w (φ : ticllW Mem) :
    <( {instr_prog p mem}, w |=L φ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |=L φ )>.
  Proof. intros Hp; rewrite yfocus_atom; now apply ticll_bind_l. Qed.

  Lemma ticl_yprog_atom_ret {b} n (v : P (S n)) i p (k : T) st mem mem' w w' (ψ : F b) :
    <( {instr_prog p mem}, w |=R ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |= ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= ψ )>.
  Proof.
    intros Hp Hk; rewrite yfocus_atom.
    eapply ticl_bind_ret_eq; [exact Hp | exact Hk].
  Qed.

  (** A command that returns at once takes no step. *)
  Lemma an_yprog_atom {b} n (v : P (S n)) i p (k : T) st mem mem' w w'
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_prog p mem}, w |=R ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |= φ AN ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= φ AN ψ )>.
  Proof. apply (ticl_yprog_atom_ret (b:=b)). Qed.

  Lemma en_yprog_atom {b} n (v : P (S n)) i p (k : T) st mem mem' w w'
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_prog p mem}, w |=R ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |= φ EN ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= φ EN ψ )>.
  Proof. apply (ticl_yprog_atom_ret (b:=b)). Qed.

  Lemma au_yprog_atom {b} n (v : P (S n)) i p (k : T) st mem mem' w w'
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_prog p mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |= φ AU ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= φ AU ψ )>.
  Proof.
    intros Hp Hk; rewrite yfocus_atom.
    eapply (au_bind_r_eq (b:=b)); [exact Hp | exact Hk].
  Qed.

  Lemma eu_yprog_atom {b} n (v : P (S n)) i p (k : T) st mem mem' w w'
      (φ : ticllW Mem) (ψ : F b) :
    <( {instr_prog p mem}, w |=R φ EU ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |= φ EU ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= φ EU ψ )>.
  Proof.
    intros Hp Hk; rewrite yfocus_atom.
    eapply (eu_bind_r_eq (b:=b)); [exact Hp | exact Hk].
  Qed.

  Lemma ag_yprog_atom n (v : P (S n)) i p (k : T) st mem mem' w w' (φ ψ : ticllW Mem) :
    (forall (u : ctreeW Mem B (Mem * unit)) z, <( u, z |=L φ AU ψ )> -> <( u, z |=L ψ )>) ->
    <( {instr_prog p mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |=L AG ψ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |=L AG ψ )>.
  Proof.
    intros Hidem Hp Hk; rewrite yfocus_atom.
    eapply ag_bind_r with (φ:=φ); [exact Hidem | exact Hp |].
    intros [m u] z [[= <- <-] <-]; exact Hk.
  Qed.

  Lemma eg_yprog_atom n (v : P (S n)) i p (k : T) st mem mem' w w' (φ : ticllW Mem) :
    <( {instr_prog p mem}, w |=R φ EU ret= {(mem', tt)} w' )> ->
    <( {instr_focus sch v i k st mem'}, w' |=L EG φ )> ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |=L EG φ )>.
  Proof.
    intros Hp Hk; rewrite yfocus_atom.
    eapply eg_bind_r_eq; [exact Hp | exact Hk].
  Qed.

  (** General postcondition, for HeapImp's loop rules. *)
  Lemma au_yprog_atom_post {b} n (v : P (S n)) i p (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) (R : Mem * unit -> WorldW Mem -> Prop) :
    <( {instr_prog p mem}, w |=R φ AU ret R )> ->
    (forall mem' w', R (mem', tt) w' -> <( {instr_focus sch v i k st mem'}, w' |= φ AU ψ )>) ->
    <( {instr_focus sch v i (ydenote (YAtom p) ;; k) st mem}, w |= φ AU ψ )>.
  Proof.
    intros Hp Hk; rewrite yfocus_atom.
    eapply (au_bind_r (b:=b)); [exact Hp |].
    intros [m []] z HR; now apply Hk.
  Qed.

  (** ** Loops inside a HeapImp command *)
  (** A [while] loop whose body neither yields nor forks is a HeapImp loop, so
      HeapImp's variant and invariant rules apply to it in any pool. *)
  Theorem aul_yprog_while_atom n (v : P (S n)) i (k : T) st mem (t : CProg) Ri f c
      (φ ψ : ticllW Mem) :
    Ri mem ->
    <( {instr_comp c mem}, {Observed mem} |=R ret= {(mem, true)} {Observed mem} )> ->
    (forall mem,
        Ri mem ->
        exists (b : bool),
          <( {instr_comp c mem}, {Observed mem} |=R ret= {(mem, b)} {Observed mem} )> /\
          if b then
            <( {instr_prog t mem}, {Observed mem} |=L φ AU ψ )> \/
            <( {instr_prog t mem}, {Observed mem} |=R
               φ AU ret {fun '(mem', _) w' =>
                           w' = Observed mem' /\ Ri mem' /\ (f mem' < f mem)%nat} )>
          else
            <( {Ret (mem, inr unit tt) : ctreeW Mem B (Mem * (unit + unit))},
               {Observed mem} |=L ψ )>) ->
    <( {instr_focus sch v i (ydenote (YAtom (CWhile c t)) ;; k) st mem},
       {Observed mem} |=L φ AU ψ )>.
  Proof. intros; apply ticll_yprog_atom_l; eapply aul_cprog_while; eauto. Qed.

  Theorem au_yprog_while_atom {b} n (v : P (S n)) i (k : T) st mem (t : CProg) Ri f c
      (φ : ticllW Mem) (ψ : F b) bv :
    Ri mem ->
    <( {instr_comp c mem}, {Observed mem} |=R ret= {(mem, bv)} {Observed mem} )> ->
    (forall mem,
        Ri mem ->
        exists (b' : bool),
          <( {instr_comp c mem}, {Observed mem} |=R ret= {(mem, b')} {Observed mem} )> /\
          if b' then
            <( {instr_prog t mem}, {Observed mem} |=R
               φ AU ret {fun '(mem', _) w' =>
                           w' = Observed mem' /\ Ri mem' /\ (f mem' < f mem)%nat} )>
          else
            <( {instr_focus sch v i k st mem}, {Observed mem} |= φ AU ψ )>) ->
    <( {instr_focus sch v i (ydenote (YAtom (CWhile c t)) ;; k) st mem},
       {Observed mem} |= φ AU ψ )>.
  Proof.
    intros HR Hc H.
    eapply au_yprog_atom_post with
      (R:=fun '(m, _) (w' : WorldW Mem) =>
            w' = Observed m /\
            <( {instr_focus sch v i k st m}, {Observed m} |= φ AU ψ )>).
    - eapply aur_cprog_while_termination with (Ri:=Ri) (f:=f); eauto.
      intros m Hm; destruct (H m Hm) as (b' & Hb' & Hbody); exists b'; split; auto.
      destruct b'; auto.
      apply ret_ret; [constructor | split; auto].
    - intros mem' w' [-> Hk]; exact Hk.
  Qed.

  Theorem ag_yprog_while_atom n (v : P (S n)) i (k : T) st c (t : CProg)
      (R : Mem -> Prop) mem (φ ψ : ticllW Mem) :
    R mem ->
    (forall (u : ctreeW Mem B (Mem * unit)) w, <( u, w |=L φ AU ψ )> -> <( u, w |=L ψ )>) ->
    (forall mem,
        R mem ->
        <( {instr_prog (CWhile c t) mem}, {Observed mem} |=L ψ )> /\
        <( {instr_comp c mem}, {Observed mem} |=R ret= {(mem, true)} {Observed mem} )> /\
        <( {instr_prog t mem}, {Observed mem} |=R
           AX (φ AU ret {fun '(mem', _) w' => w' = Observed mem' /\ R mem'}) )>) ->
    <( {instr_focus sch v i (ydenote (YAtom (CWhile c t)) ;; k) st mem},
       {Observed mem} |=L AG ψ )>.
  Proof. intros; apply ticll_yprog_atom_l; eapply ag_cprog_while; eauto. Qed.

  (** ** Memory writes *)
  (** A write evaluates its operands at once, logs the new memory and goes on
      in it.  The side conditions on the prefix formula are stated on the
      writing pool itself, before and after the log is requested. *)
  (** Variable write [x := a] *)
  Lemma yfocus_var_write n (v : P (S n)) i x a r (k : T) st mem w :
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem ≃
    (log (update_store x r mem) ;; instr_focus sch v i k st (update_store x r mem)).
  Proof.
    intros Ha Hw; rewrite yfocus_atom.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (instr_prog_var_write _ _ _ _ Ha), bind_bind.
    apply sbisim_clo_bind_eq; intros [].
    rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma an_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_var_write n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply ag_log.
  Qed.

  Lemma en_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_var_write {b} n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_var_write n (v : P (S n)) i x a r (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_store x r mem in
    let t := instr_focus sch v i (ydenote (YAtom (CVarWrite x a)) ;; k) st mem in
    <( {instr_exp a mem}, w |=R ret= {(mem, r)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_var_write _ _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply eg_log.
  Qed.

  (** Heap write [!a := v] *)
  Lemma yfocus_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem w :
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem ≃
    (log (update_heap addr val mem) ;; instr_focus sch v i k st (update_heap addr val mem)).
  Proof.
    intros Ha Hv Hw; rewrite yfocus_atom.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    apply ret_sbisim in Hv as (z & [<- _] & Hv); auto.
    rewrite (instr_prog_heap_write _ _ _ _ _ Ha Hv), bind_bind.
    apply sbisim_clo_bind_eq; intros [].
    rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma an_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply ag_log.
  Qed.

  Lemma en_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_heap_write {b} n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := update_heap addr val mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapWrite ae ve)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    <( {instr_exp ve mem}, w |=R ret= {(mem, val)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hv Hw; subst t mem'.
    rewrite (yfocus_heap_write _ _ _ _ _ _ _ _ _ _ _ Ha Hv Hw).
    now apply eg_log.
  Qed.

  (** Heap free *)
  Lemma yfocus_heap_free n (v : P (S n)) i ae addr (k : T) st mem w :
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem ≃
    (log (free_heap addr mem) ;; instr_focus sch v i k st (free_heap addr mem)).
  Proof.
    intros Ha Hw; rewrite yfocus_atom.
    apply ret_sbisim in Ha as (y & [<- _] & Ha); auto.
    rewrite (instr_prog_heap_free _ _ _ Ha), bind_bind.
    apply sbisim_clo_bind_eq; intros [].
    rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma an_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ AN (φ' AN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (an_log (b:=b)).
  Qed.

  Lemma au_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ AU ψ )> ->
    <( t, w |= φ AU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (au_log (b:=b)).
  Qed.

  Lemma ag_yprog_heap_free n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L AG φ )> ->
    <( t, w |=L AG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply ag_log.
  Qed.

  Lemma en_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ φ' : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ' )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= ψ )> ->
    <( t, w |= φ EN (φ' EN ψ) )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (en_log (b:=b)).
  Qed.

  Lemma eu_yprog_heap_free {b} n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |= φ EU ψ )> ->
    <( t, w |= φ EU ψ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply (eu_log (b:=b)).
  Qed.

  Lemma eg_yprog_heap_free n (v : P (S n)) i ae addr (k : T) st mem w
      (φ : ticllW Mem) :
    let mem' := free_heap addr mem in
    let t := instr_focus sch v i (ydenote (YAtom (CHeapFree ae)) ;; k) st mem in
    <( {instr_exp ae mem}, w |=R ret= {(mem, addr)} w )> ->
    is_active w ->
    <( t, w |=L φ )> ->
    <( t, {Wait mem'} |=L φ )> ->
    <( {instr_focus sch v i k st mem'}, {Observed mem'} |=L EG φ )> ->
    <( t, w |=L EG φ )>.
  Proof.
    intros mem' t Ha Hw; subst t mem'.
    rewrite (yfocus_heap_free _ _ _ _ _ _ _ _ _ Ha Hw).
    now apply eg_log.
  Qed.

  (** ** [yield] *)
  (** The thread parks its continuation and the policy selects the next slot. *)
  Lemma an_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |= ψ )>) ->
    <( t, w |= φ AN ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply an_pool_select. Qed.

  Lemma au_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |= φ AU ψ )>) ->
    <( t, w |= φ AU ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply au_pool_select. Qed.

  Lemma ag_yprog_yield n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
    <( t, w |=L φ )> ->
    (forall a, <( {picked n (v @ i := k) st mem a}, w |=L AG φ )>) ->
    <( t, w |=L AG φ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply ag_pool_select. Qed.

  Lemma en_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v @ i := k) st mem a}, w |= ψ )>) ->
    <( t, w |= φ EN ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply en_pool_select. Qed.

  Lemma eu_yprog_yield {b} n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) (ψ : F b) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
    <( t, w |=L φ )> ->
    (exists a, <( {picked n (v @ i := k) st mem a}, w |= φ EU ψ )>) ->
    <( t, w |= φ EU ψ )>.
  Proof. intros t; subst t; rewrite yfocus_yield; apply eu_pool_select. Qed.

  Lemma eg_yprog_yield n (v : P (S n)) i (k : T) st mem w
      (φ : ticllW Mem) :
    let t := instr_focus sch v i (ydenote YYield ;; k) st mem in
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

End Rules.
