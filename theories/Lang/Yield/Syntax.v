From Stdlib Require Import Fin Vector Strings.String.
From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.Heap
  CTree.Events.State
  CTree.Events.Writer
  CTree.Events.Yield
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.Pool
  Lang.Exp.Syntax
  Utils.Vectors.

Generalizable All Variables.

Import VectorNotations.
Local Open Scope monad_scope.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.

(** * Yield: cooperative threads over [Lang.Exp] *)
(** The statement syntax of the [ctrees] Yield example ([examples/Yield/Lang.v]):
    sequencing, conditionals, loops, [fork] and [yield], with the memory
    statements of a store and a heap.  Expressions, comparisons and the memory
    model are those of [Lang.Exp].  Threads interleave only at [YYield] and at
    thread exit, so every other statement runs without interruption. *)
Inductive YProg :=
| YVarWrite (x : string) (v : CExp)
| YHeapWrite (a v : CExp)
| YHeapFree (a : CExp)
| YSeq (l r : YProg)
| YIf (c : CComp) (t e : YProg)
| YWhile (c : CComp) (b : YProg)
| YSkip
| YFork (t1 t2 : YProg)
| YYield.

Section Denotation.
  Context {B : Type -> Type}.

  (** [YFork t1 t2] runs [t1] in a new thread and [t2] in the current one; both
      go on with whatever follows the fork. *)
  Fixpoint ydenote (s : YProg) : thread memE B :=
    match s with
    | YVarWrite x e =>
        lift_thread (v <- cdenote_exp e ;; m <- get ;; put (update_store x v m))
    | YHeapWrite a v =>
        lift_thread (addr <- cdenote_exp a ;; val <- cdenote_exp v ;;
                     h_heapimp _ (HWrite addr val))
    | YHeapFree a =>
        lift_thread (addr <- cdenote_exp a ;; h_heapimp _ (HFree addr))
    | YSeq l r => ydenote l ;; ydenote r
    | YIf c t e =>
        bv <- lift_thread (cdenote_comp c) ;;
        if (bv : bool) then ydenote t else ydenote e
    | YWhile c b =>
        CTree.iter
          (fun _ =>
             cv <- lift_thread (cdenote_comp c) ;;
             if (cv : bool) then (ydenote b ;; continue) else break) tt
    | YSkip => Ret tt
    | YFork t1 t2 => b <- fork ;; if (b : bool) then ydenote t1 else ydenote t2
    | YYield => yield
    end.

  (** One thread running [s], scheduled by [sch]. *)
  Definition instr_yprog {HB : Bn -< B} (sch : Scheduler) (s : YProg)
      (st : sched_state sch) (mem : Mem) : ctreeW Mem B (Mem * unit) :=
    instr_pool sch 1 [ydenote s]%vector (Some Fin.F1) st mem.
End Denotation.

(** * Notations *)
(** Statements in [<y{ ... }>]; operands, addresses and conditions use the
    [heapexp] and [heapcomp] grammars of [Lang.Exp], so [heapimp_scope] must be
    open too.  A condition is a term or a comparison in parentheses:
    [if c then ...], [while (0 =? 0) do ...].  [fork t1 in t2] starts [t1] in a
    new thread and goes on with [t2]; both threads then run whatever follows the
    fork. *)
Declare Scope yield_scope.
Declare Custom Entry yprog.
Notation "'<y{' p '}>'" := p (at level 0, p custom yprog at level 95) : yield_scope.
Notation "( x )" := x (in custom yprog, x at level 99) : yield_scope.
Notation "{ x }" := x (in custom yprog at level 0, x constr) : yield_scope.
Notation "x" := x (in custom yprog at level 0, x constr at level 0) : yield_scope.
(** Shares its leading [constr] with the [x] embedding, hence level 0. *)
#[warnings="-level-0-notation-not-closed"]
Notation "x ':=' c" := (YVarWrite x c)
  (in custom yprog at level 0, x constr at level 0,
    c custom heapexp at level 95, no associativity) : yield_scope.
Notation "'!' a ':=' v" := (YHeapWrite a v)
  (in custom yprog at level 89, a custom heapexp at level 0,
    v custom heapexp at level 95, no associativity) : yield_scope.
Notation "'free' a" := (YHeapFree a)
  (in custom yprog at level 89, a custom heapexp at level 95) : yield_scope.
Notation "'if' c 'then' t 'else' e" :=
  (YIf c t e) (in custom yprog at level 89, c custom heapcomp at level 0,
    t custom yprog at level 99, e custom yprog at level 99) : yield_scope.
(** Shares its prefix with the [else] form, hence the same level. *)
#[warnings="-closed-notation-not-level-0"]
Notation "'if' c 'then' t 'done'" :=
  (YIf c t YSkip) (in custom yprog at level 89, c custom heapcomp at level 0,
    t custom yprog at level 99) : yield_scope.
Notation "'while' c 'do' b 'done'" :=
  (YWhile c b) (in custom yprog at level 0, c custom heapcomp at level 0,
    b custom yprog at level 99) : yield_scope.
Notation "'skip'" := YSkip (in custom yprog at level 0) : yield_scope.
Notation "'yield'" := YYield (in custom yprog at level 0) : yield_scope.
Notation "'fork' t1 'in' t2" := (YFork t1 t2)
  (in custom yprog at level 89, t1 custom yprog at level 99,
    t2 custom yprog at level 99) : yield_scope.
Notation "t1 ;;; t2" := (YSeq t1 t2)
  (in custom yprog at level 90, right associativity) : yield_scope.

Lemma bind_ret_tt {E B} (t : ctree E B unit) : (t ;; Ret tt) ≅ t.
Proof.
  etransitivity; [| apply bind_ret_r].
  upto_bind_eq; intros []; reflexivity.
Qed.

Local Open Scope heapimp_scope.
Local Open Scope yield_scope.

(** * Thread equations *)
Section Equations.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation T := (thread memE B).
  Local Abbreviation P := (pool memE B).
  Local Abbreviation instr_exp := (@instr_exp B).

  Lemma ydenote_while c b :
    ydenote (B:=B) <y{ while c do b done }> ≅
    (cv <- lift_thread (cdenote_comp c) ;;
     if (cv : bool) then (ydenote b ;; Guard (ydenote <y{ while c do b done }>)) else Ret tt).
  Proof.
    cbn [ydenote]; rewrite unfold_iter at 1; rewrite bind_bind.
    upto_bind_eq; intros [|].
    - rewrite bind_bind; upto_bind_eq; intros [].
      rewrite bind_ret_l; reflexivity.
    - rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma instr_yprog_focus s st mem :
    instr_yprog sch s st mem ≅
    instr_focus sch ([Ret tt]%vector : P 1) Fin.F1 (ydenote s ;; Ret tt) st mem.
  Proof.
    unfold instr_yprog, instr_focus; cbn [Vector.replace].
    apply instr_pool_equ; auto.
    intro j; apply (Fin.caseS' j); [| intro z; inversion z]; cbn -[Monad.bind].
    now rewrite bind_ret_tt.
  Qed.

  Lemma yfocus_skip n (v : P (S n)) i (k : T) st mem :
    instr_focus sch v i (ydenote <y{ skip }> ;; k) st mem ≅ instr_focus sch v i k st mem.
  Proof. cbn [ydenote]; now rewrite bind_ret_l. Qed.

  Lemma yfocus_seq n (v : P (S n)) i a c (k : T) st mem :
    instr_focus sch v i (ydenote <y{ a ;;; c }> ;; k) st mem ≅
    instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem.
  Proof. cbn [ydenote]; now rewrite bind_bind. Qed.

  (** A statement that logs one memory update and goes on in the new memory. *)
  Lemma yfocus_log n (v : P (S n)) i (t0 : ctree memE B unit) (k : T) st mem mem' :
    instr_stateE t0 mem ≃ (log mem' ;; Ret (mem', tt) : ctreeW Mem B (Mem * unit)) ->
    instr_focus sch v i (lift_thread t0 ;; k) st mem ≃
    (log mem' ;; instr_focus sch v i k st mem').
  Proof.
    intros Ht; rewrite instr_focus_prefix, Ht, bind_bind.
    apply sbisim_clo_bind_eq; intros [].
    rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma yfocus_var_write n (v : P (S n)) i x a r (k : T) st mem :
    instr_exp a mem ≃ (Ret (mem, r) : ctreeW Mem B (Mem * nat)) ->
    instr_focus sch v i (ydenote <y{ x := a }> ;; k) st mem ≃
    (log (update_store x r mem) ;; instr_focus sch v i k st (update_store x r mem)).
  Proof.
    unfold instr_exp, instr_stateE; intros Ha; cbn [ydenote].
    apply yfocus_log; unfold instr_stateE.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
    apply interp_state_put.
  Qed.

  Lemma yfocus_heap_write n (v : P (S n)) i ae ve addr val (k : T) st mem :
    instr_exp ae mem ≃ (Ret (mem, addr) : ctreeW Mem B (Mem * nat)) ->
    instr_exp ve mem ≃ (Ret (mem, val) : ctreeW Mem B (Mem * nat)) ->
    instr_focus sch v i (ydenote <y{ !ae := ve }> ;; k) st mem ≃
    (log (update_heap addr val mem) ;; instr_focus sch v i k st (update_heap addr val mem)).
  Proof.
    unfold instr_exp, instr_stateE; intros Ha Hv; cbn [ydenote].
    apply yfocus_log; unfold instr_stateE.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, Hv, bind_ret_l; cbn [fst snd].
    apply instr_heapimp_write.
  Qed.

  Lemma yfocus_heap_free n (v : P (S n)) i ae addr (k : T) st mem :
    instr_exp ae mem ≃ (Ret (mem, addr) : ctreeW Mem B (Mem * nat)) ->
    instr_focus sch v i (ydenote <y{ free ae }> ;; k) st mem ≃
    (log (free_heap addr mem) ;; instr_focus sch v i k st (free_heap addr mem)).
  Proof.
    unfold instr_exp, instr_stateE; intros Ha; cbn [ydenote].
    apply yfocus_log; unfold instr_stateE.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    apply instr_heapimp_free.
  Qed.

  Lemma yfocus_ite n (v : P (S n)) i c t e (k : T) st mem :
    instr_focus sch v i (ydenote <y{ if c then t else e }> ;; k) st mem ≃
    ('(mem', bv) <- instr_comp c mem ;;
     instr_focus sch v i ((if (bv : bool) then ydenote t else ydenote e) ;; k) st mem').
  Proof. cbn [ydenote]; rewrite bind_bind; apply instr_focus_prefix. Qed.

  Lemma yfocus_while n (v : P (S n)) i c b (k : T) st mem :
    instr_focus sch v i (ydenote <y{ while c do b done }> ;; k) st mem ≃
    ('(mem', cv) <- instr_comp c mem ;;
     instr_focus sch v i
       (if (cv : bool) then (ydenote b ;; Guard (ydenote <y{ while c do b done }> ;; k)) else k) st mem').
  Proof.
    assert (Heq : (ydenote <y{ while c do b done }> ;; k) ≅
      (cv <- lift_thread (cdenote_comp c) ;;
       if (cv : bool) then (ydenote b ;; Guard (ydenote <y{ while c do b done }> ;; k)) else k)).
    { rewrite ydenote_while at 1; rewrite bind_bind.
      upto_bind_eq; intros [|].
      - rewrite bind_bind; upto_bind_eq; intros []; rewrite bind_guard; reflexivity.
      - rewrite bind_ret_l; reflexivity. }
    rewrite (instr_focus_equ sch n v i _ _ Heq st st eq_refl mem mem eq_refl).
    apply instr_focus_prefix.
  Qed.

  Lemma yfocus_fork n (v : P (S n)) i t1 t2 (k : T) st mem :
    instr_focus sch v i (ydenote <y{ fork t1 in t2 }> ;; k) st mem ≃
    instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem.
  Proof. cbn [ydenote]; rewrite bind_bind; apply instr_focus_fork. Qed.

  Lemma yfocus_yield n (v : P (S n)) i (k : T) st mem :
    instr_focus sch v i (ydenote <y{ yield }> ;; k) st mem ≃
    instr_pool sch (S n) (v @ i := k) None st mem.
  Proof. cbn [ydenote]; apply instr_focus_yield. Qed.
End Equations.
