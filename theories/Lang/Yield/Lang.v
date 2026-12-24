From Stdlib Require Import Fin Vector Strings.String.
From TICL Require Import
  CTree.Core
  CTree.Events.State
  CTree.Events.Writer
  CTree.Events.Yield
  CTree.Interp.State.Mod
  CTree.Interp.Yield.Mod
  CTree.Interp.Yield.Pool
  Lang.HeapImp
  Utils.Vectors.

Generalizable All Variables.

Import CTreeNotations VectorNotations.
Local Open Scope ctree_scope.
Local Open Scope fin_vector_scope.

(** * Yield: HeapImp with cooperative threads *)
(** The statement syntax of the [ctrees] Yield example ([examples/Yield/Lang.v]):
    sequencing, conditionals, loops, [fork] and [yield].  Memory is HeapImp's:
    a statement is either one of those or a HeapImp command, and expressions
    and comparisons are HeapImp's.  Threads interleave only at [YYield] and at
    thread exit, so a HeapImp command runs without interruption. *)
Export HeapImp.

Inductive YProg :=
| YAtom (p : CProg)
| YSeq (l r : YProg)
| YIf (c : CComp) (t e : YProg)
| YWhile (c : CComp) (b : YProg)
| YSkip
| YFork (t1 t2 : YProg)
| YYield.

Coercion YAtom : CProg >-> YProg.

Section Denotation.
  Context {B : Type -> Type}.

  (** [YFork t1 t2] runs [t1] in a new thread and [t2] in the current one; both
      go on with whatever follows the fork. *)
  Fixpoint ydenote (s : YProg) : thread memE B :=
    match s with
    | YAtom p => lift_thread (cdenote_prog p)
    | YSeq l r => ydenote l ;; ydenote r
    | YIf c t e =>
        bv <- lift_thread (cdenote_comp c) ;;
        if bv then ydenote t else ydenote e
    | YWhile c b =>
        CTree.iter
          (fun _ =>
             cv <- lift_thread (cdenote_comp c) ;;
             if cv then ydenote b ;; continue else break) tt
    | YSkip => Ret tt
    | YFork t1 t2 => b <- fork ;; if b then ydenote t1 else ydenote t2
    | YYield => yield
    end.

  (** One thread running [s], scheduled by [sch]. *)
  Definition instr_yprog {HB : Bn -< B} (sch : Scheduler) (s : YProg)
      (st : sched_state sch) (mem : Mem) : ctreeW Mem B (Mem * unit) :=
    instr_pool sch 1 [ydenote s]%vector (Some Fin.F1) st mem.
End Denotation.

(** * Notations *)
Declare Scope yield_scope.
Declare Custom Entry yprog.
Notation "'<y{' p '}>'" := p (at level 0, p custom yprog at level 95) : yield_scope.
Notation "( x )" := x (in custom yprog, x at level 99) : yield_scope.
Notation "{ x }" := x (in custom yprog at level 0, x constr) : yield_scope.
Notation "x" := x (in custom yprog at level 0, x constr at level 0) : yield_scope.
Notation "'[' p ']'" := (YAtom p)
  (in custom yprog at level 0, p custom heapprog at level 95) : yield_scope.
Notation "'if' c 'then' t 'else' e" :=
  (YIf c t e) (in custom yprog at level 89,
    c constr, t custom yprog at level 99, e custom yprog at level 99) : yield_scope.
Notation "'while' c 'do' b 'done'" :=
  (YWhile c b) (in custom yprog at level 89,
    c constr, b custom yprog at level 99) : yield_scope.
Notation "'skip'" := YSkip (in custom yprog at level 0) : yield_scope.
Notation "t1 ;;; t2" := (YSeq t1 t2)
  (in custom yprog at level 90, right associativity) : yield_scope.

Lemma bind_ret_tt {E B} (t : ctree E B unit) : (t ;; Ret tt) ≅ t.
Proof.
  etransitivity; [| apply bind_ret_r].
  upto_bind_eq; intros []; reflexivity.
Qed.

(** * Thread equations *)
Section Equations.
  Context {B : Type -> Type} {HB : Bn -< B} (sch : Scheduler).
  Local Abbreviation T := (thread memE B).
  Local Abbreviation P := (pool memE B).

  Lemma ydenote_while c b :
    ydenote (B:=B) (YWhile c b) ≅
    (cv <- lift_thread (cdenote_comp c) ;;
     if cv then ydenote b ;; Guard (ydenote (YWhile c b)) else Ret tt).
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
    intro j; apply (Fin.caseS' j); [| intro z; inversion z]; cbn.
    now rewrite bind_ret_tt.
  Qed.

  Lemma yfocus_skip n (v : P (S n)) i (k : T) st mem :
    instr_focus sch v i (ydenote YSkip ;; k) st mem ≅ instr_focus sch v i k st mem.
  Proof. cbn [ydenote]; now rewrite bind_ret_l. Qed.

  Lemma yfocus_seq n (v : P (S n)) i a c (k : T) st mem :
    instr_focus sch v i (ydenote (YSeq a c) ;; k) st mem ≅
    instr_focus sch v i (ydenote a ;; (ydenote c ;; k)) st mem.
  Proof. cbn [ydenote]; now rewrite bind_bind. Qed.

  Lemma yfocus_atom n (v : P (S n)) i p (k : T) st mem :
    instr_focus sch v i (ydenote (YAtom p) ;; k) st mem ≃
    ('(mem', _) <- instr_prog p mem ;; instr_focus sch v i k st mem').
  Proof. cbn [ydenote]; apply instr_focus_prefix. Qed.

  Lemma yfocus_ite n (v : P (S n)) i c t e (k : T) st mem :
    instr_focus sch v i (ydenote (YIf c t e) ;; k) st mem ≃
    ('(mem', bv) <- instr_comp c mem ;;
     instr_focus sch v i ((if bv then ydenote t else ydenote e) ;; k) st mem').
  Proof. cbn [ydenote]; rewrite bind_bind; apply instr_focus_prefix. Qed.

  Lemma yfocus_while n (v : P (S n)) i c b (k : T) st mem :
    instr_focus sch v i (ydenote (YWhile c b) ;; k) st mem ≃
    ('(mem', cv) <- instr_comp c mem ;;
     instr_focus sch v i
       (if cv then ydenote b ;; Guard (ydenote (YWhile c b) ;; k) else k) st mem').
  Proof.
    assert (Heq : (ydenote (YWhile c b) ;; k) ≅
      (cv <- lift_thread (cdenote_comp c) ;;
       if cv then ydenote b ;; Guard (ydenote (YWhile c b) ;; k) else k)).
    { rewrite ydenote_while at 1; rewrite bind_bind.
      upto_bind_eq; intros [|].
      - rewrite bind_bind; upto_bind_eq; intros []; rewrite bind_guard; reflexivity.
      - rewrite bind_ret_l; reflexivity. }
    rewrite (instr_focus_equ sch n v i _ _ Heq st st eq_refl mem mem eq_refl).
    apply instr_focus_prefix.
  Qed.

  Lemma yfocus_fork n (v : P (S n)) i t1 t2 (k : T) st mem :
    instr_focus sch v i (ydenote (YFork t1 t2) ;; k) st mem ≃
    instr_focus sch ((ydenote t1 ;; k) :: v)%vector (Fin.FS i) (ydenote t2 ;; k) st mem.
  Proof. cbn [ydenote]; rewrite bind_bind; apply instr_focus_fork. Qed.

  Lemma yfocus_yield n (v : P (S n)) i (k : T) st mem :
    instr_focus sch v i (ydenote YYield ;; k) st mem ≃
    instr_pool sch (S n) (v @ i := k) None st mem.
  Proof. cbn [ydenote]; apply instr_focus_yield. Qed.
End Equations.
