From Stdlib Require Import
  Nat
  Strings.String
  Arith.PeanoNat.

From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.Heap
  CTree.Events.State
  CTree.Events.Writer
  Lang.Exp.Syntax
  Utils.Maps.

Generalizable All Variables.

Import CTree.
Local Open Scope monad_scope.
Local Open Scope ctree_scope.
Local Open Scope nat_scope.

(** * Heap: a sequential imperative language over [Lang.Exp] *)
(** Statements over the store and heap of [Lang.Exp]: assignment, heap write
    and free, sequencing, conditionals and loops.  Programs denote into
    [stateE Mem] trees and are instrumented by [h_stateW], which logs every
    memory update. *)
Import Ctx.

(** * The syntax of Heap programs *)
Inductive CProg :=
| CIf (c: CComp) (t: CProg) (e: CProg)
| CWhile (c: CComp) (b: CProg)
| CSkip
| CHeapWrite (a: CExp) (v: CExp)
| CHeapFree (a: CExp)
| CVarWrite (x: string) (v: CExp)
| CSeq (l r: CProg).

Section Denotation.
  (** [B]: the branch signature; Heap is deterministic so it is never constrained. *)
  Context {B: Type -> Type}.

  (** Denotation of programs to [ctree] *)
  Fixpoint cdenote_prog (s: CProg): ctree memE B unit :=
    match s with
    | CVarWrite x e =>
        v <- cdenote_exp e;;
        m <- get ;;
        put (update_store x v m)
    | CHeapWrite a v =>
        addr <- cdenote_exp a ;;
        val <- cdenote_exp v ;;
        h_heapimp _ (HWrite addr val)
    | CHeapFree a =>
        addr <- cdenote_exp a ;;
        h_heapimp _ (HFree addr)
    | CIf c t e =>
        bv <- cdenote_comp c ;;
        if (bv : bool) then
          cdenote_prog t
        else
          cdenote_prog e
    | CWhile c b =>
        CTree.iter
          (fun _ =>
             cv <- cdenote_comp c ;;
             if (cv : bool) then
               bv <- cdenote_prog b ;;
               continue
             else
               break) tt
    | CSkip => Ret tt
    | CSeq l r =>
        cdenote_prog l ;;
        cdenote_prog r
    end.

  (** Instrumentation of programs *)
  Definition instr_prog(p: CProg) (mem: Mem) : ctreeW Mem B (Mem * unit) :=
    instr_stateE (cdenote_prog p) mem.
End Denotation.

(** * Notations *)
Local Open Scope heapimp_scope.
Local Open Scope string_scope.

(** Program grammar *)
(** A condition is a term or a comparison in parentheses: [if c then ...],
    [while (0 <? "c") do ...]. *)
Declare Custom Entry heapprog.
Notation "'<{' p '}>'" := p (at level 0, p custom heapprog at level 95) : heapimp_scope.
Notation "( x )" := x (in custom heapprog, x at level 99) : heapimp_scope.
Notation "{ x }" := x (in custom heapprog at level 0, x constr) : heapimp_scope.
Notation "x" := x (in custom heapprog at level 0, x constr at level 0) : heapimp_scope.

(** Shares its leading [constr] with the [x] embedding, hence level 0. *)
#[warnings="-level-0-notation-not-closed"]
Notation "x ':=' c" := (CVarWrite x c)
  (in custom heapprog at level 0, x constr at level 0,
    c custom heapexp at level 95, no associativity) : heapimp_scope.
Notation "'!' a ':=' v" := (CHeapWrite a v)
  (in custom heapprog at level 89, a custom heapexp at level 0,
    v custom heapexp at level 95, no associativity) : heapimp_scope.

Notation "'free' a" := (CHeapFree a)
  (in custom heapprog at level 89, a custom heapexp at level 95) : heapimp_scope.

Notation "'if' c 'then' t 'else' e" :=
  (CIf c t e) (in custom heapprog at level 89, c custom heapcomp at level 0,
    t custom heapprog at level 99, e custom heapprog at level 99) : heapimp_scope.
(** Shares its prefix with the [else] form, hence the same level. *)
#[warnings="-closed-notation-not-level-0"]
Notation "'if' c 'then' t 'done'" :=
  (CIf c t CSkip) (in custom heapprog at level 89, c custom heapcomp at level 0,
    t custom heapprog at level 99) : heapimp_scope.
Notation "'while' c 'do' b 'done'" :=
  (CWhile c b) (in custom heapprog at level 0, c custom heapcomp at level 0,
    b custom heapprog at level 99) : heapimp_scope.
Notation "'skip'" :=
  (CSkip) (in custom heapprog at level 0) : heapimp_scope.
Notation "t1 ;;; t2" := (CSeq t1 t2)
  (in custom heapprog at level 90, right associativity) : heapimp_scope.

(** * Evaluation equations *)
(** Commands whose operands return at once, up to strong bisimulation. *)
Section Equations.
  Context {B: Type -> Type}.
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  Local Abbreviation instr_prog := (@instr_prog B).
  Local Abbreviation instr_stateE := (@instr_stateE Mem B).
  Local Abbreviation log := (@log Mem B).
  Local Abbreviation RetW x := (Ret x : ctreeW Mem B _).

  Lemma instr_prog_var_write x a mem r :
    instr_exp a mem ≃ RetW (mem, r) ->
    instr_prog <{ x := a }> mem ≃
    (log (update_store x r mem) ;; RetW (update_store x r mem, tt)).
  Proof.
    unfold instr_prog, instr_exp, instr_stateE; cbn [cdenote_prog]; intros Ha.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
    apply interp_state_put.
  Qed.

  Lemma instr_prog_heap_write a v mem addr val :
    instr_exp a mem ≃ RetW (mem, addr) ->
    instr_exp v mem ≃ RetW (mem, val) ->
    instr_prog <{ !a := v }> mem ≃
    (log (update_heap addr val mem) ;; RetW (update_heap addr val mem, tt)).
  Proof.
    unfold instr_prog, instr_exp, instr_stateE; cbn [cdenote_prog]; intros Ha Hv.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, Hv, bind_ret_l; cbn [fst snd].
    apply instr_heapimp_write.
  Qed.

  Lemma instr_prog_seq a b mem :
    instr_prog <{ a ;;; b }> mem ≅
    ('(mem', _) <- instr_prog a mem ;; instr_prog b mem').
  Proof.
    unfold instr_prog, instr_stateE; cbn [cdenote_prog].
    rewrite interp_state_bind; upto_bind_eq; intros [mem' []]; reflexivity.
  Qed.

  Lemma instr_prog_ite c t e mem (bv : bool) :
    instr_comp c mem ≃ RetW (mem, bv) ->
    instr_prog <{ if c then t else e }> mem ≃ instr_prog (if bv then t else e) mem.
  Proof.
    unfold instr_prog, instr_comp, instr_stateE; cbn [cdenote_prog]; intros Hc.
    rewrite interp_state_bind, Hc, bind_ret_l; cbn [fst snd].
    destruct bv; reflexivity.
  Qed.

  Lemma instr_prog_heap_free a mem addr :
    instr_exp a mem ≃ RetW (mem, addr) ->
    instr_prog <{ free a }> mem ≃
    (log (free_heap addr mem) ;; RetW (free_heap addr mem, tt)).
  Proof.
    unfold instr_prog, instr_exp, instr_stateE; cbn [cdenote_prog]; intros Ha.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    apply instr_heapimp_free.
  Qed.
End Equations.
