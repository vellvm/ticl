From Stdlib Require Import
  Nat
  Strings.String
  Arith.PeanoNat.

From stdpp Require gmap strings.
Import stdpp.base (lookup, insert, delete).
Import stdpp.gmap (gmap).
Import stdpp.fin_maps (map_fold).

From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.Heap
  CTree.Events.State
  CTree.Events.Writer
  Utils.Maps.

Generalizable All Variables.

Import CTree.
Local Open Scope monad_scope.
Local Open Scope ctree_scope.
Local Open Scope nat_scope.

(** * Exp: expressions and comparisons over a store and a heap *)
(** The memory model, the expression and comparison syntax, their denotation
    into [stateE Mem] trees and their evaluation equations.  The statement
    languages [Lang.Heap] (sequential) and [Lang.Yield] (cooperative threads)
    are both built on this module and do not depend on each other. *)
Import Ctx.

(** A context is a map from strings to natural numbers *)
Definition Store := Ctx.Ctx.
Definition Heap := gmap nat nat.

Record Mem := { store: Store; heap: Heap }.

Abbreviation memE := (stateE Mem).

(** Convenience: update just the store, preserving the heap *)
Definition update_store (x: string) (v: nat) (mem: Mem) : Mem :=
  {| store := insert x v (store mem); heap := heap mem |}.

(** Convenience: update just the heap, preserving the store *)
Definition update_heap (a: nat) (v: nat) (mem: Mem) : Mem :=
  {| store := store mem; heap := insert a v (heap mem) |}.

(** Convenience: remove a heap cell, preserving the store *)
Definition free_heap (a: nat) (mem: Mem) : Mem :=
  {| store := store mem; heap := delete a (heap mem) |}.

(** * The syntax of expressions and comparisons *)
Inductive CExp :=
| CConst (z: nat)
| CAdd (x y: CExp)
| CSub (x y: CExp)
| CStoreRead (x: string)
| CHeapAlloc (v: CExp) (* allocate N: nat elements *)
| CHeapRead (a: CExp). (* dereference on address a *)

Coercion CStoreRead: string >-> CExp.
Coercion CConst: nat >-> CExp.

Variant CComp :=
  | CEq  (l r: CExp)
  | CLe (l r: CExp)
  | CLt  (l r: CExp).

(** Helper: the next fresh heap address, one past the greatest live address
    (0 for the empty heap).  Independent of the traversal order. *)
Definition fresh_addr (h : Heap) : nat :=
  map_fold (fun (k _ acc : nat) => Nat.max (S k) acc) 0 h.

(** Helper: initialize n consecutive heap cells starting at base *)
Fixpoint heap_init (base n: nat) (h: Heap) : Heap :=
  match n with
  | 0 => h
  | S n' => insert base 0 (heap_init (S base) n' h)
  end.

Section Denotation.
  (** [B]: the branch signature; expressions are deterministic so it is never constrained. *)
  Context {B: Type -> Type}.

  (** Lower shared heap commands to this backend's existing state effects. *)
  Definition h_heapimp : heapE ~> ctree memE B :=
    fun _ e =>
      match e in heapE X return ctree memE B X with
      | HRead a =>
          m <- get ;;
          match lookup a (heap m) with
          | Some v => Ret v
          | None => Stuck
          end
      | HWrite a v =>
          m <- get ;;
          put (update_heap a v m)
      | HAlloc n =>
          m <- get ;;
          let base := fresh_addr (heap m) in
          put {| store := store m; heap := heap_init base n (heap m) |} ;;
          Ret base
      | HFree a =>
          m <- get ;;
          put (free_heap a m)
      | HCAS a expected desired =>
          m <- get ;;
          match lookup a (heap m) with
          | None => Stuck
          | Some current =>
              if Nat.eqb current expected
              then put (update_heap a desired m) ;; Ret true
              else Ret false
          end
      end.

  (** Handler equations.  Zero allocation and absent frees still log the
      state; a matching CAS logs even when the value is unchanged, while a
      mismatching CAS returns without logging. *)
  Lemma instr_heapimp_alloc_zero (m : Mem) :
    instr_stateE (h_heapimp _ (HAlloc 0)) m ≃
      (log m;; Ret (m, fresh_addr (heap m)) : ctreeW Mem B (Mem * nat)).
  Proof.
    destruct m as [s h].
    unfold h_heapimp, instr_stateE.
    rewrite interp_state_bind, interp_state_get, bind_ret_l.
    cbn [heap_init heap store fst snd].
    rewrite interp_state_bind, interp_state_put, bind_bind.
    setoid_rewrite bind_ret_l.
    setoid_rewrite interp_state_ret; reflexivity.
  Qed.

  Lemma instr_heapimp_free a (m : Mem) :
    instr_stateE (h_heapimp _ (HFree a)) m ≃
      (log (free_heap a m);; Ret (free_heap a m, tt) : ctreeW Mem B (Mem * unit)).
  Proof.
    unfold h_heapimp, instr_stateE.
    rewrite interp_state_bind, interp_state_get, bind_ret_l.
    apply interp_state_put.
  Qed.

  Lemma instr_heapimp_write a v (m : Mem) :
    instr_stateE (h_heapimp _ (HWrite a v)) m ≃
      (log (update_heap a v m);; Ret (update_heap a v m, tt) : ctreeW Mem B (Mem * unit)).
  Proof.
    unfold h_heapimp, instr_stateE.
    rewrite interp_state_bind, interp_state_get, bind_ret_l.
    apply interp_state_put.
  Qed.

  Lemma instr_heapimp_cas_success a expected desired (m : Mem) :
    lookup a (heap m) = Some expected ->
    instr_stateE (h_heapimp _ (HCAS a expected desired)) m ≃
      (log (update_heap a desired m);; Ret (update_heap a desired m, true) : ctreeW Mem B (Mem * bool)).
  Proof.
    intros Lookup.
    unfold h_heapimp, instr_stateE.
    rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
    rewrite Lookup, Nat.eqb_refl.
    rewrite interp_state_bind, interp_state_put, bind_bind.
    setoid_rewrite bind_ret_l.
    setoid_rewrite interp_state_ret; reflexivity.
  Qed.

  Lemma instr_heapimp_cas_failure a actual expected desired (m : Mem) :
    lookup a (heap m) = Some actual -> actual <> expected ->
    instr_stateE (h_heapimp _ (HCAS a expected desired)) m ≃ (Ret (m, false) : ctreeW Mem B (Mem * bool)).
  Proof.
    intros Lookup Hne.
    unfold h_heapimp, instr_stateE.
    rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
    apply Nat.eqb_neq in Hne.
    rewrite Lookup, Hne.
    rewrite interp_state_ret; reflexivity.
  Qed.

  (** Denotation of expressions to [ctree] *)
  Fixpoint cdenote_exp(e: CExp): ctree memE B nat :=
    match e with
    | CStoreRead v => m <- get ;;
               match lookup v (store m) with
               | Some x => Ret x
               | None => Stuck
               end
    | CConst z => Ret z
    | CAdd a b =>
        x <- cdenote_exp a ;;
        y <- cdenote_exp b ;;
        Ret (x + y)
    | CSub a b =>
        x <- cdenote_exp a ;;
        y <- cdenote_exp b ;;
        Ret (x - y)
    | CHeapAlloc sz =>
        n <- cdenote_exp sz ;;
        h_heapimp _ (HAlloc n)
    | CHeapRead a =>
        addr <- cdenote_exp a ;;
        h_heapimp _ (HRead addr)
    end.

  (** Denotation of boolean comparison expressions to [ctree] *)
  Definition cdenote_comp(c: CComp): ctree memE B bool :=
    match c with
    | CEq a b =>
        x <- cdenote_exp a ;;
        y <- cdenote_exp b ;;
        Ret (x =? y)
    | CLe a b =>
        x <- cdenote_exp a ;;
        y <- cdenote_exp b ;;
        Ret (x <=? y)
    | CLt a b =>
        x <- cdenote_exp a ;;
        y <- cdenote_exp b ;;
        Ret (x <? y)
    end.

  (** Instrumentation of expressions, comparisons and programs *)
  Definition instr_exp(e: CExp) (mem: Mem) : ctreeW Mem B (Mem * nat) :=
    instr_stateE (cdenote_exp e) mem.

  Definition instr_comp(c: CComp) (mem: Mem) : ctreeW Mem B (Mem * bool) :=
    instr_stateE (cdenote_comp c) mem.
End Denotation.

(** * Notations *)
Declare Scope heapimp_scope.
Local Open Scope heapimp_scope.
Local Open Scope string_scope.


(** Expression grammar *)
Declare Custom Entry heapexp.
Notation "'<e{' e '}>'" := e (at level 0, e custom heapexp at level 95) : heapimp_scope.
Notation "( x )" := x (in custom heapexp, x at level 99) : heapimp_scope.
Notation "{ x }" := x (in custom heapexp at level 0, x constr) : heapimp_scope.
Notation "x" := x (in custom heapexp at level 0, x constr at level 0) : heapimp_scope.
Notation "a + b" := (CAdd a b)
  (in custom heapexp at level 50, left associativity) : heapimp_scope.
Notation "a - b" := (CSub a b)
  (in custom heapexp at level 50, left associativity) : heapimp_scope.
Notation "'!' a" := (CHeapRead a)
  (in custom heapexp at level 1) : heapimp_scope.

(** Comparison grammar *)
Declare Custom Entry heapcomp.
Notation "'<b{' c '}>'" := c (at level 0, c custom heapcomp at level 95) : heapimp_scope.
Notation "( x )" := x (in custom heapcomp, x at level 99) : heapimp_scope.
Notation "{ x }" := x (in custom heapcomp at level 0, x constr) : heapimp_scope.
Notation "x" := x (in custom heapcomp at level 0, x constr at level 0) : heapimp_scope.
Notation "a =? b" := (CEq a b)
  (in custom heapcomp at level 70, a custom heapexp, b custom heapexp, no associativity) : heapimp_scope.
Notation "a >=? b" := (CLe b a)
  (in custom heapcomp at level 70, a custom heapexp, b custom heapexp, no associativity) : heapimp_scope.
Notation "a >? b" := (CLt b a)
  (in custom heapcomp at level 70, a custom heapexp, b custom heapexp, no associativity) : heapimp_scope.
Notation "a <=? b" := (CLe a b)
  (in custom heapcomp at level 70, a custom heapexp, b custom heapexp, no associativity) : heapimp_scope.
Notation "a <? b" := (CLt a b)
  (in custom heapcomp at level 70, a custom heapexp, b custom heapexp, no associativity) : heapimp_scope.

(** Proposition grammar (Mem -> Prop) *)
Declare Custom Entry heapprop.
Notation "'<p{' p '}>'"
  := p (at level 0, p custom heapprop at level 95) : heapimp_scope.
Notation "( x )" := x (in custom heapprop, x at level 99) : heapimp_scope.
Notation "{ x }" := x (in custom heapprop at level 0, x constr) : heapimp_scope.
Notation "x" := x (in custom heapprop at level 0, x constr at level 0) : heapimp_scope.

Notation "x '=?' c" := (fun m : Mem => lookup x (store m) = Some c)
  (in custom heapprop at level 70,
    x constr at level 0, c constr at level 0, no associativity) : heapimp_scope.
Notation "x '<?' c" := (fun m : Mem => assert1 x (store m) (fun v => v < c))
  (in custom heapprop at level 70,
    x constr at level 0, c constr at level 0, no associativity) : heapimp_scope.
Notation "x '<=?' c" := (fun m : Mem => assert1 x (store m) (fun v => v <= c))
  (in custom heapprop at level 70,
    x constr at level 0, c constr at level 0, no associativity) : heapimp_scope.
Notation "x '>?' c" := (fun m : Mem => assert1 x (store m) (fun v => v > c))
  (in custom heapprop at level 70,
    x constr at level 0, c constr at level 0, no associativity) : heapimp_scope.
Notation "x '>=?' c" := (fun m : Mem => assert1 x (store m) (fun v => v >= c))
  (in custom heapprop at level 70,
    x constr at level 0, c constr at level 0, no associativity) : heapimp_scope.

(** * Evaluation equations *)
(** Expressions and comparisons that return at once, up to strong bisimulation. *)
Section Equations.
  Context {B: Type -> Type}.
  Local Abbreviation instr_exp := (@instr_exp B).
  Local Abbreviation instr_comp := (@instr_comp B).
  Local Abbreviation instr_stateE := (@instr_stateE Mem B).
  Local Abbreviation RetW x := (Ret x : ctreeW Mem B _).

  Lemma instr_exp_const (z : nat) mem :
    instr_exp <e{ z }> mem ≅ RetW (mem, z).
  Proof. unfold instr_exp, instr_stateE; cbn; apply interp_state_ret. Qed.

  Lemma instr_exp_add a b mem x y :
    instr_exp a mem ≃ RetW (mem, x) ->
    instr_exp b mem ≃ RetW (mem, y) ->
    instr_exp <e{ a + b }> mem ≃ RetW (mem, x + y).
  Proof.
    unfold instr_exp, instr_stateE; cbn [cdenote_exp]; intros Ha Hb.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, Hb, bind_ret_l; cbn [fst snd].
    rewrite interp_state_ret; reflexivity.
  Qed.

  Lemma instr_exp_heap_read a mem addr v :
    instr_exp a mem ≃ RetW (mem, addr) ->
    lookup addr (heap mem) = Some v ->
    instr_exp <e{ !a }> mem ≃ RetW (mem, v).
  Proof.
    unfold instr_exp, instr_stateE; cbn [cdenote_exp]; intros Ha Hl.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd h_heapimp].
    rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
    rewrite Hl, interp_state_ret; reflexivity.
  Qed.

  Lemma instr_comp_eq a b mem x y :
    instr_exp a mem ≃ RetW (mem, x) ->
    instr_exp b mem ≃ RetW (mem, y) ->
    instr_comp <b{ a =? b }> mem ≃ RetW (mem, Nat.eqb x y).
  Proof.
    unfold instr_comp, instr_exp, instr_stateE; cbn [cdenote_comp]; intros Ha Hb.
    rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
    rewrite interp_state_bind, Hb, bind_ret_l; cbn [fst snd].
    rewrite interp_state_ret; reflexivity.
  Qed.
End Equations.
