From Stdlib Require Import
  Nat
  Strings.String
  QArith.QArith
  Arith.PeanoNat.


From ExtLib Require Import
  Structures.Maps
  Data.Map.FMapAList
  Data.Nat
  Data.String.

From TICL Require Import
  CTree.Core
  CTree.Interp.State.Mod
  CTree.Events.Heap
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
  Utils.Maps.

Generalizable All Variables.

Import CTree CTreeNotations TiclNotations.
Local Open Scope ticl_scope.
Local Open Scope ctree_scope.
Local Open Scope nat_scope.

(** * HeapImp: A simple imperative language with string-indexed variables and a heap *)
(** In this module we define a simple imperative language with string-indexed variables and a heap.
    The language is denoted in terms of a set of events [stateE], which include [get] and [put] events.
    The semantics of those events are given in terms of instrumentation handler [h_stateW], which is a state monad
    that also keeps track of the memory, which is a store (map from strings to natural numbers) and a heap.

    This is a simple deep-embedding of a simple imperative language, which allows us to prove structural versions of
    our sequential and loop lemmas from [State.v], over standard program constructs (assignments, conditionals, sequences, etc.).
*)
Module HeapImp.

  Import Ctx.
  (** A context is a map from strings to natural numbers *)
  Definition Store := alist string nat.
  Definition Heap := alist nat nat.

  (** Heap cells are keyed by equality on addresses.  ExtLib declares a [RelDec]
      instance for every order on [nat], and instance resolution would
      otherwise key the heap by [ge]. *)
  #[global] Instance Map_heap : Map nat nat Heap :=
    @Map_alist nat (@eq nat) ExtLib.Data.Nat.RelDec_eq nat.
  #[global] Instance MapOk_heap : MapOk (@eq nat) Map_heap :=
    @MapLaws_alist nat (@eq nat) ExtLib.Data.Nat.RelDec_eq nat
      ExtLib.Data.Nat.RelDecCorrect_eq _ _ _.

  Record Mem := { store: Store; heap: Heap }.

  Abbreviation memE := (stateE Mem).
  Opaque lookup.

  (** Convenience: update just the store, preserving the heap *)
  Definition update_store (x: string) (v: nat) (mem: Mem) : Mem :=
    {| store := add x v (store mem); heap := heap mem |}.

  (** Convenience: update just the heap, preserving the store *)
  Definition update_heap (a: nat) (v: nat) (mem: Mem) : Mem :=
    {| store := store mem; heap := add a v (heap mem) |}.

  (** Convenience: remove a heap cell, preserving the store *)
  Definition free_heap (a: nat) (mem: Mem) : Mem :=
    {| store := store mem; heap := remove a (heap mem) |}.

  (** Heap map equations *)
  Lemma heap_lookup_add_eq a (v : nat) (h : Heap) : lookup a (add a v h) = Some v.
  Proof.
    pose proof (mapsto_add_eq (R:=@eq nat) (V:=nat) h a v) as H.
    now apply mapsto_lookup in H.
  Qed.

  Lemma heap_lookup_add_neq a b (v : nat) (h : Heap) :
    b <> a -> lookup a (add b v h) = lookup a h.
  Proof.
    intros Hne.
    destruct (lookup a (add b v h)) eqn:Hc;
      destruct (lookup a h) eqn:Hr; rewrite ?mapsto_lookup in *.
    - apply mapsto_add_neq with (R:=eq) in Hc; auto.
      rewrite <- mapsto_lookup in *.
      rewrite Hc in Hr; inv Hr; auto.
    - apply mapsto_add_neq with (R:=eq) in Hc; auto.
      rewrite <- mapsto_lookup in Hc.
      rewrite Hc in Hr; inv Hr.
    - rewrite mapsto_add_neq with (R:=eq) in Hr.
      rewrite <- mapsto_lookup in Hr.
      rewrite Hc in Hr; inv Hr.
      apply Hne.
    - reflexivity.
      Unshelve.
      all: try exact eq; typeclasses eauto.
  Qed.
    
  (** * The syntax of HeapImp programs *)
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
  
  Inductive CProg :=
  | CIf (c: CComp) (t: CProg) (e: CProg)
  | CWhile (c: CComp) (b: CProg) 
  | CSkip
  | CHeapWrite (a: CExp) (v: CExp)
  | CHeapFree (a: CExp)
  | CVarWrite (x: string) (v: CExp)
  | CSeq (l r: CProg).

  (** Helper: compute the next fresh heap address *)
  Fixpoint fresh_addr (h: alist nat nat) : nat :=
    match h with
    | nil => 0
    | cons (k, _) rest => Nat.max (S k) (fresh_addr rest)
    end.

  (** Helper: initialize n consecutive heap cells starting at base *)
  Fixpoint heap_init (base n: nat) (h: Heap) : Heap :=
    match n with
    | 0 => h
    | S n' => add base 0 (heap_init (S base) n' h)
    end.

  Section Denotation.
    (** [B]: the branch signature; HeapImp is deterministic so it is never constrained. *)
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

    (** Denotation of programs to [ctree] *)
    Fixpoint cdenote_prog (s: CProg): ctree memE B unit :=
      match s with
      | CVarWrite x e =>
          v <- cdenote_exp e;;
          m <- get ;;
          put {| store := add x v (store m); heap := heap m |}
      | CHeapWrite a v =>
          addr <- cdenote_exp a ;;
          val <- cdenote_exp v ;;
          h_heapimp _ (HWrite addr val)
      | CHeapFree a =>
          addr <- cdenote_exp a ;;
          h_heapimp _ (HFree addr)
      | CIf c t e =>
          bv <- cdenote_comp c ;;
          if bv then
            cdenote_prog t
          else
            cdenote_prog e
      | CWhile c b =>       
          CTree.iter
            (fun _ =>
               cv <- cdenote_comp c ;;
               if cv then
                 bv <- cdenote_prog b ;;
                 continue
               else
                 break) tt
      | CSkip => Ret tt        
      | CSeq l r =>
          cdenote_prog l ;;
          cdenote_prog r
      end.

    (** Instrumentation of expressions, comparisons and programs *)
    Definition instr_exp(e: CExp) (mem: Mem) : ctreeW Mem B (Mem * nat) :=
      instr_stateE (cdenote_exp e) mem.

    Definition instr_comp(c: CComp) (mem: Mem) : ctreeW Mem B (Mem * bool) :=
      instr_stateE (cdenote_comp c) mem.
      
    Definition instr_prog(p: CProg) (mem: Mem) : ctreeW Mem B (Mem * unit) :=
      instr_stateE (cdenote_prog p) mem.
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

  (** Program grammar *)
  Declare Custom Entry heapprog.
  Notation "'<{' p '}>'" := p (at level 0, p custom heapprog at level 95) : heapimp_scope.
  Notation "( x )" := x (in custom heapprog, x at level 99) : heapimp_scope.
  Notation "{ x }" := x (in custom heapprog at level 0, x constr) : heapimp_scope.
  Notation "x" := x (in custom heapprog at level 0, x constr at level 0) : heapimp_scope.

  Notation "x ':=' c" := (CVarWrite x c)
    (in custom heapprog at level 0, x constr at level 0,
      c custom heapexp at level 95, no associativity) : heapimp_scope.
  Notation "'!' a ':=' v" := (CHeapWrite a v)
    (in custom heapprog at level 0, a custom heapexp at level 0,
      v custom heapexp at level 95, no associativity) : heapimp_scope.

  Notation "'if' c 'then' t 'else' e" :=
    (CIf c t e) (in custom heapprog at level 89,
      c constr, t custom heapprog at level 99, e custom heapprog at level 99) : heapimp_scope.
  Notation "'if' c 'then' t 'done'" :=
    (CIf c t CSkip) (in custom heapprog at level 89,
      c constr, t custom heapprog at level 99) : heapimp_scope.
  Notation "'while' c 'do' b 'done'" :=
    (CWhile c b) (in custom heapprog at level 89,
      c constr, b custom heapprog at level 99) : heapimp_scope.
  Notation "'skip'" :=
    (CSkip) (in custom heapprog at level 0) : heapimp_scope.
  Notation "t1 ;;; t2" := (CSeq t1 t2)
    (in custom heapprog at level 90, right associativity) : heapimp_scope.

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

  Section Lemmas.
    Context {B: Type -> Type}.
    (** Fix the branch signature of the denotations for this section. *)
    Local Abbreviation instr_exp := (@instr_exp B).
    Local Abbreviation instr_comp := (@instr_comp B).
    Local Abbreviation instr_prog := (@instr_prog B).
    Local Abbreviation instr_stateE := (@instr_stateE Mem B).
    Local Abbreviation log := (@log Mem B).

    (** * Evaluation equations *)
    (** Expressions and comparisons that return at once, and the commands built
        from them, up to strong bisimulation. *)
    Local Abbreviation RetW x := (Ret x : ctreeW Mem B _).

    Lemma instr_exp_const z mem :
      instr_exp (CConst z) mem ≅ RetW (mem, z).
    Proof. unfold instr_exp, instr_stateE; cbn; apply interp_state_ret. Qed.

    Lemma instr_exp_add a b mem x y :
      instr_exp a mem ≃ RetW (mem, x) ->
      instr_exp b mem ≃ RetW (mem, y) ->
      instr_exp (CAdd a b) mem ≃ RetW (mem, x + y).
    Proof.
      unfold instr_exp, instr_stateE; cbn [cdenote_exp]; intros Ha Hb.
      rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
      rewrite interp_state_bind, Hb, bind_ret_l; cbn [fst snd].
      rewrite interp_state_ret; reflexivity.
    Qed.

    Lemma instr_exp_heap_read a mem addr v :
      instr_exp a mem ≃ RetW (mem, addr) ->
      lookup addr (heap mem) = Some v ->
      instr_exp (CHeapRead a) mem ≃ RetW (mem, v).
    Proof.
      unfold instr_exp, instr_stateE; cbn [cdenote_exp]; intros Ha Hl.
      rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd h_heapimp].
      rewrite interp_state_bind, interp_state_get, bind_ret_l; cbn [fst snd].
      rewrite Hl, interp_state_ret; reflexivity.
    Qed.

    Lemma instr_comp_eq a b mem x y :
      instr_exp a mem ≃ RetW (mem, x) ->
      instr_exp b mem ≃ RetW (mem, y) ->
      instr_comp (CEq a b) mem ≃ RetW (mem, Nat.eqb x y).
    Proof.
      unfold instr_comp, instr_exp, instr_stateE; cbn [cdenote_comp]; intros Ha Hb.
      rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
      rewrite interp_state_bind, Hb, bind_ret_l; cbn [fst snd].
      rewrite interp_state_ret; reflexivity.
    Qed.

    Lemma instr_prog_var_write x a mem r :
      instr_exp a mem ≃ RetW (mem, r) ->
      instr_prog (CVarWrite x a) mem ≃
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
      instr_prog (CHeapWrite a v) mem ≃
      (log (update_heap addr val mem) ;; RetW (update_heap addr val mem, tt)).
    Proof.
      unfold instr_prog, instr_exp, instr_stateE; cbn [cdenote_prog]; intros Ha Hv.
      rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
      rewrite interp_state_bind, Hv, bind_ret_l; cbn [fst snd].
      apply instr_heapimp_write.
    Qed.

    Lemma instr_prog_seq a b mem :
      instr_prog (CSeq a b) mem ≅
      ('(mem', _) <- instr_prog a mem ;; instr_prog b mem').
    Proof.
      unfold instr_prog, instr_stateE; cbn [cdenote_prog].
      rewrite interp_state_bind; upto_bind_eq; intros [mem' []]; reflexivity.
    Qed.

    Lemma instr_prog_ite c t e mem (bv : bool) :
      instr_comp c mem ≃ RetW (mem, bv) ->
      instr_prog (CIf c t e) mem ≃ instr_prog (if bv then t else e) mem.
    Proof.
      unfold instr_prog, instr_comp, instr_stateE; cbn [cdenote_prog]; intros Hc.
      rewrite interp_state_bind, Hc, bind_ret_l; cbn [fst snd].
      destruct bv; reflexivity.
    Qed.

    Lemma instr_prog_heap_free a mem addr :
      instr_exp a mem ≃ RetW (mem, addr) ->
      instr_prog (CHeapFree a) mem ≃
      (log (free_heap addr mem) ;; RetW (free_heap addr mem, tt)).
    Proof.
      unfold instr_prog, instr_exp, instr_stateE; cbn [cdenote_prog]; intros Ha.
      rewrite interp_state_bind, Ha, bind_ret_l; cbn [fst snd].
      apply instr_heapimp_free.
    Qed.

    (** Utility lemmas *)
    Lemma var_eq{X}: forall (p: ctreeW Mem B X) c v m,
        lookup c (store m) = Some v ->      
        <( p, {Observed m} |=L obs <p{ c =? v }> )>.
    Proof.
      intros.
      apply ticl_act; eauto with ticl. 
    Qed.

    Lemma var_ge{X}: forall (p: ctreeW Mem B X) c v v' m,
        v' >= v ->
        lookup c (store m) = Some v' ->
        <( p, {Observed m} |=L obs <p{ c >=? v }> )>.
    Proof.
      intros.
      apply ticl_act; eauto with ticl.
      constructor.
      exists v'; intuition.
    Qed.

    Lemma var_le{X}: forall (p: ctreeW Mem B X) c v v' m,
        v' <= v ->
        lookup c (store m) = Some v' ->
        <( p, {Observed m} |=L obs <p{ c <=? v }> )>.
    Proof.
      intros.
      apply ticl_act; eauto with ticl.
      constructor.
      exists v'; intuition.
    Qed.

    (** An interpreted [Ret] returns its value and the unchanged state in one step
        with a native pre-return postcondition. Generic in [E]/[h] so its universes
        stay flexible. *)
    Lemma axr_state_ret_eq{E Σ W X} (h: E ~> stateT Σ (ctreeW W B)): forall (x: X) σ (w: WorldW W),
        is_live w ->
        <( {interp_state h (Ret x: ctree E B X) σ}, w |=R ret= {(σ, x)} w )>.
    Proof.
      intros.
      rewrite interp_state_ret.
      apply ret_ret; eauto with ticl.
    Qed.

    (** Comparing [x] and [c] returns a boolean [b] in one step *)
    Lemma axr_ccomp_lt: forall x (c: string) b mem w (v: nat),
        lookup c (store mem) = Some v ->
        b = Nat.ltb x v ->
        is_live w ->
        <( {instr_comp <b{ x <? c }> mem}, {w} |=R ret= {(mem, b)} {w} )>.
    Proof.
      intros; subst b.
      Opaque Nat.ltb.
      unfold instr_comp, instr_stateE; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
              rewrite interp_state_get || rewrite bind_ret_l).
      cbn.
      rewrite H; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
      apply ret_ret; eauto with ticl.
    Qed.
      
    (** Constant expressions are evaluated to the constant in one step *)
    Lemma axr_cexp_const: forall (v v': nat) mem mem' w w',
        v = v' ->
        mem = mem' ->
        w = w' ->
        is_live w ->
        <( {instr_exp v mem}, w |=R ret= {(mem', v')} w' )>.
    Proof.
      intros; subst.
      unfold instr_exp, instr_stateE; cbn.
      now apply axr_state_ret_eq.
    Qed.

    (** Adding [v1] to [c] returns [v2] in one step *)
    Lemma axr_cexp_add: forall (c: string) (v0 v1 v2: nat) mem mem' w w',
        lookup c (store mem) = Some v0  ->
        v2 = v0 + v1 ->
        mem = mem' ->
        w = w' ->
        is_live w ->
        <( {instr_exp <e{ c + v1 }> mem}, w |=R ret= {(mem', v2)} w' )>.
    Proof.
      intros; subst.
      unfold instr_exp, instr_stateE; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
              rewrite interp_state_get || rewrite bind_ret_l).
      cbn; rewrite H; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
      apply ret_ret; eauto with ticl.
    Qed.

    (** Subtracting [v1] from [c] returns [v2] in one step *)
    Lemma axr_cexp_sub: forall (c: string) (v0 v1 v2: nat) mem mem' w w',
        lookup c (store mem) = Some v0  ->
        v2 = v0 - v1 ->
        mem = mem' ->
        w = w' ->
        is_live w ->
        <( {instr_exp <e{ c - v1 }> mem}, w |=R ret= {(mem', v2)} w' )>.
    Proof.
      intros; subst.
      unfold instr_exp, instr_stateE; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret ||
              rewrite interp_state_get || rewrite bind_ret_l).
      cbn; rewrite H; cbn.
      repeat (rewrite interp_state_bind || rewrite interp_state_ret || rewrite bind_ret_l).
      apply ret_ret; eauto with ticl.
    Qed.
    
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
      intros; cbn.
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
        <( {instr_prog (CHeapWrite ae ve) mem}, w |= φ AU ψ )>.
    Proof.
      unfold instr_prog, instr_exp.
      intros; cbn.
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
        <( {instr_prog (CHeapFree ae) mem}, w |= φ AU ψ )>.
    Proof.
      unfold instr_prog, instr_exp.
      intros; cbn.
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
      intros; cbn.
      eapply (an_state_bind_r_eq _ _ (b:=true)); eauto.
    Qed.
    
    Lemma au_cprog_seq {suffix : bool}: forall a b mem mem' w w'
        (φ : ticllW Mem) (ψ : ticl (writerE Mem) (opt (Mem * unit) suffix)),
        <( {instr_prog a mem}, w |=R φ AU ret= {(mem', tt)} w' )> ->
        <( {instr_prog b mem'}, w' |= φ AU ψ )> ->
        <( {instr_prog <{ a ;;; b }> mem}, w |= φ AU ψ )>.
    Proof.
      unfold instr_prog.
      intros; cbn.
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
      intros; cbn.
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
      intros; cbn.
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
      unfold instr_prog, instr_comp; cbn; intros.
      apply (au_state_iter_next_eq _ _ (b:=b)) with tt w' mem'; eauto with ticl.
      - eapply (au_state_bind_r_eq _ _ (b:=true)).
        + cleft; eauto with ticl.
        + cbn; apply ticl_is_live in H1.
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
      unfold instr_prog, instr_comp; cbn; intros.
      unfold instr_stateE; rewrite interp_state_unfold_iter.
      eapply (au_bind_r_eq (b:=b)).
      - eapply (au_state_bind_r_eq _ _ (b:=true)).
        + cleft; eauto with ticl.
        + apply ticl_is_live in H0.
          cleft; apply axr_state_ret_eq; eauto with ticl.
      - cleft; eauto with ticl.
    Qed.

    (** Termination lemma for a while loop, lifts the [au_state_iter_prefix_nat] lemma from [State.v] 
        to the level of HeapImp programs. *)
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
               exists tt; cbn; intuition (eauto with ticl).
        + (* false *)
          left.
          eapply (au_state_bind_r_eq _ _ (b:=false)); eauto with ticl.
          * cleft; eauto with ticl.
          * cbn.
            apply (au_state_ret _ _ (b:=false)); eauto with ticl.
    Qed.

    (** Termination lemma for a while loop (suffix version) lifts the [au_state_iter_nat] lemma from [State.v] 
        to the level of HeapImp programs. *)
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
            apply (au_state_ret _ _ (b:=true)), ret_ret; cbn; intuition (eauto with ticl).
          * (* false *)
            apply (au_state_ret _ _ (b:=true)), ret_ret; intuition (eauto with ticl).
    Qed.

    (** Invariance lemma for an infinite while loop, lifts the [ag_state_iter] lemma from [State.v] 
        to the level of HeapImp programs. The second premise is the one of [ag_state_iter]. *)
    Lemma ag_cprog_while: forall c (t: CProg) (R : Mem -> Prop) mem (φ ψ : ticllW Mem),
        R mem ->
        (forall (u: ctreeW Mem B (Mem * unit)) w, <( u, w |=L φ AU ψ )> -> <( u, w |=L ψ )>) ->
        (forall mem,
            R mem ->
            <( {instr_prog <{while c do t done }> mem}, {Observed mem} |=L ψ )> /\
            <( {instr_comp c mem}, {Observed mem} |=R ret={(mem, true)} {Observed mem} )>  /\            
            <( {instr_prog t mem}, {Observed mem} |=R AX (φ AU ret {fun '(mem', _) w' => w' = Observed mem' /\ R mem'}) )>) ->
      <( {instr_prog <{ while c do t done }> mem}, {Observed mem} |=L AG ψ )>.
    Proof.
      unfold instr_prog, instr_comp. 
      intros; subst.
      eapply ag_state_iter with (φ:=φ) (R:=fun 'tt (mem : Mem) (w : WorldW Mem) =>
                                      w = Observed mem /\
                                      entails (Mem * unit) false ψ (instr_prog <{while c do t done }> mem) w /\
                                      entails (Mem * bool) true (CRet (fun y z => (mem, true) = y /\ w = z)) (instr_comp c mem) w /\
                                      entails (Mem * unit) true
                                        (Cx Q_A (CNow (fun _ => True))
                                          (Cu Q_A φ (CRet (fun '(mem', _) w' =>
                                            w' = Observed mem' /\ R mem'))))
                                        (instr_prog t mem) w); eauto with ticl.
      - intros [] mem' w' Hd (-> & Ht & Hc & HR); intuition.
        rewrite interp_state_bind.
        eapply (ticl_bind_ret_eq (b:=true)); eauto with ticl.
        cbn; rewrite interp_state_bind.
        eapply (ax_au_bind_r (b:=true)); [exact HR |].
        intros [mem_ []] w'' (Hd'' & HR').
        destruct (H1 _ HR') as (? & ? & ?).
        apply (au_state_ret _ _ (b:=true)), ret_ret; eauto with ticl.
        exists tt; subst; cbn; intuition (eauto with ticl).
    Qed.
  End Lemmas.
  
End HeapImp.
