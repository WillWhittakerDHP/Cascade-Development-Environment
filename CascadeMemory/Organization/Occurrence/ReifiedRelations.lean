import Organization.Language.Occurrence

/-!
# Answering questions about joint relations from occurrences

A relation among several participants can be kept as a set of occurrences with one binary relation for each argument
position.  Every first-order question about the joint relations is then answered from the binary ones, by quantifying
an occurrence at each atom.  Two such representations over the same participants, sorts and names answer all these
questions alike exactly when they hold the same tuples, so neither the identity of an occurrence nor the number of
parallel ones is needed (`answers_alike_iff`).  Sentences that count occurrences are not among these questions
(`Organization.Language.ParallelOccurrences.counted`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.ReifiedRelations

open Cascade.Language

variable {σ : Signature} {E : Type} {O O' : σ.rel → Type}

/-- A sort of occurrences for each relation symbol `r`, and a binary symbol `(r, i)` relating an occurrence of `r` to
its participant at position `i`. -/
def positionSig (σ : Signature) : Signature where
  sort := σ.sort ⊕ σ.rel
  rel := σ.rel × ℕ
  arity p := .inr p.1 :: ((σ.arity p.1)[p.2]?.map Sum.inl).toList

/-- The joint relations carried by the occurrences: `r` holds of the tuples `args r o`.  Sorts and names are those of
`I`. -/
def joint (I : Interp σ E) (args : ∀ r, O r → List E) : Interp σ E :=
  { I with holds := fun r es => ∃ o, args r o = es }

/-- The occurrences with their positions, and no joint relation. -/
def positions (I : Interp σ E) (args : ∀ r, O r → List E) : Interp (positionSig σ) (E ⊕ Σ r, O r) where
  dom
    | .inl s => Sum.inl '' I.dom s
    | .inr r => Set.range fun o => .inr ⟨r, o⟩
  const c := (I.const c).map .inl
  holds p es := ∃ o e, (args p.1 o)[p.2]? = some e ∧ es = [.inr ⟨p.1, o⟩, .inl e]

/-- Variables move up by one, so that `0` is free for an occurrence. -/
def shift : Term → Term
  | .var x => .var (x + 1)
  | .const c => .const c

/-- An atom `r ts` becomes "some occurrence of `r` has the participants `ts` at its positions". -/
def reify : Formula σ → Formula (positionSig σ)
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (reify φ)
  | .and φ ψ => .and (reify φ) (reify ψ)
  | .or φ ψ => .or (reify φ) (reify ψ)
  | .rel r ts => if ts.length = (σ.arity r).length then
      .ex 0 (.inr r) (ts.zipIdx.foldr (fun t φ => .and (.rel (r, t.2) [.var 0, shift t.1]) φ) .tt) else .ff
  | .eq t u => .eq (shift t) (shift u)
  | .ex x s φ => .ex (x + 1) (.inl s) (reify φ)
  | .all x s φ => .all (x + 1) (.inl s) (reify φ)

theorem sat_reify (I : Interp σ E) (args : ∀ r, O r → List E) (hlen : ∀ r o, (args r o).length = (σ.arity r).length)
    (φ : Formula σ) : ∀ {ρ : Assign E} {ρ' : Assign (E ⊕ Σ r, O r)}, (∀ x, ρ' (x + 1) = (ρ x).map .inl) →
      (sat (positions I args) ρ' (reify φ) ↔ sat (joint I args) ρ φ) := by
  have ev {ρ : Assign E} {ρ' : Assign (E ⊕ Σ r, O r)} (h : ∀ x, ρ' (x + 1) = (ρ x).map .inl) (t : Term) :
      (shift t).eval (positions I args) ρ' = (t.eval (joint I args) ρ).map .inl := by
    cases t <;> simp [shift, Term.eval, h, positions, joint]
  have up {ρ : Assign E} {ρ' : Assign (E ⊕ Σ r, O r)} (h : ∀ x, ρ' (x + 1) = (ρ x).map .inl) (y : ℕ) (e : E) (x : ℕ) :
      Function.update ρ' (y + 1) (some (.inl e)) (x + 1) = (Function.update ρ y (some e) x).map .inl := by
    by_cases hx : x = y <;> simp [Function.update, hx, h]
  induction φ with
  | tt | ff => simp [reify, sat]
  | not φ ih => intro ρ ρ' h; simp [reify, sat, ih h]
  | and φ ψ ih ih' | or φ ψ ih ih' => intro ρ ρ' h; simp [reify, sat, ih h, ih' h]
  | eq t u =>
    intro ρ ρ' h
    simp only [reify, sat, ev h]
    cases t.eval (joint I args) ρ <;> cases u.eval (joint I args) ρ <;> simp
  | ex x s φ ih | all x s φ ih =>
    intro ρ ρ' h
    simp only [reify, sat, positions, Set.exists_mem_image, Set.forall_mem_image]
    first
      | exact exists_congr fun e => and_congr Iff.rfl (ih (up h x e))
      | exact forall_congr' fun e => imp_congr Iff.rfl (ih (up h x e))
  | rel r ts =>
    intro ρ ρ' h
    have conj (ρ'' : Assign (E ⊕ Σ r, O r)) (l : List (Term × ℕ)) :
        sat (positions I args) ρ'' (l.foldr (fun t φ => .and (.rel (r, t.2) [.var 0, shift t.1]) φ) .tt) ↔
          ∀ t ∈ l, sat (positions I args) ρ'' (.rel (r, t.2) [.var 0, shift t.1]) := by
      induction l with
      | nil => simp [sat]
      | cons t l ih => simp only [List.foldr_cons, sat, List.forall_mem_cons] at ih ⊢; rw [ih]
    have atom (o : O r) (t : Term) (i : ℕ) :
        sat (positions I args) (Function.update ρ' 0 (some (.inr ⟨r, o⟩))) (.rel (r, i) [.var 0, shift t]) ↔
          ∃ e, t.eval (joint I args) ρ = some e ∧ (args r o)[i]? = some e := by
      have := ev (ρ := ρ) (ρ' := Function.update ρ' 0 (some (.inr ⟨r, o⟩))) (by simpa using h) t
      simp only [sat, Term.evalList, this]
      cases t.eval (joint I args) ρ <;> simp [Term.eval, positions]
    have tuple (o : O r) (hl : ts.length = (σ.arity r).length) :
        Term.evalList (joint I args) ρ ts = some (args r o) ↔
          ∀ t ∈ ts.zipIdx, ∃ e, t.1.eval (joint I args) ρ = some e ∧ (args r o)[t.2]? = some e := by
      rw [evalList_eq_some_iff, List.forall₂_iff_get]
      simp only [hl, hlen, true_and, List.mem_zipIdx_iff_getElem?, Prod.forall, List.get_eq_getElem]
      refine ⟨fun H t i ht => ?_, fun H i h₁ h₂ => ?_⟩
      · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        have hi' : i < (args r o).length := by rw [hlen, ← hl]; exact hi
        exact ⟨_, H i (hl ▸ hi) (hlen r o ▸ hi'), List.getElem?_eq_getElem hi'⟩
      · obtain ⟨e, he, ha⟩ := H ts[i] i (by simp)
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
        exact he
    by_cases hl : ts.length = (σ.arity r).length
    · simp only [reify, hl, if_true, sat]
      constructor
      · rintro ⟨_, ⟨o, rfl⟩, H⟩
        exact ⟨_, (tuple o hl).2 fun t ht => (atom o t.1 t.2).1 ((conj _ _).1 H t ht), o, rfl⟩
      · rintro ⟨_, H, o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, (conj _ _).2 fun t ht => (atom o t.1 t.2).2 ((tuple o hl).1 H t ht)⟩
    · simp only [reify, hl, if_false, sat, false_iff]
      rintro ⟨_, H, o, rfl⟩
      exact hl ((evalList_eq_some_iff.1 H).length_eq.trans (hlen r o))

/-- An assignment to the participants, with variable `0` left unbound. -/
def lift (O : σ.rel → Type) (ρ : Assign E) : Assign (E ⊕ Σ r, O r)
  | 0 => none
  | x + 1 => (ρ x).map .inl

theorem answers_alike_iff (I : Interp σ E) {args : ∀ r, O r → List E} {args' : ∀ r, O' r → List E}
    (hlen : ∀ r o, (args r o).length = (σ.arity r).length) (hlen' : ∀ r o, (args' r o).length = (σ.arity r).length) :
    (∀ φ ρ, sat (positions I args) (lift O ρ) (reify φ) ↔ sat (positions I args') (lift O' ρ) (reify φ)) ↔
      ∀ r es, (∃ o, args r o = es) ↔ ∃ o, args' r o = es := by
  simp only [sat_reify I args hlen _ (ρ' := lift O _) fun _ => rfl,
    sat_reify I args' hlen' _ (ρ' := lift O' _) fun _ => rfl]
  refine ⟨fun H r es => ?_, fun H φ ρ => ?_⟩
  · have ev {O : σ.rel → Type} (args : ∀ r, O r → List E) :
        Term.evalList (joint I args) (fun x => es[x]?) ((List.range es.length).map .var) = some es := by
      rw [evalList_eq_some_iff, List.forall₂_iff_get]
      simp [Term.eval]
    have := H (.rel r ((List.range es.length).map .var)) fun x => es[x]?
    simp only [sat, ev, Option.some.injEq, exists_eq_left'] at this
    exact this
  · rw [show joint I args = joint I args' by simp only [joint, H]]

end Cascade.Organization.Occurrence.ReifiedRelations
