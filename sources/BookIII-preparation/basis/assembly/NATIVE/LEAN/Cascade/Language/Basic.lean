import Cascade.Answer.Field
import Cascade.Verdict
import Mathlib.Logic.Function.Basic

/-!
# Cascade.Language.Basic — signatures, interpretations, formulas and questions over families

A **language of inquiry** is fixed by a many-sorted relational **signature**: a type of sorts, a type
of relation symbols and, for each symbol, the list of sorts of its arguments.  The signature is pure
vocabulary.  What a symbol *means* is given by an **interpretation**: for every sort a domain of
existing elements, a partial assignment of elements to constant names, and for every relation
symbol the set of argument lists it holds of.  Nothing in an interpretation is fixed by the
signature: domains, denotations and extents are data of the interpretation, so they may differ from
one admissible situation to another.

**Formulas** are built from relation atoms `rel r ts` and equality `eq t u` between terms (variables
or constant names) by `not`, `and`, `or` and sorted quantifiers `ex x s φ`, `all x s φ`, which range
over the domain of sort `s` in the interpretation at hand.  An atom whose terms do not all denote is
false: a name with no referent supplies no fact (`sat_rel_iff`, `sat_eq_iff`).

A **polar question** has a presupposition and a body; in one interpretation its answer is `yes`,
`no`, or `inapplicable` (the presupposition fails).  Over a **family** `Γ` of admissible
interpretations, the exact answer is the answer field `Cascade.Answer.Field Γ (answer · q)`
(`Question.field`), classified by the semantic verdict `Question.verdict`
(`Question.verdict_noAdmissible_iff`, `Question.verdict_determined_iff`).  The family is declared:
this module never constructs one from evidence, and it does not assume that a fact absent from
some member is false in the others.

Three distinctions are kept apart by construction:
* **existence and interpretation** — membership of an element in a sort's domain is a fact of the
  interpretation, separate from whether a name denotes it;
* **non-denotation and negation** — an atom about a non-denoting name is false, while `not` of it is
  true; an inapplicable answer is a value of the question, not a refusal;
* **one situation and the family** — a relation may hold of a tuple in some admissible
  interpretations and fail in others; the field records exactly which answers occur.
-/

namespace Cascade.Language

/-- **A many-sorted relational signature.** -/
structure Signature where
  /-- the sorts -/
  sort : Type
  /-- the relation symbols -/
  rel : Type
  /-- the sorts of the arguments of each relation symbol -/
  arity : rel → List sort

/-- A term: a variable or a constant name. -/
inductive Term where
  | var (x : ℕ)
  | const (c : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- **Formulas** over a signature.  Quantifiers bind a named variable and range over the domain of
one sort. -/
inductive Formula (σ : Signature) where
  | tt
  | ff
  | not (φ : Formula σ)
  | and (φ ψ : Formula σ)
  | or (φ ψ : Formula σ)
  | rel (r : σ.rel) (ts : List Term)
  | eq (t u : Term)
  | ex (x : ℕ) (s : σ.sort) (φ : Formula σ)
  | all (x : ℕ) (s : σ.sort) (φ : Formula σ)

/-- **An interpretation** of a signature in a type of elements `E`. -/
structure Interp (σ : Signature) (E : Type) where
  /-- the existing elements of each sort -/
  dom : σ.sort → Set E
  /-- what each constant name denotes, if anything -/
  const : ℕ → Option E
  /-- the argument lists each relation symbol holds of -/
  holds : σ.rel → List E → Prop

/-- A variable assignment; `none` marks an unbound variable. -/
abbrev Assign (E : Type) := ℕ → Option E

/-- The empty assignment (for sentences). -/
def Assign.empty {E : Type} : Assign E := fun _ => none

variable {σ : Signature} {E : Type}

/-- The value of a term under an assignment. -/
def Term.eval (I : Interp σ E) (ρ : Assign E) : Term → Option E
  | .var x => ρ x
  | .const c => I.const c

/-- The values of a list of terms, when all of them denote. -/
def Term.evalList (I : Interp σ E) (ρ : Assign E) : List Term → Option (List E)
  | [] => some []
  | t :: ts =>
    match t.eval I ρ, Term.evalList I ρ ts with
    | some e, some es => some (e :: es)
    | _, _ => none

/-- **Satisfaction.** -/
def sat (I : Interp σ E) : Assign E → Formula σ → Prop
  | _, .tt => True
  | _, .ff => False
  | ρ, .not φ => ¬ sat I ρ φ
  | ρ, .and φ ψ => sat I ρ φ ∧ sat I ρ ψ
  | ρ, .or φ ψ => sat I ρ φ ∨ sat I ρ ψ
  | ρ, .rel r ts => ∃ es, Term.evalList I ρ ts = some es ∧ I.holds r es
  | ρ, .eq t u => ∃ e, t.eval I ρ = some e ∧ u.eval I ρ = some e
  | ρ, .ex x s φ => ∃ e ∈ I.dom s, sat I (Function.update ρ x (some e)) φ
  | ρ, .all x s φ => ∀ e ∈ I.dom s, sat I (Function.update ρ x (some e)) φ

theorem sat_rel_iff {I : Interp σ E} {ρ : Assign E} {r : σ.rel} {ts : List Term} :
    sat I ρ (.rel r ts) ↔ ∃ es, Term.evalList I ρ ts = some es ∧ I.holds r es := Iff.rfl

theorem sat_eq_iff {I : Interp σ E} {ρ : Assign E} {t u : Term} :
    sat I ρ (.eq t u) ↔ ∃ e, t.eval I ρ = some e ∧ u.eval I ρ = some e := Iff.rfl

/-- A non-denoting term makes an atom false. -/
theorem not_sat_rel_of_none {I : Interp σ E} {ρ : Assign E} {r : σ.rel} {ts : List Term}
    (h : Term.evalList I ρ ts = none) : ¬ sat I ρ (.rel r ts) := by
  rintro ⟨es, hes, -⟩; rw [h] at hes; cases hes

theorem evalList_eq_some_iff {I : Interp σ E} {ρ : Assign E} :
    ∀ {ts : List Term} {es : List E},
      Term.evalList I ρ ts = some es ↔ List.Forall₂ (fun t e => t.eval I ρ = some e) ts es
  | [], es => by cases es <;> simp [Term.evalList]
  | t :: ts, es => by
    simp only [Term.evalList]
    cases ht : t.eval I ρ with
    | none =>
      simp only
      constructor
      · intro h; cases h
      · intro h; cases h with | cons h1 _ => rw [ht] at h1; cases h1
    | some e =>
      cases hts : Term.evalList I ρ ts with
      | none =>
        simp only
        constructor
        · intro h; cases h
        · intro h
          cases h with
          | cons _ h2 =>
            have := (evalList_eq_some_iff (ts := ts)).2 h2
            rw [hts] at this; cases this
      | some es' =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact List.Forall₂.cons ht ((evalList_eq_some_iff (ts := ts)).1 hts)
        · intro h
          cases h with
          | cons h1 h2 =>
            rw [ht] at h1; cases h1
            have := (evalList_eq_some_iff (ts := ts)).2 h2
            rw [hts] at this; cases this; rfl

/-! ## Questions and their answers over a family -/

/-- **A polar question** with an explicit presupposition. -/
structure Question (σ : Signature) where
  presup : Formula σ
  body : Formula σ

open Classical in
/-- The answer of a polar question in one interpretation (sentences: the empty assignment). -/
noncomputable def Question.answer (q : Question σ) (I : Interp σ E) : Cascade.Ans :=
  if sat I Assign.empty q.presup then (if sat I Assign.empty q.body then .yes else .no)
  else .inapplicable

theorem Question.answer_yes_iff (q : Question σ) (I : Interp σ E) :
    q.answer I = .yes ↔ sat I Assign.empty q.presup ∧ sat I Assign.empty q.body := by
  unfold Question.answer; split_ifs <;> simp_all

theorem Question.answer_no_iff (q : Question σ) (I : Interp σ E) :
    q.answer I = .no ↔ sat I Assign.empty q.presup ∧ ¬ sat I Assign.empty q.body := by
  unfold Question.answer; split_ifs <;> simp_all

theorem Question.answer_inapplicable_iff (q : Question σ) (I : Interp σ E) :
    q.answer I = .inapplicable ↔ ¬ sat I Assign.empty q.presup := by
  unfold Question.answer; split_ifs <;> simp_all

/-- **The answer field** of a question over a family of interpretations. -/
def Question.field (q : Question σ) (Γ : Set (Interp σ E)) : Set Cascade.Ans :=
  Cascade.Answer.Field Γ q.answer

open Classical in
/-- Which answers occur over the family. -/
noncomputable def Question.poss (q : Question σ) (Γ : Set (Interp σ E)) : Cascade.Poss :=
  ⟨decide (.yes ∈ q.field Γ), decide (.no ∈ q.field Γ), decide (.inapplicable ∈ q.field Γ)⟩

/-- **The semantic verdict** of a question over a family. -/
noncomputable def Question.verdict (q : Question σ) (Γ : Set (Interp σ E)) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss (q.poss Γ)

theorem Question.poss_has_iff (q : Question σ) (Γ : Set (Interp σ E)) (a : Cascade.Ans) :
    (q.poss Γ).has a = true ↔ a ∈ q.field Γ := by
  cases a <;> simp [Question.poss, Cascade.Poss.has]

theorem Question.verdict_noAdmissible_iff (q : Question σ) (Γ : Set (Interp σ E)) :
    q.verdict Γ = .noAdmissible ↔ Γ = ∅ := by
  unfold Question.verdict
  rw [Cascade.Verdict.ofPoss_noAdmissible_iff]
  have key : (∀ a : Cascade.Ans, a ∉ q.field Γ) ↔ Γ = ∅ := by
    rw [← Cascade.Answer.Field.eq_empty_iff (q := q.answer)]
    exact ⟨fun h => Set.eq_empty_iff_forall_notMem.2 h, fun h a => by
      unfold Question.field; rw [h]; exact Set.notMem_empty a⟩
  rw [← key, Cascade.Ans.forall_iff]
  simp [Question.poss]

theorem Question.verdict_determined_iff (q : Question σ) (Γ : Set (Interp σ E)) (a : Cascade.Ans) :
    q.verdict Γ = .determined a ↔ q.field Γ = {a} := by
  unfold Question.verdict
  rw [Cascade.Verdict.ofPoss_determined_iff]
  constructor
  · intro h; ext b; rw [Set.mem_singleton_iff, ← Question.poss_has_iff]; exact h b
  · intro h b; rw [Question.poss_has_iff, h, Set.mem_singleton_iff]

/-- Two families with the same answer field have the same verdict. -/
theorem Question.verdict_eq_of_field_eq {E' : Type} (q : Question σ) {Γ : Set (Interp σ E)}
    {Γ' : Set (Interp σ E')} (h : q.field Γ = q.field Γ') : q.verdict Γ = q.verdict Γ' := by
  unfold Question.verdict Question.poss; rw [h]

/-- The verdict is computed from any `Poss` that records the field exactly. -/
theorem Question.verdict_eq_ofPoss (q : Question σ) (Γ : Set (Interp σ E)) (p : Cascade.Poss)
    (h : ∀ a, p.has a = true ↔ a ∈ q.field Γ) : q.verdict Γ = Cascade.Verdict.ofPoss p := by
  unfold Question.verdict
  congr 1
  have h1 := h .yes; have h2 := h .no; have h3 := h .inapplicable
  rcases p with ⟨y, n, i⟩
  simp only [Cascade.Poss.has] at h1 h2 h3
  simp only [Question.poss, Cascade.Poss.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases y <;> simp_all
  · cases n <;> simp_all
  · cases i <;> simp_all

/-! ## Static typing -/

section Typing
variable [DecidableEq σ.sort]

/-- The sort of a term under a context of variable sorts and declared constant sorts. -/
def Term.sortOf (Γv cs : ℕ → Option σ.sort) : Term → Option σ.sort
  | .var x => Γv x
  | .const c => cs c

/-- **The static typing check**: every atom's terms have the sorts of the symbol's arity, every
equality relates two terms of one sort, every variable used is bound by a quantifier of its sort.
Typing is a validation of questions, not part of their meaning: `sat` is defined for every formula. -/
def Formula.wellTyped (cs : ℕ → Option σ.sort) : (ℕ → Option σ.sort) → Formula σ → Bool
  | _, .tt | _, .ff => true
  | Γv, .not φ => Formula.wellTyped cs Γv φ
  | Γv, .and φ ψ | Γv, .or φ ψ => Formula.wellTyped cs Γv φ && Formula.wellTyped cs Γv ψ
  | Γv, .rel r ts => decide (ts.map (Term.sortOf Γv cs) = (σ.arity r).map some)
  | Γv, .eq t u =>
    match Term.sortOf Γv cs t, Term.sortOf Γv cs u with
    | some a, some b => decide (a = b)
    | _, _ => false
  | Γv, .ex x s φ | Γv, .all x s φ => Formula.wellTyped cs (Function.update Γv x (some s)) φ

/-- A well-typed question: presupposition and body type-check as sentences. -/
def Question.wellTyped (cs : ℕ → Option σ.sort) (q : Question σ) : Bool :=
  q.presup.wellTyped cs (fun _ => none) && q.body.wellTyped cs (fun _ => none)

end Typing

end Cascade.Language
