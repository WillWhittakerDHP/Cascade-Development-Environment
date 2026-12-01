import Cascade.Family

/-!
# Cascade.Observation — what an observation settles, and when it only restates the question

An **observation** is a map `obs : M → O` from situations to outcomes; observing it and accepting
outcome `o` restricts the family to `restrict Γ (obs · = o)`.  It **resolves** a question `q` on `Γ`
when the outcome determines the answer on the family (`Resolves`): equivalently, the question factors
through it there, for a nonempty type of answers (`resolves_iff_factor`), and every outcome leaves at most one answer
(`resolves_iff_outcomes`).  Resolving is the sufficiency of a view (`Cascade.Family.field_view`), read
as a property of a test one could perform.

**Restating.**  The question itself always resolves itself (`resolves_self`).  An observation
**restates** the question on `Γ` when outcome and answer determine each other there (`Restates`,
`restates_iff`).  A restating observation is exactly a **coarsest** resolving observation: every
resolving observation carries at least its information on the family (`restates_iff_coarsest`).  So a
criterion that ranks observations by how many answers each outcome leaves cannot separate a
restating observation from an informative one — both leave at most one answer at every outcome
(`resolves_iff_outcomes`) — and an observation that restates the question ranks first by such a
criterion while telling nothing beyond the question (`Example.same_score`).  Whether an observation
merely restates the question is decided over a listed family by `restatesB` (`restatesB_iff`).

What makes an observation worth performing — its cost, its availability, its reliability — is supply
that this module does not give.
-/

namespace Cascade.Observation
open Cascade.Answer Cascade.Family

variable {M O O' A : Type} {Γ : Set M}

/-- `obs` **resolves** `q` on `Γ`: situations of the family with the same outcome have the same answer. -/
def Resolves (Γ : Set M) (obs : M → O) (q : M → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m' → q m = q m'

theorem resolves_self (q : M → A) : Resolves Γ q q := fun _ _ _ _ h => h

/-- **Resolving is factoring on the family.** -/
theorem resolves_iff_factor [Nonempty A] {obs : M → O} {q : M → A} :
    Resolves Γ obs q ↔ ∃ g : O → A, ∀ m ∈ Γ, q m = g (obs m) := by
  classical
  constructor
  · intro h
    refine ⟨fun o => if ho : ∃ m ∈ Γ, obs m = o then q ho.choose else Classical.arbitrary A, ?_⟩
    intro m hm
    have ho : ∃ m' ∈ Γ, obs m' = obs m := ⟨m, hm, rfl⟩
    simp only [ho, dite_true]
    exact h m hm _ ho.choose_spec.1 ho.choose_spec.2.symm
  · rintro ⟨g, hg⟩ m hm m' hm' he
    rw [hg m hm, hg m' hm', he]

/-- **Resolving is: every outcome leaves at most one answer.** -/
theorem resolves_iff_outcomes {obs : M → O} {q : M → A} :
    Resolves Γ obs q ↔ ∀ o, (Field (restrict Γ fun m => obs m = o) q).Subsingleton := by
  constructor
  · rintro h o _ ⟨m, ⟨hm, rfl⟩, rfl⟩ _ ⟨m', ⟨hm', he⟩, rfl⟩
    exact h m hm m' hm' he.symm
  · intro h m hm m' hm' he
    exact h (obs m) ⟨m, ⟨hm, rfl⟩, rfl⟩ ⟨m', ⟨hm', he.symm⟩, rfl⟩

/-- Resolving is kept by refining the observation on the family. -/
theorem Resolves.trans {obs : M → O} {obs' : M → O'} {q : M → A}
    (h₁ : Resolves Γ obs obs') (h₂ : Resolves Γ obs' q) : Resolves Γ obs q :=
  fun m hm m' hm' he => h₂ m hm m' hm' (h₁ m hm m' hm' he)

/-- `obs` **restates** `q` on `Γ`: outcome and answer determine each other on the family. -/
def Restates (Γ : Set M) (obs : M → O) (q : M → A) : Prop := Resolves Γ obs q ∧ Resolves Γ q obs

theorem restates_iff {obs : M → O} {q : M → A} :
    Restates Γ obs q ↔ ∀ m ∈ Γ, ∀ m' ∈ Γ, (obs m = obs m' ↔ q m = q m') :=
  ⟨fun h m hm m' hm' => ⟨h.1 m hm m' hm', h.2 m hm m' hm'⟩,
    fun h => ⟨fun m hm m' hm' => (h m hm m' hm').1, fun m hm m' hm' => (h m hm m' hm').2⟩⟩

theorem restates_self (q : M → A) : Restates Γ q q := ⟨resolves_self q, resolves_self q⟩

/-- **A restating observation is a coarsest resolving observation**: it resolves the question, and every
observation that resolves the question resolves it in turn. -/
theorem restates_iff_coarsest {obs : M → O} {q : M → A} :
    Restates Γ obs q ↔
      Resolves Γ obs q ∧ ∀ (O' : Type) (obs' : M → O'), Resolves Γ obs' q → Resolves Γ obs' obs := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun _ obs' h => h.trans h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, h₂ A q (resolves_self q)⟩

/-! **The score "answers left" does not separate restating from informative observations.**  On
`Bool × Bool` with the question "first coordinate", the question itself and the finer observation of
both coordinates both resolve it, leaving one answer at every outcome; only the first restates it. -/
namespace Example

def q : Bool × Bool → Bool := Prod.fst
def both : Bool × Bool → Bool × Bool := id

theorem same_score :
    Resolves Set.univ q q ∧ Resolves Set.univ both q ∧ Restates Set.univ q q ∧
      ¬ Restates Set.univ both q := by
  refine ⟨resolves_self q, fun m _ m' _ he => by rw [show m = m' from he], restates_self q, ?_⟩
  rintro ⟨-, h⟩
  have := h (true, true) trivial (true, false) trivial rfl
  simp [both] at this

end Example

/-! ## Listed check -/

/-- Whether `obs` restates `q` over a listed family. -/
def restatesB [DecidableEq O] [DecidableEq A] (ws : List M) (obs : M → O) (q : M → A) : Bool :=
  ws.all fun m => ws.all fun m' => (obs m == obs m') == (q m == q m')

theorem restatesB_iff [DecidableEq O] [DecidableEq A] (ws : List M) (obs : M → O) (q : M → A) :
    restatesB ws obs q = true ↔ Restates {m | m ∈ ws} obs q := by
  rw [restates_iff]
  simp only [restatesB, List.all_eq_true, beq_iff_eq, Set.mem_ofPred_eq]
  constructor
  · intro h m hm m' hm'
    have := h m hm m' hm'
    by_cases h1 : obs m = obs m' <;> by_cases h2 : q m = q m' <;> simp_all
  · intro h m hm m' hm'
    have := h m hm m' hm'
    by_cases h1 : obs m = obs m' <;> by_cases h2 : q m = q m' <;> simp_all

end Cascade.Observation
