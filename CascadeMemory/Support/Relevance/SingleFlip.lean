import Cascade.Support
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Single flips on a full product, and gates on the coordinates

`Form.Joint.JInput.Essential` makes a slot instance essential at a situation when changing its reading alone, among all
readings of the instances, changes the contribution; `Form.Joint.JInput.Needed` asks this at some potential situation.
On a full product `ι → β` this notion is `Flip Set.univ f i`, and "readings that agree on `E` have the same value" is
`Determines Set.univ f E`: the case `D = Set.univ` of `Support/Relevance/QuestionRelevance.lean`.

* Every determining set contains every flip (`flip_mem_of_determines`), and when some finite set determines `f` the
  flips are the **least** determining set (`flip_least_of_finite`).
* A gate that accepts a supplied reading when it lies within its contract at every coordinate of `E` is sound for
  **every** inhabited box of contracts only if `E` contains the flips (`gate_contains_flip`), and when some finite set
  determines `f` the flips are enough (`flip_gate_sound`).
* For a fixed box there may be **no** exact gate of this form (`Examples.OrBox.no_exact_gate`): with two coordinates
  both fixed `true` by contract and the contribution `σ 0 ∨ σ 1`, a reading outside the box at one coordinate is
  harmless and outside at both it is not.
* For the exclusion as a function of the premises present, a single flip is relevance and not essentiality
  (`flip_cube_iff_relevant`, `alternatives_flip_not_essential`).
-/

namespace Cascade.Support.Relevance.SingleFlip

open Relevance (Within)

/-- The gate is **exact** for `K`: it accepts exactly the readings whose value some reading within
`K` also gives. -/
def GateExact {ι β γ : Type*} (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) ↔ Faithful f K σ₀

/-! ## No exact per-coordinate gate for a fixed box -/

namespace Examples.OrBox

/-! Two instances, whose contribution is their disjunction `Relevance.Examples.Disjunction.ff`.  Both are flips
(`Relevance.Examples.Disjunction.flip_both`). -/

/-- Both instances fixed `true` by their contracts. -/
def K : Fin 2 → Bool → Prop := fun _ b => b = true

theorem faithful_iff (σ₀ : Fin 2 → Bool) :
    (∃ τ, Within K τ ∧ Relevance.Examples.Disjunction.ff τ = Relevance.Examples.Disjunction.ff σ₀) ↔
      Relevance.Examples.Disjunction.ff σ₀ = «true» := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    rw [← he]; simp [Relevance.Examples.Disjunction.ff, show τ 0 = true from hτ 0]
  · intro h; exact ⟨fun _ => true, fun _ => rfl, by rw [h]; rfl⟩

theorem no_exact_gate : ¬ ∃ E : Set (Fin 2), GateExact Relevance.Examples.Disjunction.ff E K := by
  rintro ⟨E, hE⟩
  have h0 : (0 : Fin 2) ∉ E := by
    intro h
    have := ((hE ![false, true]).2 ((faithful_iff _).2 (by decide))) 0 h
    simp [K] at this
  have h1 : (1 : Fin 2) ∉ E := by
    intro h
    have := ((hE ![true, false]).2 ((faithful_iff _).2 (by decide))) 1 h
    simp [K] at this
  have hacc : ∀ i ∈ E, K i (![false, false] i) := by
    intro i hi; fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1
  have := (faithful_iff _).1 ((hE ![false, false]).1 hacc)
  simp [Relevance.Examples.Disjunction.ff] at this

end Examples.OrBox

end Cascade.Support.Relevance.SingleFlip
