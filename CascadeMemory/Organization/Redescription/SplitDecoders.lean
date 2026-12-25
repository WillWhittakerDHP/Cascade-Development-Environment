import CascadeMemory.Organization.Incidence.AttainableImages
import CascadeMemory.Organization.Redescription.SplitCommutingTests
import Mathlib.Data.Fintype.Powerset

/-!
# Split-commuting tests and decoders

The tests of a profile that commute with every split are those decodable from the features present in a family of
profiles and from whether the family is nonempty (`commuting_iff_decodable`).  When only some splits are admitted, more
tests may commute with them (`commutes_with_nested`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.PointSplit.CommutingTests

open _root_.Organization.Incidence Cascade.Organization.Incidence.ExistentialSignatures

theorem commuting_iff_decodable {I : Type} [DecidableEq I] (T : Finset I → Prop) :
    Commuting T ↔ ∃ D : Set (Option I) → Prop, ∀ X : Set (Finset I), X.Finite → X.Nonempty →
      (D (exImg (fun u i => ∀ j ∈ i, j ∈ u) X) ↔ ∃ u ∈ X, T u) := by
  constructor
  · rw [split_iff_singletons]
    intro h
    obtain ⟨D, hD⟩ := (new_test_decodable_iff (fun u (i : Option I) => ∀ j ∈ i, j ∈ u) {u | T u}).2 fun u hu => by
      rcases (h u).1 hu with h0 | ⟨i, hi, ht⟩
      · exact ⟨none, by simp, fun v _ => (h v).2 (.inl h0)⟩
      · exact ⟨some i, by simpa using hi, fun v hv => (h v).2 (.inr ⟨i, by simpa using hv, ht⟩)⟩
    exact ⟨D, fun X _ _ => hD X⟩
  · rintro ⟨D, hD⟩
    refine (split_iff_binary T).2 fun u v => ?_
    have h1 := hD {u ∪ v} (by simp) (by simp)
    have h2 := hD {u, v} (by simp) (by simp)
    have e : exImg (fun u (i : Option I) => ∀ j ∈ i, j ∈ u) {u ∪ v} = exImg (fun u i => ∀ j ∈ i, j ∈ u) {u, v} := by
      ext (_ | i) <;> simp [exImg]
    rw [e, h2] at h1
    simpa using h1.symm

theorem commutes_with_nested : ∃ T : Finset Bool → Prop,
    (∀ u v, u ⊆ v ∨ v ⊆ u → (T (u ∪ v) ↔ T u ∨ T v)) ∧ ¬ Commuting T :=
  ⟨fun u => u = {true, false}, by decide, by rw [split_iff_binary]; decide⟩

end Cascade.Organization.Redescription.PointSplit.CommutingTests
