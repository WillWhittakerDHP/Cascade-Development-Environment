import CascadeMemory.FutureTests.Calculus.Saturation
import CascadeMemory.Withdrawal.Partners.BoundaryEdits
import CascadeMemory.Family.Fibres.FibreFamily

/-!
# Admissions as letters of the test calculus

When the letters are the admissions of the grounds in `𝒜`, the tests pulled back along all words
are the tests intersected with finitely many of these grounds (`tests_admit`, `mem_tests_admit_iff`).  With the fibres
of a reading as tests, agreement on them is agreement of the joint-satisfiability records (`same_admit_fibres_iff`).  On
the lawful pairs of a past in `A₀` and a present, admitting a ground about the past pulls every fibre of the present
reading back to a union of fibres exactly when the ground is constant on the lawful predecessors in `A₀` of each reading
(`covered_admit_fibres_iff`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

open Withdrawal.Partners (Close mem_close_iff meetAll)
open Family.Fibres (fibres)
open Histories.Records (D P)

variable {X Y Z : Type*}

/-- Admitting `G`: the partial identity on `G`. -/
def Admit (G : Set X) : X → X → Prop := fun x y => x ∈ G ∧ y = x

theorem pull_admit (T : Set X) (w : List (Set X)) : pull Admit T w = T ∩ meetAll w := by
  induction w with
  | nil => simp [pull, meetAll]
  | cons A w ih =>
    ext x
    simp [pull, pre, Admit, ih, meetAll]
    tauto

theorem tests_admit (𝒯 𝒜 : Set (Set X)) : Tests Admit 𝒯 {w | ∀ A ∈ w, A ∈ 𝒜} = Close 𝒯 𝒜 := by
  ext S
  simp only [mem_close_iff, Tests, pull_admit, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, T, hT, h⟩ => ⟨T, hT, w, hw, h⟩, fun ⟨T, hT, w, hw, h⟩ => ⟨w, hw, T, hT, h⟩⟩

theorem mem_tests_admit_iff (𝒯 𝒜 : Set (Set X)) (S : Set X) :
    S ∈ Tests Admit 𝒯 {w | ∀ A ∈ w, A ∈ 𝒜} ↔ ∃ T ∈ 𝒯, ∃ F : Finset (Set X), ↑F ⊆ 𝒜 ∧ S = T ∩ ⋂₀ ↑F := by
  classical
  rw [tests_admit, mem_close_iff]
  refine exists_congr fun T => and_congr_right fun _ => ⟨fun ⟨w, hw, h⟩ => ⟨w.toFinset, ?_, ?_⟩,
    fun ⟨F, hF, h⟩ => ⟨F.toList, ?_, ?_⟩⟩
  · simpa [Set.subset_def] using hw
  · simpa [Set.ext_iff, meetAll] using h
  · simpa [Set.subset_def] using hF
  · simpa [Set.ext_iff, meetAll] using h

theorem same_admit_fibres_iff (v : X → Y) (Ψ : Set (Set X)) (H H' : Set X) :
    Same (Tests Admit (fibres v) {w | ∀ ψ ∈ w, ψ ∈ Ψ}) H H' ↔ D v Ψ H = D v Ψ H' := by
  have key (H : Set X) (y : Y) (F : Finset (Set X)) (hF : ↑F ⊆ Ψ) : F ∈ D v Ψ H y ↔ Hit H (v ⁻¹' {y} ∩ ⋂₀ ↑F) := by
    simp [D, Hit, hF]
  constructor
  · intro h
    ext y F
    by_cases hF : ↑F ⊆ Ψ
    · rw [key H y F hF, key H' y F hF]
      exact h _ ((mem_tests_admit_iff _ _ _).2 ⟨_, ⟨y, rfl⟩, F, hF, rfl⟩)
    · exact ⟨fun h => absurd h.1 hF, fun h => absurd h.1 hF⟩
  · intro h S hS
    obtain ⟨_, ⟨y, rfl⟩, F, hF, rfl⟩ := (mem_tests_admit_iff _ _ _).1 hS
    rw [← key H y F hF, ← key H' y F hF, h]

theorem covered_admit_fibres_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    let S := fibres fun p : {p : X × Z // p.1 ∈ A₀ ∧ τ p.1 p.2} => v p.1.2
    (∀ T ∈ S, Covered S (pre Admit {p | (p : X × Z).1 ∈ ψ} T)) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  intro S
  constructor
  · intro h
    have key : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, x₁ ∈ ψ → x₂ ∈ ψ := by
      rintro y x₁ ⟨h₁, z₁, t₁, e₁⟩ x₂ ⟨h₂, z₂, t₂, e₂⟩ hψ
      obtain ⟨_, ⟨y', rfl⟩, hy, hs⟩ := h _ ⟨y, rfl⟩ ⟨(x₁, z₁), h₁, t₁⟩ ⟨_, e₁, hψ, rfl⟩
      obtain ⟨_, _, hψ', _⟩ := hs (show v z₂ = y' from e₂.trans (e₁.symm.trans hy) : ⟨(x₂, z₂), h₂, t₂⟩ ∈ _)
      exact hψ'
    exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ h₁ x₂ h₂, key y x₂ h₂ x₁ h₁⟩
  · rintro h _ ⟨y, rfl⟩ _ ⟨p, hy, hψ, rfl⟩
    refine ⟨_, ⟨y, rfl⟩, hy, fun q hq => ⟨q, hq, ?_, rfl⟩⟩
    exact (h y p.1.1 ⟨p.2.1, _, p.2.2, hy⟩ q.1.1 ⟨q.2.1, _, q.2.2, hq⟩).1 hψ

end Cascade.FutureTests.Calculus
