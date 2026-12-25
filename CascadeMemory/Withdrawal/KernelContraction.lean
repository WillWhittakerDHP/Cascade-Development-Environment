import CascadeMemory.Withdrawal.Core
import Mathlib.Data.Set.Lattice.Order

/-!
# Withdrawing by a choice from the grounds

To leave an upward-closed family `U`, a stock `C` can give up some elements of the grounds, at least one from each
nonempty ground.  Let there be several families `U φ`, one for each demand `φ`, and let the choice depend only on the
grounds.  On complete stocks the operations `φ ↦ D φ` that arise are those with four properties
(`kernel_contraction_iff`):

* inclusion: `D φ ⊆ C`;
* success: `D φ ∉ U φ`, unless `∅ ∈ U φ`;
* core-retainment: each `p` given up makes a difference somewhere, `insert p B ∈ U φ` for some `B ⊆ C` with `B ∉ U φ`;
* uniformity: demands met by the same parts of `C` leave the same.

Such a choice can leave a part of `C` that is no intersection of maximal parts outside `U`
(`exists_incision_not_partial_meet`).

When `U φ` consists of the sets of sentences that imply `φ`, the grounds are the `φ`-kernels, the choice is an incision
function and the operations are the kernel contractions of the belief base `C`; completeness holds by compactness
(`minComplete_of_compact`).  In this case `kernel_contraction_iff` is the characterization of Hansson, *Kernel
contraction* (SRC-0105), as reported by Booth, Meyer, Varzinczak and Wassermann (SRC-0326, arXiv 1401.3902, Definitions
16–18 and Theorem 5, p. 40).  `exists_incision_not_partial_meet` is Example 3 on the same page, credited there to
Hansson's textbook of 1999 and not to *Kernel contraction*: the elements `0`, `1`, `2` stand for `p`, `p ∨ q` and
`p ↔ q`, and the demand is `p ∧ q`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

variable {α : Type}

theorem kernel_contraction_iff {Φ : Type*} {U : Φ → Set (Set α)} (hU : ∀ φ, IsUpperSet (U φ)) {C : Set α}
    (hc : ∀ φ, MinComplete (U φ) C) (D : Φ → Set α) :
    (∃ σ : Set (Set α) → Set α, ∀ φ, σ (Grounds (U φ) C) ⊆ ⋃₀ Grounds (U φ) C ∧
        (∀ S ∈ Grounds (U φ) C, S.Nonempty → (S ∩ σ (Grounds (U φ) C)).Nonempty) ∧ D φ = C \ σ (Grounds (U φ) C)) ↔
      (∀ φ, D φ ⊆ C ∧ (∅ ∉ U φ → D φ ∉ U φ) ∧ ∀ p ∈ C \ D φ, ∃ B ⊆ C, B ∉ U φ ∧ insert p B ∈ U φ) ∧
        ∀ φ ψ, (∀ B ⊆ C, B ∈ U φ ↔ B ∈ U ψ) → D φ = D ψ := by
  have hg (φ ψ : Φ) : (∀ B ⊆ C, B ∈ U φ ↔ B ∈ U ψ) ↔ Grounds (U φ) C = Grounds (U ψ) C := by
    rw [← future_iff_grounds_eq (hU φ) (hU ψ) (hc φ) (hc ψ)]
    exact ⟨fun h E => h _ Set.inter_subset_left, fun h B hB => by simpa [Set.inter_eq_right.2 hB] using h B⟩
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨fun φ => ?_, fun φ ψ e => by rw [(h φ).2.2, (h ψ).2.2, (hg φ ψ).1 e]⟩
    obtain ⟨hσ, hh, hD⟩ := h φ
    rw [hD]
    refine ⟨Set.sdiff_subset, fun h0 => (dies_iff (hU φ) (hc φ) _).2 fun S hS => hh S hS ?_, fun p hp => ?_⟩
    · exact Set.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ hS.2.1)
    · obtain ⟨S, hS, hpS⟩ := hσ (by_contra fun h => hp.2 ⟨hp.1, h⟩ : p ∈ σ (Grounds (U φ) C))
      obtain ⟨B, h1, -, h3, h4⟩ := (mem_ground_iff_insert (hU φ) (hc φ)).1 ⟨S, hS, hpS⟩
      exact ⟨B, (Set.subset_insert p B).trans h1, h4, h3⟩
  · rintro ⟨h, hu⟩
    refine ⟨fun G => {p | ∃ φ, Grounds (U φ) C = G ∧ p ∈ C \ D φ}, fun φ => ?_⟩
    have e : {p | ∃ ψ, Grounds (U ψ) C = Grounds (U φ) C ∧ p ∈ C \ D ψ} = C \ D φ := Set.ext fun p =>
      ⟨fun ⟨ψ, e, hp⟩ => hu ψ φ ((hg ψ φ).2 e) ▸ hp, fun hp => ⟨φ, rfl, hp⟩⟩
    obtain ⟨hD, hs, hr⟩ := h φ
    have hCD := Set.sdiff_sdiff_cancel_left hD
    simp only [e]
    refine ⟨fun p hp => ?_, fun S hS hne => ?_, hCD.symm⟩
    · obtain ⟨B, h1, h2, h3⟩ := hr p hp
      exact (mem_ground_iff_insert (hU φ) (hc φ)).2
        ⟨B, Set.insert_subset hp.1 h1, fun h => h2 (by rwa [Set.insert_eq_of_mem h] at h3), h3, h2⟩
    · exact (dies_iff (hU φ) (hc φ) _).1 (hCD.symm ▸ hs fun h => hS.2.2 ∅ (Set.empty_ssubset.2 hne) h) S hS

theorem exists_incision_not_partial_meet : ∃ (U : Set (Set (Fin 3))) (Y : Set (Fin 3)), IsUpperSet U ∧
    Y ⊆ ⋃₀ Grounds U Set.univ ∧ (∀ S ∈ Grounds U Set.univ, (S ∩ Y).Nonempty) ∧
      ¬ ∃ F ⊆ {M | Maximal (· ∉ U) M}, Set.univ \ Y = ⋂₀ F := by
  refine ⟨{S | 2 ∈ S ∧ (0 ∈ S ∨ 1 ∈ S)}, {1, 2}, fun S T h hS => ⟨h hS.1, hS.2.imp (@h 0) (@h 1)⟩, fun x hx =>
    ⟨{1, 2}, ⟨Set.subset_univ _, ⟨by simp, .inr (by simp)⟩, fun T hT hU => hT.2 ?_⟩, hx⟩,
    fun S hS => ⟨2, hS.2.1.1, by simp⟩, ?_⟩
  · have h1 : (1 : Fin 3) ∈ T := hU.2.resolve_left fun h => by simpa using hT.1 h
    rintro y (rfl | rfl)
    exacts [h1, hU.1]
  · rintro ⟨F, hF, h⟩
    have h0 : ∀ M ∈ F, (0 : Fin 3) ∈ M := Set.mem_sInter.1 (h ▸ by simp)
    -- a maximal part that contains `0` misses `2`, so it contains `1`
    have h1 : (1 : Fin 3) ∈ ⋂₀ F := fun M hM => by
      have hm := hF hM
      have h2 : (2 : Fin 3) ∉ M := fun h2 => hm.1 ⟨h2, .inl (h0 M hM)⟩
      refine hm.2 (y := insert 1 M) (fun hU => h2 ?_) (Set.subset_insert _ _) (.inl rfl)
      exact (Set.mem_insert_iff.1 hU.1).resolve_left (by decide)
    rw [← h] at h1
    simp at h1

end Cascade.Withdrawal
