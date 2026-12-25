import CascadeMemory.Settling.Strategies.Settleability
import Mathlib.Data.ENat.Lattice

/-!
# Settling depth

The least number of readings within which a family can be settled.  It depends on the demand only through the sets of
cases that have a common acceptable response (`depth_congr`), and settleability passes to a demand for which every such
set still has one (`settleable_of_mentionSome_subset`).  When `A` is finite and some response exists, the depth is `⊤`
iff some nonempty part of `Γ` without a common response is not split by `A` (`settleable_iff_no_obstruction`).  Finite
access is needed: with infinitely many tests the depth can be `⊤` with no such part (`Limits.InfiniteFamily.never`,
`Limits.InfiniteFamily.no_obstruction`).
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X Y Y' ι O : Type} {R : X → Y → Prop} {R' : X → Y' → Prop} {t : ι → X → O} {A : Set ι} {Γ Γ' : Set X}

/-- The least allowance within which `Γ` is settleable with tests from `A`, and `⊤` if there is none.  Readings
are counted along the longest branch. -/
noncomputable def depth (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Settleable R t A n Γ), (n : ℕ∞)

theorem depth_le_iff {n : ℕ} : depth R t A Γ ≤ n ↔ Settleable R t A n Γ := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have : ((n + 1 : ℕ) : ℕ∞) ≤ depth R t A Γ := le_iInf₂ fun m hm => by
    by_contra! hlt
    exact hn (settleable_mono R t subset_rfl (Nat.lt_succ_iff.1 (by exact_mod_cast hlt)) subset_rfl hm)
  exact absurd (this.trans h) (by exact_mod_cast n.lt_succ_self.not_ge)

theorem depth_eq_top_iff : depth R t A Γ = ⊤ ↔ ∀ n, ¬ Settleable R t A n Γ := by
  simp [depth, iInf_eq_top]

theorem depth_lt_depth_iff {A' : Set ι} :
    depth R t A' Γ' < depth R t A Γ ↔ ∃ n, Settleable R t A' n Γ' ∧ ¬ Settleable R t A n Γ := by
  simp only [← depth_le_iff, not_le]
  refine ⟨fun h => ?_, fun ⟨n, h, h'⟩ => h.trans_lt h'⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne_top
  exact ⟨n, hn.ge, hn ▸ h⟩

theorem settleable_of_mentionSome_subset (h : mentionSome R ⊆ mentionSome R') {n : ℕ} {Γ : Set X} :
    Settleable R t A n Γ → Settleable R' t A n Γ := fun hs => by
  simpa using settleable_add (n := 0) hs fun y => (settleable_zero_iff ..).2 (h ⟨y, fun _ hx => hx.2⟩)

theorem settleable_congr (h : mentionSome R = mentionSome R') (n : ℕ) (Γ : Set X) :
    Settleable R t A n Γ ↔ Settleable R' t A n Γ :=
  ⟨settleable_of_mentionSome_subset h.subset, settleable_of_mentionSome_subset h.superset⟩

theorem depth_congr (h : mentionSome R = mentionSome R') : depth R t A Γ = depth R' t A Γ := by
  simp only [depth, settleable_congr h]

end Cascade.Settling
