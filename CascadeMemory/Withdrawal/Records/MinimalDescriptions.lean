import CascadeMemory.Answer.Readings.PoolingForms
import CascadeMemory.Family.Expansion.ExactCompletions

/-!
# When the minimal retained descriptions are not unique

An identification `ι` is kept together with a retained description, here a setoid: larger setoids retain less.  A
description supports the answer `L` when `L` can still be corrected from the two, that is, when its meet with the
kernel of `ι` lies below the kernel of `L` (`supports_iff_inf_le`).  So every supporting description coarsens to a
minimal one (`Cascade.Family.Expansion.Refinement.exists_coarsest_completion`), and a least one exists exactly where
`ι` merges nothing on which `L` differs or merges everything
(`Cascade.Answer.Readings.Pooling.Located.exists_coarsest_iff`).  In every other case, and only there, two minimal
descriptions exist neither of which refines the other (`exists_incomparable_minimal`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Records.Correction

open Cascade.Observation (Resolves)
open Answer.Readings.Pooling.Located (exists_coarsest_iff)
open Family.Expansion.Refinement (exists_coarsest_completion resolves_pair_iff_kernel)

variable {S T Y : Type}

/-- What `ι` keeps and the class under `s` together determine `L`. -/
def Supports (ι : S → T) (L : S → Y) (s : Setoid S) : Prop :=
  Resolves Set.univ (fun σ => (ι σ, Quotient.mk s σ)) L

theorem supports_iff {ι : S → T} {L : S → Y} {s : Setoid S} :
    Supports ι L s ↔ ∀ x y, ι x = ι y → s x y → L x = L y := by
  simp [Supports, resolves_pair_iff_kernel, Quotient.eq]

theorem supports_iff_inf_le {ι : S → T} {L : S → Y} {s : Setoid S} :
    Supports ι L s ↔ s ⊓ Setoid.ker ι ≤ Setoid.ker L :=
  supports_iff.trans ⟨fun h x y e => h x y e.2 e.1, fun h _ _ a b => h ⟨b, a⟩⟩

theorem exists_incomparable_minimal {ι : S → T} {L : S → Y} :
    (∃ s₁ s₂, Maximal (Supports ι L) s₁ ∧ Maximal (Supports ι L) s₂ ∧ ¬ s₁ ≤ s₂ ∧ ¬ s₂ ≤ s₁) ↔
      ¬ Resolves Set.univ ι L ∧ ¬ ∀ x y, ι x = ι y := by
  rw [← not_or]
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h, -⟩ (hr | hc)
    · exact h (le_top.trans (h₂.2 (supports_iff.2 fun x y e _ => hr x trivial y trivial e) le_top))
    · have le {s} (hs : Supports ι L s) : s ≤ Setoid.ker L := fun x y => supports_iff.1 hs x y (hc x y)
      exact h ((le h₁.1).trans (h₂.2 (supports_iff.2 fun _ _ _ e => e) (le h₂.1)))
  · intro h
    have coarsen {s} (hs : Supports ι L s) : ∃ t, s ≤ t ∧ Maximal (Supports ι L) t := by
      simpa only [← supports_iff_inf_le] using exists_coarsest_completion (supports_iff_inf_le.1 hs)
    obtain ⟨s₁, -, h₁⟩ := coarsen (supports_iff.2 fun x y _ e => congrArg L e : Supports ι L ⊥)
    obtain ⟨t, ht, hn⟩ : ∃ t, Supports ι L t ∧ ¬ t ≤ s₁ := by
      by_contra! hall
      have := (exists_coarsest_iff Set.univ ι L).1 ⟨_, Quotient.mk s₁, h₁.1, fun D r hr x _ y _ e =>
        Quotient.sound (hall (Setoid.ker r) (supports_iff.2 fun a b hι hs =>
          hr a trivial b trivial (Prod.ext hι hs)) e)⟩
      exact h (by simpa only [Set.mem_univ, true_imp_iff] using this)
    obtain ⟨s₂, le, h₂⟩ := coarsen ht
    have h₂₁ : ¬ s₂ ≤ s₁ := fun hle => hn (le.trans hle)
    exact ⟨s₁, s₂, h₁, h₂, fun hle => h₂₁ (h₁.2 h₂.1 hle), h₂₁⟩

end Cascade.Withdrawal.Records.Correction
