import CascadeMemory.Organization.Perspectives.JointPlacement

/-!
# One readout does not show coverage of complete rows

By `effective_image_iff_erase_closed` the erased rows are the compatible admitted rows exactly when the family is
closed under erasure, and then every readout has the same field on both.  Equality for a single readout is weaker.
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.JointPlacement

theorem one_readout_insufficient : ∃ (alive : Bool → Bool) (q : (Bool → Option Unit) → Option Unit),
    q '' (erase alive '' exclusiveRows) = q '' {p | p ∈ exclusiveRows ∧ compatible alive p} ∧
      ¬ ∀ p ∈ exclusiveRows, erase alive p ∈ exclusiveRows := by
  refine ⟨id, (· false), ?_, fun h => ?_⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨p, -, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨true, rfl⟩, by simp [compatible]⟩, by simp [erase]⟩
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, by simp [erase, hc false rfl]⟩
  · obtain ⟨k, hk⟩ := h _ ⟨false, rfl⟩
    have := congrFun hk k
    cases k <;> simp [erase] at this

end Cascade.Organization.Perspectives.JointPlacement
