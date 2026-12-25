import CascadeMemory.DutyAssignment.Designation.Advance

/-!
# A located duty for a bearer

When the other duties do not already guarantee the service, a located duty (`IsLocated`) exists exactly when no failure
under them shares both its information and the bearer's facts with a history to be cleared (`exists_isLocated_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Designation

variable {H V I : Type*}

/-- `δ` gives the bearer a located duty.  `L` holds the histories meeting the other duties, `G` the service and `G₀`
the successes to be cleared.  The duty is a rule on the bearer's facts `p`, chosen from the information `info` at
designation time; it can fail while the other duties hold; and with them it is sound for `G` and clears `G₀`. That `p`
is the bearer's own is supplied, not part of the condition. -/
def IsLocated (L G G₀ : Set H) (p : H → V) (info : H → I) (δ : I → Set V) : Prop :=
  (∃ h ∈ L, p h ∉ δ (info h)) ∧ Sufficient info (p ⁻¹' ·) L G δ ∧ Clears info (p ⁻¹' ·) L G₀ δ

theorem exists_isLocated_iff {L G : Set H} (hL : ¬ L ⊆ G) (G₀ : Set H) (p : H → V) (info : H → I) :
    (∃ δ, IsLocated L G G₀ p info δ) ↔ ∀ h ∈ L \ G, ∀ g ∈ L ∩ G₀, info h = info g → p h ≠ p g := by
  constructor
  · rintro ⟨δ, -, hs, hc⟩ h hh g hg hi hp
    exact hh.2 (hs h hh.1 (by simpa [hi, hp] using hc g hg))
  · intro H
    obtain ⟨h, hhL, hhG⟩ := Set.not_subset.1 hL
    have hs : Sufficient info (p ⁻¹' ·) L G fun i => {v | ∃ g ∈ L ∩ G₀, info g = i ∧ p g = v} := by
      rintro h hh ⟨g, hg, hi, hp⟩
      exact by_contra fun hG => H h ⟨hh, hG⟩ g hg hi.symm hp.symm
    exact ⟨_, ⟨h, hhL, fun hd => hhG (hs h hhL hd)⟩, hs, fun g hg => ⟨g, hg, rfl, rfl⟩⟩

end Cascade.DutyAssignment.Designation
