import Organization.Laws

/-!
# Pointwise laws as organizations of possibilities

A law is pointwise iff, for one set of allowed signatures, it says that every bearer lies in some cell of the
organization of possibilities `AllowOrg` (`pointwise_iff_occupied_cells`).  `AllowOrg` drops a bearer whose signature is
not allowed (`allow_disallowed_nowhere`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Laws.OccupiedCells
open _root_.Organization.Laws _root_.Organization.Perspectives Cascade.PriorArt.Harel

theorem pointwise_iff_occupied_cells {β P C : Type} (L : _root_.Organization.Laws.Law β P C) :
    Pointwise L ↔ ∃ allow : Set (P → Set C), ∀ c, L c ↔
      ∀ b, ∃ s : ASig allow, SetMeans (AllowOrg allow) (allowModel c allow) (.cell s) (.atom b) := by
  have key (allow : Set (P → Set C)) (c : Classif β P C) (b : β) :
      (∃ s : ASig allow, SetMeans (AllowOrg allow) (allowModel c allow) (.cell s) (.atom b)) ↔
        sig (Cl := fun _ => C) c b ∈ allow := by
    constructor
    · rintro ⟨s, h⟩
      cases h with
      | atom _ hd => exact (hd : sig (Cl := fun _ => C) c b = s.1) ▸ s.2
      | union h => exact absurd rfl h
    · exact fun h => ⟨⟨_, h⟩, SetMeans.atom (rfl : (AllowOrg allow).σ _ = ∅) rfl⟩
  simp only [key]
  rfl

end Cascade.Organization.Laws.OccupiedCells
