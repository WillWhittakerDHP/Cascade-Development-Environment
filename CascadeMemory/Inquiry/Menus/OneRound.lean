import CascadeMemory.Inquiry.Menus.IteratedMenus
import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Iterated menus with one round

When every commitment ends the use of the part, an alternating simulation of menu commitments is the
preservation of all menus: each procedure of the first part is dominated by one of the second.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Iterated

open Preservation

variable {P R Q : Type}

/-- One round: a procedure `p` guarantees `S p`, and no condition is left from which to go on. -/
def oneRound (S : P → Set Q) : Commitments Unit Unit Q := fun _ _ T N => (∃ p, T = S p) ∧ N = ∅

theorem exists_isSim_oneRound_iff (SC : P → Set Q) (SD : R → Set Q) :
    (∃ T, IsSim (oneRound SC) (oneRound SD) T ∧ T () ()) ↔ Preserves Set.univ SC SD := by
  rw [preserves_univ_iff]
  constructor
  · rintro ⟨T, hT, h⟩ p
    obtain ⟨_, _, ⟨⟨r, rfl⟩, -⟩, hr, -⟩ := hT () () h () _ _ ⟨⟨p, rfl⟩, rfl⟩
    exact ⟨r, hr⟩
  · refine fun h => ⟨fun _ _ => True, ?_, trivial⟩
    rintro _ _ _ _ _ _ ⟨⟨p, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := h p
    exact ⟨_, _, ⟨⟨r, rfl⟩, rfl⟩, hr, fun _ h => h.elim⟩

end Cascade.Inquiry.Menus.Iterated
