import CascadeMemory.Organization.Perspectives.JointPlacement
import Cascade.Answer.Field

/-!
# Whether a named bearer exists, on two exclusive rows

Two bearers share one place, and each row places exactly one of them.  If existence may vary with the row, whether a
given bearer exists is open; if every named bearer is required to exist, it does.
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.JointPlacement

open Cascade.Answer

theorem existence_open_or_required (i : Bool) :
    Field.Underdetermined {alive : Bool → Bool | ∃ p ∈ exclusiveRows, compatible alive p} (· i) ∧
      Field.Determined {alive : Bool → Bool | (∀ b, alive b = true) ∧ ∃ p ∈ exclusiveRows, compatible alive p}
        (· i) true := by
  have all : ∃ p ∈ exclusiveRows, compatible (fun _ => true) p := ⟨_, ⟨true, rfl⟩, fun _ h => by cases h⟩
  refine ⟨⟨fun _ => true, all, fun b => b != i, ⟨_, ⟨!i, rfl⟩, fun b hb => ?_⟩, by simp⟩,
    ⟨⟨_, fun _ => rfl, all⟩, fun _ h => h.1 i⟩⟩
  cases b <;> cases i <;> simp_all

end Cascade.Organization.Perspectives.JointPlacement
