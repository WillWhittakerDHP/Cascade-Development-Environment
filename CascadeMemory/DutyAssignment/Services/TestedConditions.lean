import Cascade.Answer.Field

/-!
# Success under the tested conditions

Success under the tested conditions leaves success under every condition open iff some condition is untested
(`success_everywhere_open_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services

theorem success_everywhere_open_iff {C : Type} (T : Set C) :
    Answer.Field.Underdetermined {f : C → Bool | ∀ c ∈ T, f c = true} (fun f => ∀ c, f c = true) ↔ ∃ c, c ∉ T := by
  classical
  constructor
  · rintro ⟨f, hf, g, hg, h⟩
    by_contra! hT
    exact h (propext ⟨fun _ c => hg c (hT c), fun _ c => hf c (hT c)⟩)
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => true, fun _ _ => rfl, fun b => decide (b ∈ T), fun b hb => by simpa using hb, fun h => ?_⟩
    simpa [hc] using cast h (fun _ => rfl) c

end Cascade.DutyAssignment.Services
