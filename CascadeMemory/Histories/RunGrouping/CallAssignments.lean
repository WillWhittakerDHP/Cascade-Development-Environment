import Cascade.Answer.Field

/-!
# Assignments of runs to the calls they answer

An assignment sends each run to the call it answers, or to none.  If all that is required is that a run answers no call
that did not come before it, a run may answer any call before it, or none (`answered_call_field`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

theorem answered_call_field {C R T : Type} [LT T] (call : C → T) (run : R → T) (r : R) :
    Answer.Field {a : R → Option C | ∀ r c, a r = some c → call c < run r} (· r) =
      insert none (some '' {c | call c < run r}) := by
  classical
  ext o
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases h : a r with _ | c
    exacts [.inl h, .inr ⟨c, ha r c h, h.symm⟩]
  · intro ho
    refine ⟨Function.update (fun _ => none) r o, fun r' c h => ?_, by simp⟩
    obtain rfl | hr := eq_or_ne r' r
    · obtain rfl : o = some c := by simpa using h
      simpa using ho
    · simp [hr] at h

end Cascade.Histories.RunGrouping
