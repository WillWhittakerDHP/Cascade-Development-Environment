import CascadeMemory.Inquiry.DisturbingTests.NeverLostGoals
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions

/-!
# One infinite sequence of tests for countably many states

On a finite family that the tests do not leave, for a downward-closed issue that they preserve, a strategy for each
state gives one list that settles the present for all (`settlesPresent_tfae`).  On a countable family it gives one
infinite sequence of tests, along which the issue is settled for each state from some stage on
(`exists_course_iff`).  The stage depends on the state.  A list for all states need not exist, though a strategy for
all states does (`IndexThenTest.present_adaptive_not_fixed`).

Countability cannot be dropped, even for tests that change nothing: on an uncountable set each state `x` is identified
by the test "is it `x`?", and a sequence contains only countably many of these tests.  No policy that chooses its tests
by the readings so far does better (`Settling.Policies.Closure.not_settlesEventually_of_uncountable`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

open _root_.Inquiry.Resolution (Issue)

variable {X E Y : Type} {M : Model X E Y} {F : Set X} {I : Issue X}

theorem exists_course_iff [Nonempty E] (hF : F.Countable) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I) :
    (∀ x ∈ F, ∃ t, M.presentCell F t x ∈ I) ↔
      ∃ s : ℕ → E, ∀ x ∈ F, ∃ k, ∀ m ≥ k, M.presentCell F (preset (List.ofFn fun i : Fin m => s i)) x ∈ I := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ x hx => (hs x hx).elim fun k hk => ⟨_, hk k le_rfl⟩⟩
  have mem (w : List E) : ∀ x ∈ F, M.final w x ∈ F := by
    induction w with
    | nil => exact fun _ h => h
    | cons e w ih => exact fun x hx => ih _ (hcl e x hx)
  refine exists_course_of_never_lost (good := fun w x => M.presentCell F (preset w) x ∈ I)
    (fun w v x h => hI _ _ ?_ (hp.after v _ h)) hF fun w x hx => ?_
  · rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
    refine ⟨_, ⟨x', ⟨hx', (M.run_append_eq_iff.1 hr).1⟩, rfl⟩, ?_⟩
    simp only [asks_preset, final_append]
    rfl
  · obtain ⟨t, ht⟩ := h _ (mem w x hx)
    refine ⟨M.asks t (M.final w x), hI _ _ ?_ ht⟩
    rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
    have hr' := M.run_eq_of_run_asks (M.run_append_eq_iff.1 hr).2
    exact ⟨_, ⟨mem w x' hx', hr'⟩, by simp only [asks_preset, final_append, M.asks_eq_of_run_eq hr']⟩

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
