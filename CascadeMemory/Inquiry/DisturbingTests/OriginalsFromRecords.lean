import CascadeMemory.Inquiry.DisturbingTests.DatedGrounds

/-!
# What a record says of originals that are not states

Tests are performed on something that starts in a state `x`, and `K` relates originals `f` to starting states. The
tests leave the originals related by `K` to some starting state that gives the readings (`mem_run_iff`), so they
settle a function of the original exactly when it is constant on these (`original_target_determined_iff`). The relation
left by the tests can forget the starting state (`starting_state_needed`).

With states as originals, the record and the current state together give the original exactly when the composite effect
is one-to-one on the originals that give the readings (`original_of_current_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.DisturbingSteps

open AdaptivePlans (after)
open scoped SetRel

variable {F E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

theorem original_target_determined_iff (es : List (E × Y)) (K : SetRel F X) (g : F → Z) :
    Determined (run r T es K) (before g) ↔
    ∀ f x f' x', (f, x) ∈ K → (f', x') ∈ K → reads r T (es.map Prod.fst) x = es.map Prod.snd →
      reads r T (es.map Prod.fst) x' = es.map Prod.snd → g f = g f' := by
  simp only [Determined, before, mem_run_iff]
  refine ⟨fun h f x f' x' hx hx' hr hr' => h (f, after T (es.map Prod.fst) x) ⟨(f, x), hx, rfl, hr, rfl⟩
    (f', after T (es.map Prod.fst) x') ⟨(f', x'), hx', rfl, hr', rfl⟩, ?_⟩
  rintro h ⟨f, _⟩ ⟨⟨_, x⟩, hx, rfl, hr, _⟩ ⟨f', _⟩ ⟨⟨_, x'⟩, hx', rfl, hr', _⟩
  exact h _ x _ x' hx hx' hr hr'

theorem starting_state_needed : ¬ ∃ φ : Set (Unit × Bool) → Bool,
    ∀ x, φ (GroundStep.step (fun _ => false) (fun _ => false) false {((), x)}) = x := by
  rintro ⟨φ, h⟩
  have := (h true).symm.trans ((congrArg φ (by ext; simp [GroundStep.step])).trans (h false))
  contradiction

theorem original_of_current_iff (es : List (E × Y)) :
    (∀ p ∈ run r T es diag, ∀ q ∈ run r T es diag, p.2 = q.2 → p.1 = q.1) ↔
      Set.InjOn (after T (es.map Prod.fst)) {x | reads r T (es.map Prod.fst) x = es.map Prod.snd} := by
  simp only [Prod.forall, mem_run_diag_iff]
  exact ⟨fun h a ha b hb => h a _ ⟨ha, rfl⟩ b _ ⟨hb, rfl⟩,
    fun h a _ ⟨ha, hx⟩ b _ ⟨hb, hy⟩ e => h ha hb (hx.symm.trans (e.trans hy))⟩

end Cascade.Inquiry.DisturbingTests.DisturbingSteps
