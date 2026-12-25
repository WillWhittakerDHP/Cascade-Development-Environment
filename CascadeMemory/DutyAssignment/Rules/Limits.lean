import CascadeMemory.DutyAssignment.Rules.TwoRoutes

/-!
# Limits of assigning a duty by the facts a bearer is judged on

* Two added bearers, neither of whose facts separates the successes from the failures, can jointly decide the service
  exactly (`two_bearers_repair`, the rectangle `{(1, 1)}`).
* Every service is decided by some `p`-rule iff `p` is injective (`descends_all_iff_injective`; for endpoint maps,
  `Organization.Occurrence.all_factor_iff_injective`).  Deciding one service does not need injectivity
  (`descends_not_injective`).
* In the two-route service, route A's duty "A delivers" is a rule on A's own bit, is not idle, and is sufficient; it
  fails to clear the success `01` (`routeA_meets_conditions`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Limits

open DutyAssignment

theorem two_bearers_repair :
    ¬ LawTransport.Descends Set.univ Prod.fst Examples.TwoComponents.Gtt ∧
      ¬ LawTransport.Descends Set.univ Prod.snd Examples.TwoComponents.Gtt ∧
      ∃ SA SB, JointlyExact Set.univ Examples.TwoComponents.Gtt Prod.fst Prod.snd SA SB := by
  refine ⟨fun h => ?_, fun h => ?_, Examples.TwoComponents.Gtt_separable⟩
  · have := ((LawTransport.descends_iff_fibre ..).1 h (true, true) trivial (true, false) trivial rfl).1 ⟨rfl, rfl⟩
    simp [Examples.TwoComponents.Gtt] at this
  · have := ((LawTransport.descends_iff_fibre ..).1 h (true, true) trivial (false, true) trivial rfl).1 ⟨rfl, rfl⟩
    simp [Examples.TwoComponents.Gtt] at this

theorem descends_all_iff_injective {H V : Type*} (p : H → V) :
    (∀ G : Set H, LawTransport.Descends Set.univ p G) ↔ Function.Injective p := by
  constructor
  · intro h x y hxy
    have := ((LawTransport.descends_iff_fibre ..).1 (h {z | z = x}) x trivial y trivial hxy).1 rfl
    exact this.symm
  · intro hp G
    exact LawTransport.descends_of_injective Set.univ hp G

theorem descends_not_injective :
    LawTransport.Descends Set.univ (fun _ : Bool => ()) (Set.univ : Set Bool) ∧
      ¬ Function.Injective (fun _ : Bool => ()) := by
  refine ⟨(LawTransport.descends_iff_fibre ..).2 fun _ _ _ _ _ => Iff.rfl, fun h => ?_⟩
  have := @h true false rfl
  simp at this

theorem routeA_meets_conditions :
    let DA : Set TwoRoutes.Hist := {h | h.1 = true}
    (∃ s : Set Bool, DA = {h | h.1 ∈ s}) ∧ (∃ h, h ∉ DA) ∧ (∀ h ∈ DA, h ∈ TwoRoutes.G) ∧
      ∃ h ∈ TwoRoutes.G, h ∉ DA := by
  intro DA
  refine ⟨⟨{true}, rfl⟩, ⟨(false, false), by simp [DA]⟩, fun h hh => Or.inl hh,
    ⟨(false, true), Or.inr rfl, by simp [DA]⟩⟩

end Cascade.DutyAssignment.Limits
