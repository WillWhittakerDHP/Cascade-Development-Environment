import Research.DutyAssignment.TwoRoutes

/-!
# Limits of the duty-assignment account axp6q42f (B056, critic-1)

* `two_bearers_repair` : two added bearers, *neither* of whose facts separates `L ∩ G` from
  `L \ G`, can jointly repair the organization exactly (the rectangle `{(1,1)}`).  So §1's
  "if none of the facts any candidate bearer could be judged on separates, adding a bearer cannot
  repair" holds for one added bearer at a time, not for several added together; for several the
  condition is the hull of §2 / je8trn4m, not separation by each.
* `separates_all_iff_injective`, `separates_not_injective` : "every property factors through `p`
  iff `p` is injective" is the statement quantified over all `G`; `exact_rule_exists_iff` is the
  per-`G` statement, which needs no injectivity.  (The release counterpart of the quantified form
  is `Organization.Occurrence.all_factor_iff_injective`, not `factors_iff`.)
* `renaming_meets_conditions` : for any `L ⊄ G`, the renamed whole `G`, judged on the fact
  `p := (· ∈ G)`, is a `p`-rule and is not idle on `L`; a constant designation is fixed in
  advance.  So §7's (i)–(iii) do not exclude renaming unless the bearer's "own facts" are fixed
  by something outside this vocabulary.
* `routeA_meets_conditions` : in the two-route case, route A's duty "A delivers" is a rule on A's
  own bit, is not idle, and is sufficient; it only fails to clear a success.  So §7's "in the
  two-route case none exists for any single route" needs a clearing (or exactness) condition that
  (i)–(iii) do not contain.
-/

set_option autoImplicit false

namespace CriticB056.DutyAssignment

open Duty

/-- Neither component's facts separate, yet two added bearers jointly decide the service exactly. -/
theorem two_bearers_repair :
    ¬ LawTransport.Descends Set.univ Prod.fst Example.Gtt ∧
      ¬ LawTransport.Descends Set.univ Prod.snd Example.Gtt ∧
      ∃ SA SB, JointlyExact Set.univ Example.Gtt Prod.fst Prod.snd SA SB := by
  refine ⟨fun h => ?_, fun h => ?_, Example.Gtt_separable⟩
  · have := (exact_rule_exists_iff _ _ _).1 h (true, true) trivial (true, false) trivial rfl ⟨rfl, rfl⟩
    simp [Example.Gtt] at this
  · have := (exact_rule_exists_iff _ _ _).1 h (true, true) trivial (false, true) trivial rfl ⟨rfl, rfl⟩
    simp [Example.Gtt] at this

/-- Every target is decided by some `p`-rule (relative to `univ`) iff `p` is injective. -/
theorem separates_all_iff_injective {H V : Type*} (p : H → V) :
    (∀ G : Set H, LawTransport.Descends Set.univ p G) ↔ Function.Injective p := by
  constructor
  · intro h x y hxy
    have := (exact_rule_exists_iff _ _ _).1 (h {z | z = x}) x trivial y trivial hxy rfl
    exact this.symm
  · intro hp G
    exact LawTransport.descends_of_injective Set.univ hp G

/-- A single target can be decided by a non-injective record. -/
theorem separates_not_injective :
    LawTransport.Descends Set.univ (fun _ : Bool => ()) (Set.univ : Set Bool) ∧
      ¬ Function.Injective (fun _ : Bool => ()) := by
  refine ⟨(exact_rule_exists_iff _ _ _).2 fun _ _ _ _ _ _ => trivial, fun h => ?_⟩
  have := @h true false rfl
  simp at this

/-- The renamed whole meets (i) a rule on "its own facts" `p := (· ∈ G)`, and (iii) is not idle on
`L` whenever `L ⊄ G`. -/
theorem renaming_meets_conditions {H : Type*} (L G : Set H) (hLG : ∃ h ∈ L, h ∉ G) :
    (∃ A : Set Prop, G = (fun h => h ∈ G) ⁻¹' A) ∧ (∃ h ∈ L, h ∉ G) :=
  ⟨⟨{q | q}, rfl⟩, hLG⟩

/-- Route A's own duty "A delivers": a rule on A's bit, not idle, sufficient for the OR-service,
and it faults the success `01`. -/
theorem routeA_meets_conditions :
    let DA : Set TwoRoutes.Hist := {h | h.1 = true}
    (∃ s : Set Bool, DA = {h | h.1 ∈ s}) ∧ (∃ h, h ∉ DA) ∧ (∀ h ∈ DA, h ∈ TwoRoutes.G) ∧
      ∃ h ∈ TwoRoutes.G, h ∉ DA := by
  intro DA
  refine ⟨⟨{true}, rfl⟩, ⟨(false, false), by simp [DA]⟩, fun h hh => Or.inl hh,
    ⟨(false, true), Or.inr rfl, by simp [DA]⟩⟩

end CriticB056.DutyAssignment
