import Cascade.Approximation
import Form.Pres

/-!
# The top and the bottom as bounds of a family of completions

Evidence that is not recorded in a presentation may restrict its completions to a smaller family.  Under sound
containment and resolution the bottom and the top already give every answer that some completion gives to a route
question (`field_extremes`).  So evidence that excludes neither of them changes the answer field of no single route
question (`Cascade.Approximation.settled_iff`).  If only one of the two is known to be admitted, the possible fields
are those between the field of that one and the field of all completions (`Cascade.Approximation.field_attained`).
Evidence can exclude the top and settle a route question that the top leaves open
(`Form.Pres.Open.Alternatives.top_destroyed`).  Across a sealed cut the two answers can be read from two
pairs of summaries (`Form.Pres.Open.Cut.qVerdict_extremal_resolved`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres Cascade.Answer

theorem field_extremes {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    Field {P.bot, P.top} (fun G => P.Ans G S T ℓ) = Field {G | P.Completes G} fun G => P.Ans G S T ℓ := by
  have hb := P.bot_completes hr
  obtain ⟨h1, h2⟩ := P.nonempty_iff.1 ⟨_, hb⟩
  have ht := P.top_completes h1 h2
  refine (Field.mono (by rintro G (rfl | rfl) <;> assumption) _).antisymm ?_
  rintro _ ⟨G, hG, rfl⟩
  by_cases h : P.Ans G S T ℓ
  · exact ⟨P.top, .inr rfl, propext ⟨fun _ => h, fun _ => P.ans_top hG h⟩⟩
  · exact ⟨P.bot, .inl rfl, propext ⟨P.bot_ans hs hr hG, fun h' => absurd h' h⟩⟩

end Cascade.Form.Pres
