import Form.JointBridge
import Form.LeafClaimJoint

/-!
# Constraints that remove the extreme completions

Over a structurally sound, resolved presentation the greatest and the least completion decide a positive existential
claim. A constraint of a joint input can remove either (`extremes_removed`). Below, the greatest completion joins two
referents and the least does not, so the unconstrained verdict is underdetermined; the constraint that they are not
joined removes the greatest completion and leaves the claim determined no, and the opposite constraint removes the least
and leaves it determined yes (`verdicts`).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint.ConstrainedExtremes

open _root_.Form _root_.Form.Joint _root_.Form.LeafClaim _root_.Form.LeafClaim.JLeafClaim

/-- Two referents, with every connection possible and none known. -/
def P : Pres := ⟨[1, 2], [], [], [], [], [], [], []⟩

/-- Description `0` is referent `1`, description `1` is referent `2`; the constraints are `cs`. -/
def J (cs : List JF) : JInput := { ofPres P [1, 2] with constraints := cs }

/-- Some leaf of the first referent connects to some leaf of the second. -/
def joined : JF := .route [0] [1] 1

theorem verdicts :
    jpVerdict (J []) ⟨.tt, ofJF joined⟩ = .underdetermined ⟨true, true, false⟩ ∧
    jpVerdict (J [.not joined]) ⟨.tt, ofJF joined⟩ = .determined .no ∧
    jpVerdict (J [joined]) ⟨.tt, ofJF joined⟩ = .determined .yes := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (jointAsk_eq_jp _ (q := ⟨.tt, joined⟩) (by decide)).symm

theorem extremes_removed :
    P.Completes P.top ∧ P.Completes P.bot ∧ P.Ans P.top [1] [2] 1 ∧ ¬ P.Ans P.bot [1] [2] 1 ∧
    (∀ s, (J [.not joined]).JAdm s → s.G ≠ P.top) ∧ ∀ s, (J [joined]).JAdm s → s.G ≠ P.bot := by
  have ht : P.Completes P.top := P.top_completes (by decide) (by decide)
  have hb : P.Completes P.bot := P.bot_completes (by decide)
  have yes : P.Ans P.top [1] [2] 1 := (P.ansB_iff ht _ _ _).1 (by decide)
  have no : ¬ P.Ans P.bot [1] [2] 1 := fun h => absurd ((P.ansB_iff hb _ _ _).2 h) (by decide)
  have key : ∀ c s, (J [c]).JAdm s → ((J [c]).jholds s joined ↔ P.Ans s.G [1] [2] 1) := fun c s h => by
    have h0 : s.ref 0 = some 1 := by simpa [JInput.candOf, J, ofPres] using h.dom 0
    have h1 : s.ref 1 = some 2 := by simpa [JInput.candOf, J, ofPres] using h.dom 1
    simp [JInput.jholds, JInput.jholdsS, joined, h0, h1, J, ofPres]
  refine ⟨ht, hb, yes, no, fun s h e => ?_, fun s h e => ?_⟩
  · exact h.cons (.not joined) (by simp [J]) ((key _ s h).2 (e ▸ yes))
  · exact no (e ▸ (key _ s h).1 (h.cons joined (by simp [J])))

end Cascade.Form.Joint.ConstrainedExtremes
