import Form.JointLimits

/-!
# Alternative slots: departures from a contract one instance at a time

The constraint is `T1 ∨ T2`, both slots are fixed true by their contracts, and the question is
`Form.JointSlotsDemo.qAttr`. Both instances are needed (`Form.Joint.JInput.neededInsts`).  Supplying one slot false is
refused as unfaithful, naming that slot alone (`routes`), although its supplied verdict is the verdict of every
completion-relative reading (`one_departure_conservative`).  Supplying both false is refused too, and there the
supplied verdict, no admissible situation, differs from the faithful one (`two_departures_harmful`).  No test of the
form "outside its contract at some instance of a fixed set" is exact for this box
(`Cascade.Support.Relevance.SingleFlip.Examples.OrBox.no_exact_gate`).
-/

namespace Cascade.Support.Relevance.Examples.AlternativeSlots
open _root_.Form Form.Joint Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo

def T1 : JF := .slot "T1" [0]
def T2 : JF := .slot "T2" [0]

/-- The constraint `T1 ∨ T2`, both slots contracted true, supplied the meanings `m1`, `m2`. -/
def Jor (m1 m2 : SF Arg) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"T1", m1⟩, ⟨"T2", m2⟩],
    contracts := [⟨"T1", .tt, .tt⟩, ⟨"T2", .tt, .tt⟩], constraints := [.or T1 T2] }

theorem routes :
    (Jor .tt .tt).neededInsts qAttr = [("T1", [0]), ("T2", [0])] ∧
    (Jor .tt .tt).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    (Jor .ff .tt).slotAdequacy qAttr = .unfaithful [("T1", [0])] ∧
    (Jor .tt .ff).slotAdequacy qAttr = .unfaithful [("T2", [0])] ∧
    (Jor .ff .ff).slotAdequacy qAttr = .unfaithful [("T1", [0]), ("T2", [0])] ∧
    (Jor .ff .tt).jointAsk qAttr = .verdict (.underdetermined ⟨true, true, false⟩) ∧
    (Jor .ff .ff).jointAsk qAttr = .verdict .noAdmissible := by decide

theorem one_departure_conservative :
    (Jor .ff .tt).jVerdict qAttr = .underdetermined ⟨true, true, false⟩ ∧
    (Jor .ff .tt).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) ∧
    ¬ (Jor .ff .tt).SuppliedRelative qAttr := by
  have hg := (Jor .tt .tt).slotAdequacy_sound routes.2.1
  have e : (Jor .ff .tt).crSpace qAttr = (Jor .tt .tt).crSpace qAttr :=
    (Jor .tt .tt).crSpace_meanings [⟨"T1", .ff⟩, ⟨"T2", .tt⟩] qAttr
  refine ⟨((Jor .ff .tt).jointAsk_eq routes.2.2.2.2.2.1).symm, fun M hM => ?_,
    ((Jor .ff .tt).slotAdequacy_unfaithful routes.2.2.1).1⟩
  have hM' : ((Jor .tt .tt).crSpace qAttr).Relative M := by
    have : ((Jor .ff .tt).crSpace qAttr).Relative M := hM
    rw [e] at this; exact this
  show ((Jor .ff .tt).crSpace qAttr).verdict M = _
  rw [e]; exact hg.2.2.1 M hM'

theorem two_departures_harmful :
    (Jor .ff .ff).jVerdict qAttr = .noAdmissible ∧
    (Jor .ff .ff).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) := by
  have hg := (Jor .tt .tt).slotAdequacy_sound routes.2.1
  have e : (Jor .ff .ff).crSpace qAttr = (Jor .tt .tt).crSpace qAttr :=
    (Jor .tt .tt).crSpace_meanings [⟨"T1", .ff⟩, ⟨"T2", .ff⟩] qAttr
  refine ⟨((Jor .ff .ff).jointAsk_eq routes.2.2.2.2.2.2).symm, fun M hM => ?_⟩
  have hM' : ((Jor .tt .tt).crSpace qAttr).Relative M := by
    have : ((Jor .ff .ff).crSpace qAttr).Relative M := hM
    rw [e] at this; exact this
  show ((Jor .ff .ff).crSpace qAttr).verdict M = _
  rw [e]; exact hg.2.2.1 M hM'

end Cascade.Support.Relevance.Examples.AlternativeSlots
