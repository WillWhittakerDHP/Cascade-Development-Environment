import Form.JointLimits

/-!
# B1-A05 — alternative slots: the per-instance gate of Book I §14.5 in the adopted procedure

Research Lean (not adopted).  One pipe; the constraint `T1 ∨ T2`; both slots fixed true by their
contracts; the question "is it leaking?" (`Form.JointSlotsDemo.qAttr`).  Both instances are needed
(`Form.Joint.JInput.neededInsts`).  Supplying one slot false is refused as unfaithful (naming that
slot alone), although its supplied verdict is the verdict of every completion-relative reading;
supplying both false is refused too, and there the supplied verdict (*no admissible situation*)
differs from the faithful one.  The two harmless one-slot departures and the harmful two-slot
departure cannot be told apart by any test of the form "outside its contract at some instance of a
fixed set" (`B1A05.Or2.no_exact_gate` in `Relevance.lean` gives the abstract impossibility); the
adopted procedure is sound and refuses all three.
-/

namespace B1A05.AltSlots
open Form Form.Joint Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo

def T1 : JF := .slot "T1" [0]
def T2 : JF := .slot "T2" [0]

/-- The constraint `T1 ∨ T2`, both slots contracted true, supplied the meanings `m1`, `m2`. -/
def Jor (m1 m2 : SF Arg) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"T1", m1⟩, ⟨"T2", m2⟩],
    contracts := [⟨"T1", .tt, .tt⟩, ⟨"T2", .tt, .tt⟩], constraints := [.or T1 T2] }

/-- What the adopted procedure does with the four supplies. -/
theorem routes :
    (Jor .tt .tt).neededInsts qAttr = [("T1", [0]), ("T2", [0])] ∧
    (Jor .tt .tt).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    (Jor .ff .tt).slotAdequacy qAttr = .unfaithful [("T1", [0])] ∧
    (Jor .tt .ff).slotAdequacy qAttr = .unfaithful [("T2", [0])] ∧
    (Jor .ff .ff).slotAdequacy qAttr = .unfaithful [("T1", [0]), ("T2", [0])] ∧
    (Jor .ff .tt).jointAsk qAttr = .verdict (.underdetermined ⟨true, true, false⟩) ∧
    (Jor .ff .ff).jointAsk qAttr = .verdict .noAdmissible := by decide

/-- **A one-slot departure is harmless, and refused**: with `T1` supplied false, the supplied verdict is
the verdict of every completion-relative reading, and the supplied reading is not relative. -/
theorem one_departure_conservative :
    Cascade.Verdict.ofPossible ((Jor .ff .tt).JPossible qAttr) = .underdetermined ⟨true, true, false⟩ ∧
    ((Jor .ff .tt).crSpace qAttr).Adequate (.underdetermined ⟨true, true, false⟩) ∧
    ¬ ((Jor .ff .tt).crSpace qAttr).Relative (Jor .ff .tt).slotSem := by
  have hg := (Jor .tt .tt).slotAdequacy_sound routes.2.1
  have e : (Jor .ff .tt).crSpace qAttr = (Jor .tt .tt).crSpace qAttr :=
    (Jor .tt .tt).crSpace_meanings [⟨"T1", .ff⟩, ⟨"T2", .tt⟩] qAttr
  refine ⟨((Jor .ff .tt).jointAsk_eq routes.2.2.2.2.2.1).symm, fun M hM => ?_,
    ((Jor .ff .tt).slotAdequacy_unfaithful routes.2.2.1).1⟩
  have hM' : ((Jor .tt .tt).crSpace qAttr).Relative M := by
    have : ((Jor .ff .tt).crSpace qAttr).Relative M := hM
    rw [e] at this; exact this
  show Cascade.Verdict.ofPossible (· ∈ ((Jor .ff .tt).crSpace qAttr).field M) = _
  rw [e]; exact hg.2.2.1 M hM'

/-- **The two-slot departure is harmful**: the supplied verdict is *no admissible situation*, while
every completion-relative reading gives *underdetermined*. -/
theorem two_departures_harmful :
    Cascade.Verdict.ofPossible ((Jor .ff .ff).JPossible qAttr) = .noAdmissible ∧
    ((Jor .ff .ff).crSpace qAttr).Adequate (.underdetermined ⟨true, true, false⟩) := by
  have hg := (Jor .tt .tt).slotAdequacy_sound routes.2.1
  have e : (Jor .ff .ff).crSpace qAttr = (Jor .tt .tt).crSpace qAttr :=
    (Jor .tt .tt).crSpace_meanings [⟨"T1", .ff⟩, ⟨"T2", .ff⟩] qAttr
  refine ⟨((Jor .ff .ff).jointAsk_eq routes.2.2.2.2.2.2).symm, fun M hM => ?_⟩
  have hM' : ((Jor .tt .tt).crSpace qAttr).Relative M := by
    have : ((Jor .ff .ff).crSpace qAttr).Relative M := hM
    rw [e] at this; exact this
  show Cascade.Verdict.ofPossible (· ∈ ((Jor .ff .ff).crSpace qAttr).field M) = _
  rw [e]; exact hg.2.2.1 M hM'

end B1A05.AltSlots
