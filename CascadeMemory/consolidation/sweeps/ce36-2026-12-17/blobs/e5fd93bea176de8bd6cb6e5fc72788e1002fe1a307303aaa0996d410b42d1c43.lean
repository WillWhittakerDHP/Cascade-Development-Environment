import Cascade.Ask

namespace CE22
open Cascade Cascade.Answer

theorem jointAdequate_iff_relative (a : JointAsk) (v : Verdict) :
    JointAdequate a v ↔ a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v := by
  constructor
  · rintro ⟨-, hs, hadq⟩; exact ⟨hs, hadq⟩
  · rintro ⟨hs, hadq⟩; exact ⟨(a.J.jVerdict_of_adequate hs hadq).symm, hs, hadq⟩

theorem slotAdequacy_eq_adequate_iff (a : JointAsk) (v : Verdict) :
    a.J.slotAdequacy a.q = .adequate v ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v := by
  constructor
  · intro h
    have hsup := a.J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
    obtain ⟨hs, -, hadq, he⟩ := a.J.slotAdequacy_sound h
    exact ⟨hsup, he, hs, hadq⟩
  · rintro ⟨hns, he, hs, hadq⟩
    have hc := a.J.slotAdequacy_complete hns hs (Readings.Space.invariant_of_verdicts hadq)
    rw [hc]
    exact congrArg _ he.symm

theorem ask_joint_answered_iff (a : JointAsk) (v : Verdict) :
    (∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v := by
  rw [((ask_joint_reply a).1 v)]
  exact slotAdequacy_eq_adequate_iff a v

theorem ask_sound_joint' {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : ask (.joint a) = .joint (.answered v r)) : JointAdequate a v :=
  ((ask_joint_answered_iff a v).mp ⟨r, h⟩).2

theorem ask_joint_answers_iff' (a : JointAsk) :
    (∃ v r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hns, ha⟩ := (ask_joint_answered_iff a v).mp hv
    exact ⟨hns, v, ha⟩
  · rintro ⟨hns, v, ha⟩
    exact ⟨v, (ask_joint_answered_iff a v).mpr ⟨hns, ha⟩⟩

theorem ask_joint_repackage_answers_iff (J : Form.Joint.JInput) (q : Form.Joint.JQ)
    {cs : List Form.Joint.JF} (h : J.ConsEquiv cs) :
    (∀ v, (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
        (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r))) ↔
      ((∃ v, JointAdequate ⟨J, q⟩ v) →
        (({ J with constraints := cs } : Form.Joint.JInput).NeededSupplied q ↔ J.NeededSupplied q)) := by
  simp only [ask_joint_answered_iff, jointAdequate_repackage J q h]
  constructor
  · rintro hall ⟨v, hv⟩
    exact ⟨fun hn => ((hall v).mp ⟨hn, hv⟩).1, fun hn => ((hall v).mpr ⟨hn, hv⟩).1⟩
  · intro himp v
    constructor
    · rintro ⟨hn, hv⟩; exact ⟨(himp ⟨v, hv⟩).mp hn, hv⟩
    · rintro ⟨hn, hv⟩; exact ⟨(himp ⟨v, hv⟩).mpr hn, hv⟩

theorem ask_joint_repackage_answers (J : Form.Joint.JInput) (q : Form.Joint.JQ)
    {cs : List Form.Joint.JF} (h : J.ConsEquiv cs)
    (hsup : ({ J with constraints := cs } : Form.Joint.JInput).NeededSupplied q ↔ J.NeededSupplied q) :
    ∀ v, (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
        (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r)) :=
  (ask_joint_repackage_answers_iff J q h).mpr (fun _ => hsup)

theorem jointInquiry_agree_via_slotAdequacy (a : JointAsk) (v : Verdict)
    (h : jointExec a = .answer v) : JointAdequate a v :=
  jointCompletionRelative_agree a v trivial ((jointSlotsExec_answer_iff a v).mpr (jointExec_slotAdequacy h))

theorem neededSupplied_iff_past_gates (J : Form.Joint.JInput) (q : Form.Joint.JQ) :
    J.NeededSupplied q ↔
      ((∃ ps, J.slotAdequacy q = .unfaithful ps) ∨ (∃ ps cs, J.slotAdequacy q = .unresolvedMeaning ps cs) ∨
        ∃ v, J.slotAdequacy q = .adequate v) := by
  constructor
  · intro hsup
    unfold Form.Joint.JInput.slotAdequacy
    simp only [hsup.wf, hsup.qok, hsup.nonSlot, hsup.meanings, hsup.contracts, hsup.usable, hsup.types,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil]
    split
    · exact Or.inl ⟨_, rfl⟩
    split
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · intro h; exact J.slotAdequacy_supplied rfl h

theorem neededSupplied_iff_of_repackage (J : Form.Joint.JInput) (q : Form.Joint.JQ)
    {cs : List Form.Joint.JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : Form.Joint.JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : Form.Joint.JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    ({ J with constraints := cs } : Form.Joint.JInput).NeededSupplied q ↔ J.NeededSupplied q := by
  have hk := (J.slotAdequacy_repackage h q hwf hns).kind
  rw [neededSupplied_iff_past_gates, neededSupplied_iff_past_gates]
  revert hk
  cases (({ J with constraints := cs } : Form.Joint.JInput).slotAdequacy q) <;>
    cases (J.slotAdequacy q) <;> simp [Form.Joint.JInput.SlotAdqOut.kind]

end CE22
