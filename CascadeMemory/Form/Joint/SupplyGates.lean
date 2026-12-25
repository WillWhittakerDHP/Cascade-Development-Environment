import Form.JointPotentialDemo

/-!
# The supply gates of the joint analysis

The needed supplies are in place exactly when the analysis gets past its supply gates (`neededSupplied_iff`).  So, for a
question whose needed supplies are in place, an equivalent constraint list gets an outcome of the same kind exactly when
it is well formed and leaves no need from outside the slots (`kind_repackage_iff`).  Without the needed supplies these
two conditions are not necessary (`kind_eq_of_malformed_question`).  Whatever the listed procedure answers, the
completion-relative one answers too (`slotAdequacy_of_listedAdequacy`).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form.Joint _root_.Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo Cascade.Answer.Readings

variable (J : JInput) (q : JQ)

theorem neededSupplied_iff : J.NeededSupplied q ↔ (J.slotAdequacy q).kind ≠ .malformed ∧
    (J.slotAdequacy q).kind ≠ .blocked ∧ (J.slotAdequacy q).kind ≠ .noContract ∧
      (J.slotAdequacy q).kind ≠ .unusableContract := by
  constructor
  · intro h
    unfold slotAdequacy
    simp only [h.wf, h.qok, h.nonSlot, h.meanings, h.contracts, h.usable, h.types, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ite_false, List.isEmpty_nil]
    split_ifs <;> simp [SlotAdqOut.kind]
  · intro h
    refine J.slotAdequacy_supplied rfl ?_
    cases e : J.slotAdequacy q <;> simp_all [SlotAdqOut.kind]

variable {J q}

theorem kind_repackage_iff {cs : List JF} (h : J.ConsEquiv cs) (hs : J.NeededSupplied q) :
    (({ J with constraints := cs } : JInput).slotAdequacy q).kind = (J.slotAdequacy q).kind ↔
      ({ J with constraints := cs } : JInput).wf = true ∧
        ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] := by
  refine ⟨fun hk => ?_, fun ⟨hw, hn⟩ =>
    (J.slotAdequacy_repackage h q (hw.trans hs.wf.symm) (by simp [hn, hs.nonSlot])).kind⟩
  have := (neededSupplied_iff { J with constraints := cs } q).2 (hk ▸ (neededSupplied_iff J q).1 hs)
  exact ⟨this.wf, this.nonSlot⟩

theorem kind_eq_of_malformed_question : ∃ (J : JInput) (cs : List JF) (q : JQ), J.ConsEquiv cs ∧
    (({ J with constraints := cs } : JInput).slotAdequacy q).kind = (J.slotAdequacy q).kind ∧
      J.wf = true ∧ ({ J with constraints := cs } : JInput).wf = false :=
  ⟨Jpack [], [.or (.denotes 1) (.not (.denotes 1))], ⟨.denotes 1, .tt⟩,
    fun s _ σ => by simp [Jpack, jholdsS, or_comm, em], by decide, by decide, by decide⟩

theorem slotAdequacy_of_listedAdequacy {v : Verdict} (h : J.listedAdequacy q = .adequate v) :
    J.slotAdequacy q = .adequate v := by
  obtain ⟨hl, -, ha, hv⟩ := J.listedAdequacy_sound h
  obtain ⟨hs, hc⟩ := J.listed_conservative hl ha
  rw [hv]
  exact J.slotAdequacy_complete (J.neededSupplied_of_supplied (J.listedAdequacy_supplied h (.inr (.inr ⟨v, rfl⟩)))) hs
    (Space.invariant_of_verdicts hc)

end Cascade.Form.Joint
