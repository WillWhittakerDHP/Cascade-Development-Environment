import gradeA.JointBranch

namespace CE22
open Cascade Cascade.Answer Form.Joint

def pastGate : JInput.SlotAdqKind → Prop
  | .unfaithful => True
  | .unresolvedMeaning => True
  | .adequate _ => True
  | _ => False

theorem neededSupplied_iff_pastGate (J : JInput) (q : JQ) :
    J.NeededSupplied q ↔ pastGate (J.slotAdequacy q).kind := by
  constructor
  · intro hs
    by_contra hk
    have hn := J.slotAdequacy_needs_supply (q := q)
    cases e : J.slotAdequacy q with
    | unfaithful ps => rw [e] at hk; exact hk trivial
    | unresolvedMeaning ps cs => rw [e] at hk; exact hk trivial
    | adequate v => rw [e] at hk; exact hk trivial
    | malformed w =>
      have := J.slotAdequacy_decides q
      unfold JInput.slotAdequacy at e
      have h1 : (J.wf && J.qOK q) = true := by simp [hs.wf, hs.qok]
      simp [h1, hs.nonSlot, hs.meanings, hs.contracts, hs.usable, hs.types] at e
      split at e <;> (try split at e) <;> cases e
    | blocked ns =>
      unfold JInput.slotAdequacy at e
      have h1 : (J.wf && J.qOK q) = true := by simp [hs.wf, hs.qok]
      simp [h1, hs.nonSlot, hs.meanings, hs.contracts, hs.usable, hs.types] at e
      split at e <;> (try split at e) <;> cases e
    | noContract ns =>
      unfold JInput.slotAdequacy at e
      have h1 : (J.wf && J.qOK q) = true := by simp [hs.wf, hs.qok]
      simp [h1, hs.nonSlot, hs.meanings, hs.contracts, hs.usable, hs.types] at e
      split at e <;> (try split at e) <;> cases e
    | unusableContract ps =>
      unfold JInput.slotAdequacy at e
      have h1 : (J.wf && J.qOK q) = true := by simp [hs.wf, hs.qok]
      simp [h1, hs.nonSlot, hs.meanings, hs.contracts, hs.usable, hs.types] at e
      split at e <;> (try split at e) <;> cases e
  · intro hk
    apply J.slotAdequacy_supplied rfl
    cases e : J.slotAdequacy q with
    | unfaithful ps => exact Or.inl ⟨ps, rfl⟩
    | unresolvedMeaning ps cs => exact Or.inr (Or.inl ⟨ps, cs, rfl⟩)
    | adequate v => exact Or.inr (Or.inr ⟨v, rfl⟩)
    | _ => rw [e] at hk; exact absurd hk id

theorem neededSupplied_repackage (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    ({ J with constraints := cs } : JInput).NeededSupplied q ↔ J.NeededSupplied q := by
  rw [neededSupplied_iff_pastGate, neededSupplied_iff_pastGate,
    (J.slotAdequacy_repackage h q hwf hns).kind]

theorem ask_joint_repackage_semantic (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = [])
    (v : Verdict) :
    (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
      (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r)) := by
  rw [ask_joint_answers_with_iff, ask_joint_answers_with_iff]
  exact and_congr (neededSupplied_repackage J q h hwf hns) (jointAdequate_repackage J q h v)

theorem ask_joint_repackage_full (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    JInput.RepackageAgree (({ J with constraints := cs } : JInput).slotAdequacy q) (J.slotAdequacy q) :=
  J.slotAdequacy_repackage h q hwf hns

theorem adequate_of_kind {o' o : JInput.SlotAdqOut} (h : o'.kind = o.kind) (v : Verdict) :
    o' = .adequate v ↔ o = .adequate v := by
  cases o' <;> cases o <;> simp_all [JInput.SlotAdqOut.kind]

end CE22
