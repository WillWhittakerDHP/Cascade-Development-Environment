import ce22.JointBranch

/-!
# CE-22: repackaging the joint branch through its semantic layer

The release proves `Cascade.ask_joint_repackage` through the procedure
(`Form.Joint.JInput.slotAdequacy_repackage`).  Here the needed-supply gate is shown to be
representation independent on its own (`neededSupplied_repackage`), and the answer half of
`ask_joint_repackage` is re-derived from the *semantic* invariance `jointAdequate_repackage`
(which the release states but nothing uses) plus that gate.
-/

namespace CE22
open Cascade Cascade.Answer Form.Joint

/-- An outcome kind past the supply gate. -/
def pastGate : JInput.SlotAdqKind → Prop
  | .unfaithful => True
  | .unresolvedMeaning => True
  | .adequate _ => True
  | _ => False

/-- (P6) The needed supplies are in place iff the analysis gets past its supply stages. -/
theorem neededSupplied_iff_pastGate (J : JInput) (q : JQ) :
    J.NeededSupplied q ↔ pastGate (J.slotAdequacy q).kind := by
  constructor
  · intro hs
    by_contra hk
    have hn := J.slotAdequacy_needs_supply (q := q)
    -- if the outcome is past the gate, `hk` is contradicted; otherwise use the gate theorem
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

/-- (P7) **The needed-supply gate is representation independent**, under the same hypotheses as
`slotAdequacy_repackage`. -/
theorem neededSupplied_repackage (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    ({ J with constraints := cs } : JInput).NeededSupplied q ↔ J.NeededSupplied q := by
  rw [neededSupplied_iff_pastGate, neededSupplied_iff_pastGate,
    (J.slotAdequacy_repackage h q hwf hns).kind]

/-- (P8) The answer half of `Cascade.ask_joint_repackage`, re-derived from the semantic
invariance `jointAdequate_repackage` and the gate `neededSupplied_repackage`, through the pointwise
characterization (P3).  No route or dispatcher lemma is used beyond (P3). -/
theorem ask_joint_repackage_semantic (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = [])
    (v : Verdict) :
    (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
      (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r)) := by
  rw [ask_joint_answers_with_iff, ask_joint_answers_with_iff]
  exact and_congr (neededSupplied_repackage J q h hwf hns) (jointAdequate_repackage J q h v)

/-- (P9) The full agreement of the analyses (kind, adequate verdict, culprits and latitude as
sets), which the release's `ask_joint_repackage` cuts down to `.kind`. -/
theorem ask_joint_repackage_full (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    JInput.RepackageAgree (({ J with constraints := cs } : JInput).slotAdequacy q) (J.slotAdequacy q) :=
  J.slotAdequacy_repackage h q hwf hns

/-- (P10) The `.adequate` field of `RepackageAgree` is implied by `.kind`: the kind of an adequate
outcome carries its verdict. -/
theorem adequate_of_kind {o' o : JInput.SlotAdqOut} (h : o'.kind = o.kind) (v : Verdict) :
    o' = .adequate v ↔ o = .adequate v := by
  cases o' <;> cases o <;> simp_all [JInput.SlotAdqOut.kind]

end CE22
