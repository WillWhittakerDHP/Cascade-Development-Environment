import Cascade.Ask
import Form.JointLimits

/-!
# CE-22 — probes of the joint branch of `Cascade.ask` (release 1.0.1)

Each theorem below tests one claim of the account `ce22/account.md`.  Nothing here changes Cascade;
every result is a corollary of adopted declarations, or a counterexample built from adopted demos.

* `CE22.jointAdequate_iff` — the first conjunct of `JointAdequate` (`JointCorrect`) is implied by the
  other two: adequacy is exactly "supplied meaning relative ∧ completion-relative adequate".
* `CE22.ask_sound_joint_via_reply` — a second, independent proof of `ask_sound_joint` that does not
  go through the generic dispatcher soundness (`dispatch_sound`) but through `ask_joint_reply` and
  `slotAdequacy_sound`.
* `CE22.ask_joint_answered` — everything an answered joint reply certifies, in one statement.
* `CE22.ask_joint_answers_iff_via_reply` — `ask_joint_answers_iff` re-derived from `ask_joint_reply`.
* `CE22.ask_joint_repackage_agree` — the strengthening of `ask_joint_repackage` that its docstring
  describes: the full `RepackageAgree` (same culprits, contested answers and latitude as sets), and
  refusal of one presentation iff refusal of the other.
* `CE22.ask_joint_repackage_needs_wf` — the well-formedness hypothesis of `ask_joint_repackage`
  cannot be dropped at the level of `ask` itself (not only of `slotAdequacy`).
-/

namespace CE22
open Cascade Cascade.Answer

/-- **`JointCorrect` is redundant in `JointAdequate`.** -/
theorem jointAdequate_iff (a : JointAsk) (v : Verdict) :
    JointAdequate a v ↔ a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v := by
  constructor
  · rintro ⟨-, hs, hc⟩; exact ⟨hs, hc⟩
  · rintro ⟨hs, hc⟩; exact ⟨(a.J.jVerdict_of_adequate hs hc).symm, hs, hc⟩

/-- **Soundness of the joint branch, by the analysis rather than by the dispatcher.** -/
theorem ask_sound_joint_via_reply {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : ask (.joint a) = .joint (.answered v r)) : JointAdequate a v := by
  have hv := ((ask_joint_reply a).1 v).mp ⟨r, h⟩
  obtain ⟨hs, -, hc, he⟩ := a.J.slotAdequacy_sound hv
  exact ⟨he, hs, hc⟩

/-- **What an answered joint reply certifies**: the analysis returned `adequate v`; the needed
supplies were in place; the supplied meaning is faithful where it matters; every completion-relative
reading is invariant and gives `v`; `v` is the joint verdict. -/
theorem ask_joint_answered {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : ask (.joint a) = .joint (.answered v r)) :
    a.J.slotAdequacy a.q = .adequate v ∧ a.J.NeededSupplied a.q ∧ a.J.SuppliedRelative a.q ∧
      a.J.CRInvariant a.q ∧ a.J.CRAdequate a.q v ∧ v = a.J.jVerdict a.q := by
  have hv := ((ask_joint_reply a).1 v).mp ⟨r, h⟩
  have hn := a.J.slotAdequacy_supplied hv (Or.inr (Or.inr ⟨v, rfl⟩))
  obtain ⟨hs, hi, hc, he⟩ := a.J.slotAdequacy_sound hv
  exact ⟨hv, hn, hs, hi, hc, he⟩

/-- `ask_joint_answers_iff` is a corollary of `ask_joint_reply` and `slotAdequacy_decides`. -/
theorem ask_joint_answers_iff_via_reply (a : JointAsk) :
    (∃ v r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v := by
  have h1 : (∃ v r, ask (.joint a) = .joint (.answered v r)) ↔ ∃ v, a.J.slotAdequacy a.q = .adequate v :=
    ⟨fun ⟨v, r, h⟩ => ⟨v, ((ask_joint_reply a).1 v).mp ⟨r, h⟩⟩,
     fun ⟨v, h⟩ => let ⟨r, hr⟩ := ((ask_joint_reply a).1 v).mpr h; ⟨v, r, hr⟩⟩
  rw [h1, a.J.slotAdequacy_decides]
  constructor
  · rintro ⟨hn, v, hs, hc⟩; exact ⟨hn, v, (jointAdequate_iff a v).mpr ⟨hs, hc⟩⟩
  · rintro ⟨hn, v, hv⟩; exact ⟨hn, v, (jointAdequate_iff a v).mp hv⟩

/-- **The strengthened repackaging theorem at the entry**: under the hypotheses of
`ask_joint_repackage`, the two analyses agree in the full sense of `RepackageAgree` (kind, verdict,
culprits as sets, contested answers and latitude as sets); one presentation is answered with `v` iff
the other is; and one is refused iff the other is. -/
theorem ask_joint_repackage_agree (J : Form.Joint.JInput) (q : Form.Joint.JQ) {cs : List Form.Joint.JF}
    (h : J.ConsEquiv cs) (hwf : ({ J with constraints := cs } : Form.Joint.JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : Form.Joint.JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    Form.Joint.JInput.RepackageAgree (({ J with constraints := cs } : Form.Joint.JInput).slotAdequacy q)
        (J.slotAdequacy q) ∧
    (∀ v, (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
      (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r))) ∧
    ((∃ rf, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.refused rf)) ↔
      (∃ rf, ask (.joint ⟨J, q⟩) = .joint (.refused rf))) := by
  have hr := J.slotAdequacy_repackage h q hwf hns
  have hans := (ask_joint_repackage J q h hwf hns).1
  refine ⟨hr, hans, ?_⟩
  -- a joint reply is either answered or refused
  have split : ∀ a : JointAsk, (∃ rf, ask (.joint a) = .joint (.refused rf)) ↔
      ¬ ∃ v r, ask (.joint a) = .joint (.answered v r) := by
    intro a
    have e : ask (.joint a) = .joint (dispatch validateJoint jointRoutes a) := rfl
    rw [e]
    cases dispatch validateJoint jointRoutes a with
    | answered v r => simp
    | refused rf => simp
  rw [split, split]
  constructor
  · intro hn ⟨v, r, hv⟩; exact hn (let ⟨r', h'⟩ := (hans v).mpr ⟨r, hv⟩; ⟨v, r', h'⟩)
  · intro hn ⟨v, r, hv⟩; exact hn (let ⟨r', h'⟩ := (hans v).mp ⟨r, hv⟩; ⟨v, r', h'⟩)

section counterexample
open Form.JointSlotsDemo Form.JointPotentialDemo

/-- **The well-formedness hypothesis of `ask_joint_repackage` is needed at the entry.**  The adopted
witness `malformed_written_form`: `cJoined` and `cMal` are equivalent constraint lists over the same
declarations; `ask` answers the first with *determined yes* and answers the second with nothing. -/
theorem ask_joint_repackage_needs_wf :
    (Jpack cJoined).ConsEquiv cMal ∧
    (Jpack cMal) = { Jpack cJoined with constraints := cMal } ∧
    (∃ r, ask (.joint ⟨Jpack cJoined, qAttr⟩) = .joint (.answered (.determined .yes) r)) ∧
    ¬ ∃ v r, ask (.joint ⟨Jpack cMal, qAttr⟩) = .joint (.answered v r) := by
  obtain ⟨heq, hyes, hmal, -⟩ := malformed_written_form
  refine ⟨heq, rfl, ((ask_joint_reply _).1 _).mpr hyes, ?_⟩
  rintro ⟨v, r, h⟩
  have hv := ((ask_joint_reply ⟨Jpack cMal, qAttr⟩).1 v).mp ⟨r, h⟩
  have : ((Jpack cMal).slotAdequacy qAttr).kind = (Form.Joint.JInput.SlotAdqOut.adequate v).kind := by
    simp only at hv; rw [hv]
  rw [hmal] at this
  simp [Form.Joint.JInput.SlotAdqOut.kind] at this

/-- **Which route answers is not presentation-invariant** (as the docstrings say, here witnessed):
`[A]` and `[A, T ∨ ¬T]` are equivalent; the first is answered *determined yes* by `joint/progress`
(slot-free), the second, which mentions the idle slot `T`, by `joint/completion-relative`. -/
theorem route_may_differ :
    (Jpack [A]).ConsEquiv [A, .or T (.not T)] ∧
    ask (.joint ⟨Jpack [A], qAttr⟩) = .joint (.answered (.determined .yes) .progress) ∧
    ask (.joint ⟨Jpack [A, .or T (.not T)], qAttr⟩) =
      .joint (.answered (.determined .yes) .completionRelative) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s _ σ
    simp only [Jpack, A, T, Form.Joint.JInput.jholdsS, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq]
    constructor
    · intro h; exact ⟨h, Classical.em _⟩
    · intro h; exact h.1
  · rw [ask_joint]; congr 1
  · rw [ask_joint]; congr 1

end counterexample

end CE22
