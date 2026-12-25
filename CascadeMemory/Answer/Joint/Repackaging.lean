import Cascade.Ask

/-!
# Joint answers under equivalent constraint lists

The joint branch of `Cascade.ask` answers `v` exactly when the needed supplies are in place and `v` is adequate
(`ask_joint_answered_iff`).  So equivalent constraint lists get the same answers as soon as they agree on whether the
needed supplies are in place (`ask_joint_answered_repackage`).  Equal well-formedness, and agreement on whether a need
from no slot is unmet, imply this (`neededSupplied_repackage`).
-/

set_option autoImplicit false

namespace Cascade.Answer.JointAdequacy
open _root_.Form.Joint _root_.Form.Joint.JInput

theorem ask_joint_answered_iff (a : JointAsk) (v : Verdict) :
    (∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v := by
  refine ⟨fun ⟨r, h⟩ => ⟨((ask_joint_answers_iff a).1 ⟨v, r, h⟩).1, ask_sound_joint h⟩,
    fun ⟨hs, hv⟩ => ?_⟩
  obtain ⟨w, r, h⟩ := (ask_joint_answers_iff a).2 ⟨hs, v, hv⟩
  exact ⟨r, jointAdequate_functional a w v (ask_sound_joint h) hv ▸ h⟩

variable (J : JInput) (q : JQ) {cs : List JF} (h : J.ConsEquiv cs)
include h

theorem ask_joint_answered_repackage
    (hs : ({ J with constraints := cs } : JInput).NeededSupplied q ↔ J.NeededSupplied q) (v : Verdict) :
    (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
      ∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r) := by
  rw [ask_joint_answered_iff, ask_joint_answered_iff]
  exact and_congr hs (jointAdequate_repackage J q h v)

theorem neededSupplied_repackage (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    ({ J with constraints := cs } : JInput).NeededSupplied q ↔ J.NeededSupplied q := by
  let J' : JInput := { J with constraints := cs }
  suffices H : J.wf = true → ((J'.neededMeanings q = [] ↔ J.neededMeanings q = []) ∧
      (J'.neededUncontracted q = [] ↔ J.neededUncontracted q = []) ∧
      (J'.neededUnusable q = [] ↔ J.neededUnusable q = []) ∧
      (J'.neededTypeContent q = [] ↔ J.neededTypeContent q = [])) by
    constructor
    · rintro ⟨a, b, c, d, e, f, g⟩
      obtain ⟨h1, h2, h3, h4⟩ := H (hwf ▸ a)
      exact ⟨hwf ▸ a, b, hns.1 c, h1.1 d, h2.1 e, h3.1 f, h4.1 g⟩
    · rintro ⟨a, b, c, d, e, f, g⟩
      obtain ⟨h1, h2, h3, h4⟩ := H a
      exact ⟨hwf.trans a, b, hns.2 c, h1.2 d, h2.2 e, h3.2 f, h4.2 g⟩
  intro hw
  have hs := J.wf_struct hw
  have hn p : p ∈ J'.neededInsts q ↔ p ∈ J.neededInsts q := by
    rw [J'.mem_neededInsts hs, J.mem_neededInsts hs]; exact J.needed_repackage h q p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [neededMeanings_nil_iff, hn]; rfl
  · simp only [neededUncontracted, List.filter_eq_nil_iff, List.mem_dedup, List.mem_map, Prod.exists, hn]; rfl
  · simp only [neededUnusable, List.filter_eq_nil_iff, hn]; rfl
  · simp only [neededTypeContent_nil_iff, neededMemAtoms, List.mem_flatMap, hn]; rfl

end Cascade.Answer.JointAdequacy
