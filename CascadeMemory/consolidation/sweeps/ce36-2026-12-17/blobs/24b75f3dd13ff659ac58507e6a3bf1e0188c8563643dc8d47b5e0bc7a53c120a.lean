import Inquiry.Revision
import Inquiry.Countermodels

/-!
# Inquiry.Evidence — the counterparts of accepting evidence and retracting a source

Next to acceptance (`Inquiry.cond`) and retraction (`Inquiry.retractSource`): record-level inverses
exist (`uncond_cond`, `unretract_retract`); family-level restoration fails for acceptance
(`accept_forgets`); retraction is source-granular (`retract_addReport_same`) and restores a report
acceptance exactly when the source had no report before it (`retract_addReport_fresh`,
`retract_addReport_fresh_answer`), and not otherwise (`retract_addReport_not_inverse`).  Acceptance
and candidate addition commute as records (`cond_addCandidate_comm`).
-/

namespace Inquiry
open Cascade

section Evidence
open Inquiry Inquiry.Examples

/-- Record-level inverse of acceptance (needs the change record: the position). -/
def uncond (I : Input) : Input := { I with constraints := I.constraints.dropLast }

theorem uncond_cond (I : Input) (φ : Fml) : uncond (Inquiry.cond I φ) = I := by
  cases I; simp [uncond, Inquiry.cond]

/-- Record-level inverse of source retraction. -/
def unretract (I : Input) : Input := { I with policy := I.policy.tail }

theorem unretract_retract (I : Input) (src : Nat) : unretract (retractSource I src) = I := by
  cases I; rfl

-- REUSE whole-goal probe: Inquiry.accept_forgets
set_option maxHeartbeats 80000 in
#time example :
    (∀ W, Admissible (Inquiry.cond Ifree fanStill) W ↔ Admissible (Inquiry.cond Ifan fanStill) W) ∧
      Admissible Ifree (w1 true true false) ∧ ¬ Admissible Ifan (w1 true true false) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.accept_forgets
/-- **Acceptance forgets the family** (information-loss obstruction).  `Ifree` and
`Ifan = cond Ifree fanStill` have different admissible families, yet accepting `fanStill` in
either gives the same family: the state after acceptance does not determine the state before
it. -/
theorem accept_forgets :
    (∀ W, Admissible (Inquiry.cond Ifree fanStill) W ↔ Admissible (Inquiry.cond Ifan fanStill) W) ∧
      Admissible Ifree (w1 true true false) ∧ ¬ Admissible Ifan (w1 true true false) := by
  refine ⟨fun W => ?_, adm_free _ _ _, fun h => fan_cons h (by simp [w1])⟩
  rw [admissible_cond_iff, admissible_cond_iff]
  have e : ∀ J : Input, J.nDesc = Ifree.nDesc → J.org = Ifree.org → J.laws = [] →
      (fsem J W J.laws [] fanStill ↔ fsem Ifree W [] [] fanStill) := by
    intro J hn ho hl; rw [hl]; exact fsem_congr Ifree J hn ho W [] [] fanStill
  rw [e Ifan rfl rfl rfl, e Ifree rfl rfl rfl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(admissible_cond_iff Ifree fanStill W).mpr ⟨h1, (e Ifree rfl rfl rfl).mpr h2⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((admissible_cond_iff Ifree fanStill W).mp h1).1, h2⟩

/-- Accept one more report. -/
def addReport (I : Input) (r : Report) : Input := { I with reports := I.reports ++ [r] }

theorem policyOf_retract_self (I : Input) (src : Nat) : (retractSource I src).policyOf src = .record := by
  simp [Input.policyOf, retractSource]

theorem policyOf_retract_ne (I : Input) {src s : Nat} (h : s ≠ src) :
    (retractSource I src).policyOf s = I.policyOf s := by
  simp [Input.policyOf, retractSource, Ne.symm h]

-- REUSE whole-goal probe: Inquiry.retract_addReport_same
set_option maxHeartbeats 80000 in
#time example (I : Input) (r : Report) (W : World) :
    Admissible (retractSource (addReport I r) r.source) W ↔ Admissible (retractSource I r.source) W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.retract_addReport_same
/-- Retraction is source-granular: after accepting a report from `src`, retracting `src` gives
the same family as retracting `src` without that report. -/
theorem retract_addReport_same (I : Input) (r : Report) (W : World) :
    Admissible (retractSource (addReport I r) r.source) W ↔ Admissible (retractSource I r.source) W := by
  constructor
  · intro h
    refine ⟨h.dom, h.exist, fun c hc => (fsem_congr (retractSource I r.source)
      (retractSource (addReport I r) r.source) rfl rfl W _ [] c).mp (h.cons c hc), fun r' hr' => ?_⟩
    have := h.rep r' (List.mem_append_left _ hr')
    by_cases hs : r'.source = r.source
    · rw [hs, policyOf_retract_self]; trivial
    · rw [policyOf_retract_ne _ hs] at this ⊢; exact this
  · intro h
    refine ⟨h.dom, h.exist, fun c hc => (fsem_congr (retractSource (addReport I r) r.source)
      (retractSource I r.source) rfl rfl W _ [] c).mp (h.cons c hc), fun r' hr' => ?_⟩
    by_cases hs : r'.source = r.source
    · rw [hs, policyOf_retract_self]; trivial
    · rcases List.mem_append.mp hr' with hr' | hr'
      · have := h.rep r' hr'
        rw [policyOf_retract_ne _ hs] at this ⊢; exact this
      · simp only [List.mem_singleton] at hr'; subst hr'; exact absurd rfl hs

/-- **Conditional restoration**: if the source had no report before the acceptance, retracting it
undoes the acceptance exactly (same admissible family). -/
theorem retract_addReport_fresh (I : Input) (r : Report) (hf : ∀ r' ∈ I.reports, r'.source ≠ r.source)
    (W : World) : Admissible (retractSource (addReport I r) r.source) W ↔ Admissible I W := by
  rw [retract_addReport_same]
  constructor
  · intro h
    exact ⟨h.dom, h.exist, fun c hc => (fsem_congr I (retractSource I r.source) rfl rfl W _ [] c).mp
      (h.cons c hc),
      fun r' hr' => by have := h.rep r' hr'; rwa [policyOf_retract_ne _ (hf r' hr')] at this⟩
  · exact retractSource_superset I r.source W

-- REUSE whole-goal probe: Inquiry.semanticAnswer_congr
set_option maxHeartbeats 80000 in
#time example {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : semanticAnswer I' q = semanticAnswer I q := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.semanticAnswer_congr
/-- Same family and same per-world answers give the same semantic answer. -/
theorem semanticAnswer_congr {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : semanticAnswer I' q = semanticAnswer I q := by
  have hP : ∀ a, PossibleAns I' q a ↔ PossibleAns I q a := fun a => by
    unfold PossibleAns
    exact exists_congr fun W => and_congr (hA W) (by rw [hq W])
  have k := fun a => (possSem_has _ q a).trans ((hP a).trans (possSem_has I q a).symm)
  have k1 := k .yes; have k2 := k .no; have k3 := k .inapplicable
  simp only [Poss.has] at k1 k2 k3
  rw [semanticAnswer, semanticAnswer]; congr 1
  cases h' : possSem I' q; cases h'' : possSem I q; simp_all

theorem retract_addReport_fresh_answer (I : Input) (r : Report)
    (hf : ∀ r' ∈ I.reports, r'.source ≠ r.source) (q : Question) :
    semanticAnswer (retractSource (addReport I r) r.source) q = semanticAnswer I q :=
  semanticAnswer_congr (retract_addReport_fresh I r hf)
    (fun W => answerOf_congr I (retractSource (addReport I r) r.source) rfl rfl rfl q W)

/-- **Retraction is not the inverse of acceptance in general.**  `Irep` holds a strict report of
source 0; accepting a second report of source 0 and then retracting source 0 does not return to
`Irep`: the determined verdict is reopened. -/
theorem retract_addReport_not_inverse :
    semanticAnswer (retractSource (addReport Irep ⟨0, 0, 1, true⟩) 0) qE ≠ semanticAnswer Irep qE := by
  have e : semanticAnswer (retractSource (addReport Irep ⟨0, 0, 1, true⟩) 0) qE =
      semanticAnswer (retractSource Irep 0) qE :=
    semanticAnswer_congr (retract_addReport_same Irep ⟨0, 0, 1, true⟩)
      (fun W => answerOf_congr (retractSource Irep 0) (retractSource (addReport Irep ⟨0, 0, 1, true⟩) 0)
        rfl rfl rfl qE W)
  rw [e, retract_verdict, rep_verdict]
  simp

/-- Acceptance and candidate addition edit different fields and commute as records: opposing
effects on the family (restriction, enlargement) that do not undo one another. -/
theorem cond_addCandidate_comm (I : Input) (φ : Fml) (d : Nat) (o : Option Nat) :
    Inquiry.cond (addCandidate I d o) φ = addCandidate (Inquiry.cond I φ) d o := rfl

end Evidence

end Inquiry
