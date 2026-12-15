import Cascade.Pipeline
import Inquiry.Basic

/-!
# CE-22 · the hypotheses `Cascade.Reference.run_sound` actually uses

`Reference.run_sound` is stated for the public evaluator `Reference.run`, which first runs the
validation gate `Input.checkWF` and the scope gate `Input.checkQ`.  Its proof uses exactly one
consequence of the gates: the organisation's higraph is acyclic (`checkWF_acyclic`).  The scope
gate `checkQ` and the remaining conjuncts of `checkWF` (candidate-table length, report
descriptions, scope of constraints and law bodies) are never used.

This file states and proves the factored form:

* `runPolar_sound_of_acyclic` — soundness of the search stage `Reference.runPolar` under
  acyclicity alone, for every question and every budget;
* `runPolar_none_complete`, `runPolar_none_eq` — without a budget the search stage always returns
  the semantic verdict, under acyclicity alone;
* `run_sound'` — `Reference.run_sound` re-derived from the factored lemma (so the factoring loses
  nothing);
* `outOfScope_is_policy` — on well-formed input, a question refused as out of scope still has a
  semantic answer, and the search stage computes it: the refusal is a policy choice, not a
  soundness requirement;
* `run_eq_semanticAnswer_iff` — on validated input, the unbudgeted evaluator returns a verdict
  `v` exactly when `v` is the semantic answer (both directions in one statement).
-/

namespace Cascade.CE22
open Cascade Cascade.Reference

/-- **Soundness of the search stage under acyclicity alone.** -/
theorem runPolar_sound_of_acyclic (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (hc : I.org.H.acyclicCheck = true) (h : (runPolar I q budget).1 = .verdict v) :
    v = semanticAnswer I q := by
  simp only [runPolar] at h
  split at h
  · obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fastOK_cover ‹_›)
      (posOK_of_fastOK ‹_› (allVars2_cover I q)) hres
  · obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fun u hu => List.mem_dedup.mpr hu)
      (posOK_slow _ (List.nodup_dedup _) _ _ _
        (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I q c hc' u hu))) hres

/-- Without a budget the search stage always returns a verdict (no hypothesis at all). -/
theorem runPolar_none_complete (I : Input) (q : Question) :
    ∃ v, (runPolar I q none).1 = .verdict v := by
  simp only [runPolar]
  split
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩

/-- **Exactness of the search stage under acyclicity alone.** -/
theorem runPolar_none_eq (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true) :
    (runPolar I q none).1 = .verdict (semanticAnswer I q) := by
  obtain ⟨v, hv⟩ := runPolar_none_complete I q
  rw [hv, runPolar_sound_of_acyclic I q none v hc hv]

/-- `Reference.run_sound`, re-derived through the factored lemma. -/
theorem run_sound' (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : run I (.polar q) budget = .verdict v) : v = semanticAnswer I q := by
  simp only [run, runStats] at h
  split at h
  · split at h
    · exact runPolar_sound_of_acyclic I q budget v (checkWF_acyclic ‹_›) h
    · simp at h
  · simp at h

/-- **The out-of-scope refusal is policy.**  On well-formed input, a question that fails the
scope check is declined by `Reference.run`, yet its declarative answer exists and the search
stage computes it.  (What `semanticAnswer` means for such a question is fixed by conventions of
`fsem`: an unbound variable `.v k` evaluates to description `0` via `Tm.eval`, a law call out of
range is `False`.) -/
theorem outOfScope_is_policy (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = false) :
    (∃ r, run I (.polar q) none = .unsupported r) ∧
      (runPolar I q none).1 = .verdict (semanticAnswer I q) :=
  ⟨run_outOfScope I q none hq, runPolar_none_eq I q (checkWF_acyclic hwf)⟩

/-- On validated input, the unbudgeted evaluator returns `verdict v` iff `v` is the semantic
answer. -/
theorem run_eq_semanticAnswer_iff (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) (v : Verdict) :
    run I (.polar q) none = .verdict v ↔ v = semanticAnswer I q := by
  constructor
  · exact run_sound I q none v
  · rintro rfl; exact run_eq_semanticAnswer I q hwf hq

/-- The detour used by `Inquiry.polarSolver_sound`, `Inquiry.whichStatus_sound`,
`Cascade.Answer.status_verdict_eq` and `Inquiry.whichFamily_correct` (prove `run = runPolar` from
`checkWF` and `checkQ`, then apply `run_sound`) can be replaced by the factored lemma, which needs
only acyclicity.  Here, the form those callers need. -/
theorem runPolar_sound_of_checkWF (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (hwf : I.checkWF = true) (h : (runPolar I q b).1 = .verdict v) : v = semanticAnswer I q :=
  runPolar_sound_of_acyclic I q b v (checkWF_acyclic hwf) h

/-- Sanity: the detour and the factored route agree (both prove the same statement). -/
example (I : Input) (q : Question) (b : Option Nat) (v : Verdict) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) (h : (runPolar I q b).1 = .verdict v) : v = semanticAnswer I q :=
  run_sound I q b v ((Inquiry.run_eq_runPolar I q b hwf hq).trans h)

end Cascade.CE22
