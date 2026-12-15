import Cascade.Pipeline

/-!
# CE-22 — what `Cascade.Reference.run_sound` actually needs

Three small results that make the architecture of `Reference.run_sound` explicit.

1. `runPolar_sound_of_acyclic` — the search-and-classify stage (`Reference.runPolar`) is sound
   for **every** input whose organisation passes `acyclicCheck`, whatever the question (no
   `checkQ`), whatever the rest of `checkWF`, whatever the budget.
2. `runPolar_eq_of_acyclic` — unbudgeted, it returns exactly `semanticAnswer` under the same
   single hypothesis.
3. `run_polar_verdict_iff` — the public evaluator returns a verdict exactly when both gates pass
   and `runPolar` returns that verdict.  Hence `run_sound` factors as
   *gate* (`checkWF`, `checkQ`) ∘ *core* (`runPolar_sound_of_acyclic`), and of the gates only
   the acyclicity conjunct of `checkWF` is used for soundness.
-/

namespace CE22
open Cascade Cascade.Reference

/-- Soundness of the solving core under acyclicity alone. -/
theorem runPolar_sound_of_acyclic (I : Input) (q : Question)
    (hc : I.org.H.acyclicCheck = true) (budget : Option Nat) (v : Verdict)
    (h : (runPolar I q budget).1 = .verdict v) : v = semanticAnswer I q := by
  simp only [runPolar] at h
  split at h
  · rename_i hfast
    obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fastOK_cover hfast)
      (posOK_of_fastOK hfast (allVars2_cover I q)) hres
  · obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fun u hu => List.mem_dedup.mpr hu)
      (posOK_slow _ (List.nodup_dedup _) _ _ _
        (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I q c hc' u hu))) hres

/-- Unbudgeted, the solving core always returns some verdict (no hypothesis at all). -/
theorem runPolar_none_verdict (I : Input) (q : Question) :
    ∃ v, (runPolar I q none).1 = .verdict v := by
  simp only [runPolar]
  split
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩

/-- Exactness of the solving core under acyclicity alone. -/
theorem runPolar_eq_of_acyclic (I : Input) (q : Question)
    (hc : I.org.H.acyclicCheck = true) :
    (runPolar I q none).1 = .verdict (semanticAnswer I q) := by
  obtain ⟨v, hv⟩ := runPolar_none_verdict I q
  rw [hv, runPolar_sound_of_acyclic I q hc none v hv]

/-- The public evaluator's verdicts are exactly the core's verdicts behind the two gates. -/
theorem run_polar_verdict_iff (I : Input) (q : Question) (b : Option Nat) (v : Verdict) :
    run I (.polar q) b = .verdict v ↔
      I.checkWF = true ∧ I.checkQ q = true ∧ (runPolar I q b).1 = .verdict v := by
  simp only [run, runStats]
  by_cases hwf : I.checkWF = true
  · by_cases hq : I.checkQ q = true
    · simp [hwf, hq]
    · simp [hwf, hq]
  · simp [hwf]

/-- `run_sound` re-derived through the factorisation (gate ∘ core). -/
theorem run_sound' (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (h : run I (.polar q) b = .verdict v) : v = semanticAnswer I q := by
  obtain ⟨hwf, -, hcore⟩ := (run_polar_verdict_iff I q b v).mp h
  exact runPolar_sound_of_acyclic I q (checkWF_acyclic hwf) b v hcore

/-- The `checkQ` gate is not needed for exactness of the core: on a well-formed input,
an out-of-scope question still has its semantic answer computed by `runPolar`;
`run` declines it by policy, not because the core would be wrong. -/
theorem outOfScope_core_exact (I : Input) (q : Question) (hwf : I.checkWF = true)
    (_hq : I.checkQ q = false) :
    run I (.polar q) none ≠ .verdict (semanticAnswer I q) ∧
      (runPolar I q none).1 = .verdict (semanticAnswer I q) := by
  refine ⟨?_, runPolar_eq_of_acyclic I q (checkWF_acyclic hwf)⟩
  intro h
  obtain ⟨-, hq', -⟩ := (run_polar_verdict_iff I q none _).mp h
  simp_all

end CE22
