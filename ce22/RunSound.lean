import Organization.Supplier

/-!
# CE-22: structural facts about `Cascade.Reference.run_sound`

Checked against release 1.0.1.  Nothing here changes the release; these are probes.

1. `runPolar_sound`: the solving stage of the reference evaluator is sound under the single
   hypothesis `I.org.H.acyclicCheck = true`, with no `checkQ`, no other conjunct of `checkWF`,
   and any budget.  (Pipeline's own development, re-assembled.)
2. `runPolar_sound_generic`: the same statement, proved *only* through the generic evaluator
   (`Supplied.runPolar_sound`), the stage equality `Organization.Supplier.runPolar_eq`, the
   decider certificate `Org.decider_decides` and `Organization.Atoms.semanticAnswer_eq`, i.e.
   without `Input.ground2_iff_semantic`, `Reference.runPolar_ordering` or `Cascade.compile_correct`.
3. `run_sound_generic`: `Cascade.Reference.run_sound` re-derived from (2).
4. `runAcyclicOnly`: an evaluator that validates nothing but acyclicity is still sound
   (`runAcyclicOnly_sound`): the other validations serve completeness / refusal, not soundness.
-/

namespace CE22
open Cascade Cascade.Reference

/-- Solving-stage soundness of the reference evaluator from acyclicity alone. -/
theorem runPolar_sound (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (budget : Option Nat) (v : Verdict) (h : (Reference.runPolar I q budget).1 = .verdict v) :
    v = semanticAnswer I q := by
  simp only [Reference.runPolar] at h
  split at h
  · rename_i hfast
    obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fastOK_cover hfast)
      (posOK_of_fastOK hfast (allVars2_cover I q)) hres
  · obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
    exact runPolar_ordering I q hc _ (fun u hu => List.mem_dedup.mpr hu)
      (posOK_slow _ (List.nodup_dedup _) _ _ _
        (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I q c hc' u hu))) hres

/-- The same, through the generic (supplier-parametric) evaluator only. -/
theorem runPolar_sound_generic (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (budget : Option Nat) (v : Verdict) (h : (Reference.runPolar I q budget).1 = .verdict v) :
    v = semanticAnswer I q := by
  rw [Organization.Supplier.runPolar_eq] at h
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.runPolar_sound I.toA I.org.decider (Org.decider_decides I.org hc) q budget v h

/-- `Cascade.Reference.run_sound`, re-derived from the generic route. -/
theorem run_sound_generic (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : Reference.run I (.polar q) budget = .verdict v) : v = semanticAnswer I q := by
  simp only [Reference.run, Reference.runStats] at h
  split at h
  · rename_i hwf
    split at h
    · exact runPolar_sound_generic I q (checkWF_acyclic hwf) budget v h
    · simp at h
  · simp at h

/-- An evaluator that validates only acyclicity. -/
def runAcyclicOnly (I : Input) (q : Question) (budget : Option Nat) : Outcome :=
  if I.org.H.acyclicCheck then (Reference.runPolar I q budget).1
  else .unsupported (.malformed "cyclic organization")

/-- It is still sound: `checkQ` and the remaining conjuncts of `checkWF` are not needed for
soundness of the verdicts that are returned. -/
theorem runAcyclicOnly_sound (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : runAcyclicOnly I q budget = .verdict v) : v = semanticAnswer I q := by
  unfold runAcyclicOnly at h
  split at h
  · rename_i hc
    exact runPolar_sound I q hc budget v h
  · simp at h

/-- The two soundness proofs of the solving stage agree in statement (sanity: both elaborate
against the same type). -/
example : @runPolar_sound = @runPolar_sound_generic := rfl

end CE22
