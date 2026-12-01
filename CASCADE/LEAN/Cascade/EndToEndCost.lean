import Cascade.Pipeline
import Cascade.Cost

/-!
# Cascade.EndToEndCost — the formal cost bound of the reference evaluator's search

`Reference.boundPolar I q` is computed from the input and question only (ordering, domains,
constraints, frontier sequence; no states).  `Reference.runPolar_ops_le`: whenever the reference search
returns a verdict, the operation counter it reports is at most `Reference.boundPolar I q`.
-/

namespace Cascade.Reference
open G Frontier Frontier.Problem

/-- The explicit cost expression for the ordering the procedure actually uses. -/
def boundPolar (I : Input) (q : Question) : Nat :=
  let vsF := chooseOrder I q
  let pbF := I.problemWith2 q vsF
  let pmap := posMap vsF
  let posF : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pbF.annotate posF)
  let lastF : GV → Nat := fun u => lmap.getD u 0
  if fastOK pbF (I.allVars2 q) posF lastF then
    costBound pbF lastF 0 (pbF.sortedAnnot posF) pbF.vars []
  else
    let vsS := (I.allVars2 q).dedup
    let pbS := I.problemWith2 q vsS
    let posS := slowPos vsS
    let lastS := slowLast pbS posS
    costBound pbS lastS 0 (pbS.sortedAnnot posS) pbS.vars []

theorem finishRun_ops {budget res st v} (h : (finishRun budget res st).1 = .verdict v) :
    ∃ F S ops mx, res = .done F S ops mx ∧ (finishRun budget res st).2 = st ops mx := by
  obtain ⟨F, S, ops, mx, hres, _⟩ := finishRun_fst_verdict h
  exact ⟨F, S, ops, mx, hres, by rw [hres]; rfl⟩

/-- **Formal end-to-end cost theorem** (frontier phase). -/
theorem runPolar_ops_le (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : (runPolar I q budget).1 = .verdict v) : (runPolar I q budget).2.ops ≤ boundPolar I q := by
  simp only [runPolar, boundPolar] at h ⊢
  split at h
  · rename_i hfast
    simp only [hfast, ite_true]
    obtain ⟨F, S, ops, mx, hres, hst⟩ := finishRun_ops h
    rw [hst]
    exact run_ops_le _ (posOK_of_fastOK hfast (allVars2_cover I q)) hres
  · rename_i hfast
    simp only [hfast, Bool.false_eq_true, ite_false]
    obtain ⟨F, S, ops, mx, hres, hst⟩ := finishRun_ops h
    rw [hst]
    exact run_ops_le _ (posOK_slow _ (List.nodup_dedup _) _ _ _
      (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I q c hc' u hu))) hres

/-- The same bound for `Reference.runStats`. -/
theorem runStats_ops_le (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (hwf : I.checkWF = true) (hq : I.checkQ q = true)
    (h : (runStats I (.polar q) budget).1 = .verdict v) :
    (runStats I (.polar q) budget).2.ops ≤ boundPolar I q := by
  simp only [runStats, hwf, hq, ite_true] at h ⊢
  exact runPolar_ops_le I q budget v h

end Cascade.Reference
