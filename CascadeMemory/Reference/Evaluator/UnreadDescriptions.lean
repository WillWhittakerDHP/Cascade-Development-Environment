import Cascade.Examples.Supplied
import Mathlib.Data.List.Perm.Subperm

/-!
# The reference evaluator works through every declared description

Its search takes a step for each variable, and every declared description is a variable, so the counted work of an
unbudgeted run is at least the number of descriptions, whatever the question reads (`nDesc_le_ops`).  Over the inputs
`free n` the question whether description 0 denotes keeps its verdict while that work grows without bound (`free_open`).
-/

set_option autoImplicit false

namespace Cascade.Supplied
open Reference G Frontier Frontier.Problem

theorem length_le_loop_ops (pb : Problem) (last : GV → ℕ) : ∀ (vs : List GV) (i : ℕ) (pend : List (G × ℕ)) (F : List GV)
    (S : List (List ℕ)) (ops mx : ℕ) (st : ℕ → ℕ → Stats), (∀ o m, (st o m).ops = o) →
    ops + vs.length ≤ (finishRun none (pb.loop last none i pend vs F S ops mx) st).2.ops
  | [], _, _, _, _, _, _, _, h => by simp [loop, finishRun, h]
  | v :: vs, i, pend, F, S, ops, mx, st, h => by
    rw [loop]
    refine le_trans ?_ (length_le_loop_ops pb last vs _ _ _ _ _ _ st h)
    simp only [step, List.length_cons]
    omega

theorem nDesc_le_ops (I : InputA) (D : Decider) (q : Question) (hwf : checkWF I D.wholes = true)
    (hq : checkQ I D.wholes q = true) : I.nDesc ≤ (runStats I D (.polar q) none).2.ops := by
  have key {vs : List GV} (h : ∀ u ∈ allVars2 I D q, u ∈ vs) : I.nDesc ≤ vs.length := by
    have hn : (refVars I).Nodup := List.nodup_range.map fun _ _ => by simp
    simpa [refVars] using (List.subperm_of_subset hn fun u hu => h u (by simp [allVars2, hu])).length_le
  simp only [runStats, hwf, hq, if_true, runPolar]
  split
  · rename_i hf
    exact (key (fastOK_cover hf)).trans
      (by simpa [Problem.run, problemWith2] using length_le_loop_ops _ _ _ _ _ _ _ 0 1 _ fun _ _ => rfl)
  · exact (key fun u hu => List.mem_dedup.2 hu).trans
      (by simpa [Problem.run, problemWith2] using length_le_loop_ops _ _ _ _ _ _ _ 0 1 _ fun _ _ => rfl)

/-- `n + 1` descriptions, each of bearer 0 or of nothing, with no evidence. -/
def free (n : ℕ) : InputA := ⟨n + 1, List.replicate (n + 1) [some 0, none], [], [], [], []⟩

theorem free_open (D : Decider) (n : ℕ) : let q : Question := ⟨.tt, .denotes (.d 0)⟩
    run (free n) D (.polar q) none = .verdict (.underdetermined ⟨true, true, false⟩) ∧
      n < (runStats (free n) D (.polar q) none).2.ops := by
  have hwf : checkWF (free n) D.wholes = true := by simp [checkWF, free]
  have hq : checkQ (free n) D.wholes ⟨.tt, .denotes (.d 0)⟩ = true := by simp [checkQ, free, fmlOK, tmOK]
  refine ⟨?_, nDesc_le_ops _ D _ hwf hq⟩
  have adm (r : Option ℕ) (hr : r ∈ [some 0, none]) :
      AdmissibleA D.toAtoms (free n) ⟨fun d => if d = 0 then r else none, fun _ => true, fun _ _ => true⟩ := by
    refine ⟨fun d => ?_, by simp, by simp [free], by simp [free]⟩
    by_cases hd : d < n + 1 <;> by_cases h0 : d = 0 <;> simp_all [free, InputA.candOf, List.getD]
  rw [run_eq_semanticAnswerA _ _ D.decides_toAtoms _ hwf hq, Examples.Supplied.verdict_of ⟨true, true, false⟩]
  · rfl
  · rintro (_ | _ | _)
    · exact iff_of_true rfl ⟨_, adm (some 0) (by simp), by simp [answerOfA, fsemA, Tm.eval]⟩
    · exact iff_of_true rfl ⟨_, adm none (by simp), by simp [answerOfA, fsemA]⟩
    · exact iff_of_false (by simp [Poss.has]) fun ⟨W, _, h⟩ => by simp [answerOfA, fsemA] at h; split at h <;> cases h

end Cascade.Supplied
