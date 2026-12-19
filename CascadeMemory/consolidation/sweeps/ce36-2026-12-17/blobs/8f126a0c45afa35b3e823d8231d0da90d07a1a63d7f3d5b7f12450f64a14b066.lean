import Cascade.Pipeline

/-! CE-22 experimenter-1: soundness of the reference solver stage needs only acyclicity. -/

namespace CE22X1
open Cascade Cascade.Reference

/-- `runPolar` (ordering, solving, classification), without the `checkWF` / `checkQ` gates of
`Reference.run`: every verdict is the semantic answer, assuming only `acyclicCheck`. -/
theorem runPolar_sound_of_acyclic (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (hc : I.org.H.acyclicCheck = true) (h : (runPolar I q budget).1 = .verdict v) :
    v = semanticAnswer I q := by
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

end CE22X1
