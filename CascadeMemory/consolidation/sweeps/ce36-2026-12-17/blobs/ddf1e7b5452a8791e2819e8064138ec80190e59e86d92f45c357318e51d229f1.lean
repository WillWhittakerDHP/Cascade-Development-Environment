import Organization.Supplier

namespace CE22
open Cascade Cascade.Reference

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

theorem runPolar_sound_generic (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (budget : Option Nat) (v : Verdict) (h : (Reference.runPolar I q budget).1 = .verdict v) :
    v = semanticAnswer I q := by
  rw [Organization.Supplier.runPolar_eq] at h
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.runPolar_sound I.toA I.org.decider (Org.decider_decides I.org hc) q budget v h

theorem run_sound_generic (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : Reference.run I (.polar q) budget = .verdict v) : v = semanticAnswer I q := by
  simp only [Reference.run, Reference.runStats] at h
  split at h
  · rename_i hwf
    split at h
    · exact runPolar_sound_generic I q (checkWF_acyclic hwf) budget v h
    · simp at h
  · simp at h

end CE22
