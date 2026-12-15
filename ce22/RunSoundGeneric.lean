import Organization.Supplier
import ce22.RunSoundCore

/-!
# CE-22 — `run_sound` re-derived from the supplier-generic evaluator

The release re-derives the *unbudgeted equality* `run_eq_semanticAnswer` from the generic
evaluator (`Organization.Supplier.run_eq_semanticAnswer_generic`), but not the *budgeted
soundness* `run_sound`.  Here it is, from
`Cascade.Supplied.runPolar_sound` (generic search soundness at any decider that decides its atoms),
`Organization.Supplier.runPolar_eq` (the higraph solving stage *is* the generic one at
`I.org.decider`), `Cascade.Org.decider_decides` (that decider decides `I.org.atoms` on acyclic
organisations) and `Organization.Atoms.semanticAnswer_eq` (the two declarative answers agree).

It uses none of `Cascade.compile_correct`, `Input.ground_iff_semantic`,
`Input.ground2_iff_semantic` or `Reference.runPolar_ordering`: the higraph-specific half of the
reference proof is redundant given the generic development.
-/

namespace CE22
open Cascade Cascade.Reference

theorem runPolar_sound_generic (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (b : Option Nat) (v : Verdict) (h : (runPolar I q b).1 = .verdict v) :
    v = semanticAnswer I q := by
  rw [Organization.Supplier.runPolar_eq] at h
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.runPolar_sound I.toA I.org.decider (Org.decider_decides I.org hc) q b v h

theorem run_sound_generic (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (h : run I (.polar q) b = .verdict v) : v = semanticAnswer I q := by
  obtain ⟨hwf, -, hcore⟩ := (run_polar_verdict_iff I q b v).mp h
  exact runPolar_sound_generic I q (checkWF_acyclic hwf) b v hcore

end CE22
