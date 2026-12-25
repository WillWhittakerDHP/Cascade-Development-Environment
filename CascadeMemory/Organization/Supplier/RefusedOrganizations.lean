import Cascade.Examples.Organization
import CascadeMemory.FinHigraph.Descendants.Cyclic

/-!
# The generic evaluator on organizations that are refused

An organization's table gives every question the organization's verdict, whether or not containment is acyclic
(`semanticAnswer_tabulate`).  The evaluator of organizations and the generic evaluator at the organization's decider
return the same outcome exactly when the input is well formed and the question in scope (`run_eq_iff`).  Outside, the
first always refuses.  The second does not look at the form of the organization: if its own two checks pass, it returns
the semantic verdict when no budget is set (`run_decider`), for instance on a containment cycle
(`cycle_refused_and_answered`), where the trivial question is refused by the first and answered yes by the second
(`cycle_trivial_yes`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Refused
open Cascade.Reference Organization.Supplier FinHigraph.Descendants

theorem semanticAnswer_tabulate (I : Input) (q : Question) :
    semanticAnswerA (tabulate I.org (relevantKeys I.toA q) I.toA.candBearers).toAtoms I.toA q = semanticAnswer I q := by
  rw [Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congr fun k hk b hb => ?_
  rw [← decider_decides I.org k b]
  simp [tabulate, AtomTable.toAtoms, hk, hb]

theorem run_eq_iff (I : Input) (q : Question) (budget : Option ℕ) :
    Reference.run I (.polar q) budget = Supplied.run I.toA I.org.decider (.polar q) budget ↔
      I.checkWF = true ∧ I.checkQ q = true := by
  refine ⟨fun h => ?_, fun h => run_eq I q budget h.1 h.2⟩
  have hn := Supplied.runPolar_not_unsupported I.toA I.org.decider q budget
  simp only [Reference.run, Reference.runStats, Supplied.run, Supplied.runStats, ← checkQ_eq] at h
  cases hw : I.checkWF <;> cases hq : I.checkQ q <;> cases hs : Supplied.checkWF I.toA I.org.decider.wholes <;>
    simp [hw, hq, hs, (hn _).symm] at h ⊢

theorem run_decider (I : Input) (q : Question) (hwf : Supplied.checkWF I.toA I.org.n = true)
    (hq : I.checkQ q = true) : Supplied.run I.toA I.org.decider (.polar q) none = .verdict (semanticAnswer I q) := by
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.run_eq_semanticAnswerA _ _ (decider_decides I.org) q hwf (checkQ_eq I q ▸ hq)

/-- No descriptions, over two blobs that contain each other. -/
def cycle : Input := ⟨0, [], ⟨2, Examples.Organization.Hcyc, fun _ => []⟩, [], [], [], []⟩

theorem cycle_refused_and_answered {q : Question} (hq : cycle.checkQ q = true) :
    (∃ s, Reference.run cycle (.polar q) none = .unsupported (.malformed s)) ∧
      Supplied.run cycle.toA cycle.org.decider (.polar q) none = .verdict (semanticAnswer cycle q) :=
  ⟨Reference.run_malformed_reason _ _ _ (by decide), run_decider _ _ (by decide) hq⟩

theorem cycle_trivial_yes : cycle.checkQ ⟨.tt, .tt⟩ = true ∧
    (∃ s, Reference.run cycle (.polar ⟨.tt, .tt⟩) none = .unsupported (.malformed s)) ∧
      Supplied.run cycle.toA cycle.org.decider (.polar ⟨.tt, .tt⟩) none = .verdict (.determined .yes) := by
  have hW : Admissible cycle ⟨fun _ => none, fun _ => true, fun _ _ => true⟩ :=
    ⟨by simp [cycle, Input.candOf], by simp [cycle], by simp [cycle], by simp [cycle]⟩
  have h (a : Ans) : PossibleAns cycle ⟨.tt, .tt⟩ a ↔ a = .yes :=
    ⟨fun ⟨_, _, e⟩ => by simpa [answerOf, fsem] using e.symm, fun e => ⟨_, hW, by simp [e, answerOf, fsem]⟩⟩
  have hs : semanticAnswer cycle ⟨.tt, .tt⟩ = .determined .yes := by
    simp [semanticAnswer, possSem, h, Verdict.ofPoss]
  exact ⟨by decide, hs ▸ cycle_refused_and_answered (by decide)⟩

end Cascade.Organization.Refused
