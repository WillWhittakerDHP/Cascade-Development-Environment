-- Independent critic probe for COMMISSIONS/B3-A01/degrees (first draft, commit 935a024). Kept as evidence; see CRITIC.md.
import Cascade.Reference
import Cascade.Reference.Varying
import Cascade.Reference.Consequences
import Cascade.Assembly
import COMMISSIONS.«B3-A01».degrees.Attribution
import COMMISSIONS.«B3-A01».degrees.StateOperations
import Cascade.Examples.Inference

open CascadeResearch.Degrees (noAtoms)
open CascadeResearch.StateOps (mirrors post)


open Cascade Cascade.Reference

namespace CriticProbe

-- (P1) law reading is evidence reading under a restricted transition relation: the "kind" is absorbable into step.
-- This is `CascadeResearch.StateOps.law_is_evidence_under_restricted_step` of `StateOperations.lean` (stated
-- there with `lawNext step L Γ`, which is `post step Γ ∩ L`), where it is declared once.

-- (P2) Organization varies within ONE admissible family of situations (Varying semantics),
-- and is constrained jointly with attributes by a constraint mentioning an atom.
-- (The supplier with no atoms is `CascadeResearch.Degrees.noAtoms`.)
def A1 : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun b Y ℓ => b = 0 ∧ Y = 7 ∧ ℓ = 1⟩
-- constraint: d0 reaches whole 7 within 1 step  iff  attribute 3 of d0 is true
def I : InputA := ⟨1, [[some 0]], [], [], [.or (.and (.reaches (.d 0) 7 1) (.attrIs 3 (.d 0) true))
   (.and (.not (.reaches (.d 0) 7 1)) (.attrIs 3 (.d 0) false))], []⟩
def q : Question := ⟨.tt, .reaches (.d 0) 7 1⟩

theorem adm1 : AdmissibleA A1 I (Cascade.Examples.Inference.wV true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [Cascade.Examples.Inference.wV, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; left; simp [Cascade.Examples.Inference.wV, A1, Tm.eval]
  · intro r hr; simp [I] at hr
theorem adm0 : AdmissibleA noAtoms I (Cascade.Examples.Inference.wV false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [Cascade.Examples.Inference.wV, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; right; simp [Cascade.Examples.Inference.wV, noAtoms, Tm.eval]
  · intro r hr; simp [I] at hr
-- Both answers possible over the family {noAtoms, A1}: organization open within one admissible family.
theorem org_open : PossibleAnsOver {noAtoms, A1} I q .yes ∧ PossibleAnsOver {noAtoms, A1} I q .no := by
  refine ⟨⟨A1, by simp, Cascade.Examples.Inference.wV true, adm1, ?_⟩, ⟨noAtoms, by simp, Cascade.Examples.Inference.wV false, adm0, ?_⟩⟩
  · simp [answerOfA, q, fsemA, Cascade.Examples.Inference.wV, A1, Tm.eval]
  · simp [answerOfA, q, fsemA, Cascade.Examples.Inference.wV, noAtoms, Tm.eval]
-- ... and the "observation of organization" (attr 3 reported) settles it: excluding the (A1, false) pairing.
theorem coupled : ¬ AdmissibleA A1 I (Cascade.Examples.Inference.wV false) := by
  intro h; have := h.cons _ (List.mem_singleton_self _); simp only [fsemA] at this; simp [Cascade.Examples.Inference.wV, A1, Tm.eval, I] at this

-- (P3) The coref separation at the verdict level for an actual input.
-- This is `CascadeResearch.Degrees.coref_open` (with `twinInput`, `corefQ`, `twin_admitted`) of
-- `Attribution.lean`, where it is declared once.

-- (P4) the law reading is not vacuously "determined yes": nonempty.
theorem law_nonempty : (true, true) ∈ post (fun (_ : Bool × Bool) => Set.univ) (Set.univ ∩ mirrors) ∩ mirrors :=
  ⟨⟨(true,true), ⟨trivial, rfl⟩, trivial⟩, rfl⟩

end CriticProbe
