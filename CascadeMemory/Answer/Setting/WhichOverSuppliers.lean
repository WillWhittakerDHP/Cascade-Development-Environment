import Cascade.Answer.Which
import Cascade.Reference.VaryingEvaluator
import Cascade.Reference.Consequences

/-!
# A `which` answer over a declared family of suppliers

When the relations that a question reads come from one of several suppliers, the exact status of a description is taken
over the pairs of a supplier in the family and an interpretation admissible under it (`statusOver`).  Appending the
qualification and the body as a law makes it the verdict of one polar question over the family
(`semanticAnswerOver_whichQ`), provided the constraints call only laws that the input has.  So the evaluator over
supplier families, run once per description, returns the statuses whenever every run returns a verdict
(`whichOver_correct`); when it does is `Cascade.Supplied.runFamily_cases`.
-/

set_option autoImplicit false

namespace Cascade.Answer.WhichOverSuppliers

open Cascade Reference
open _root_.Inquiry (whichLaw)

variable (𝒜 : Set Atoms) (I : InputA) (κ p : Fml)

/-- Under the supplier `A`, description `x` satisfies the qualification and the body. -/
def Holds (A : Atoms) (W : World) (x : ℕ) : Prop :=
  fsemA A I.nDesc W I.laws [x] κ ∧ fsemA A I.nDesc W I.laws [x] p

open Classical in
/-- The status of `x` over the pairs of a supplier in `𝒜` and an interpretation admissible under it. -/
noncomputable def statusOver (x : ℕ) : Verdict :=
  .ofPoss ⟨decide (∃ A ∈ 𝒜, ∃ W, AdmissibleA A I W ∧ Holds I κ p A W x),
    decide (∃ A ∈ 𝒜, ∃ W, AdmissibleA A I W ∧ ¬ Holds I κ p A W x), false⟩

/-- Does the law appended to those of `I` hold of `x`? -/
def statusQ (I : InputA) (x : ℕ) : Question := ⟨.tt, .law I.laws.length [.d x]⟩

variable {𝒜 I κ p}

theorem semanticAnswerOver_whichQ (hc : ∀ c ∈ I.constraints, callsBelow I.laws.length c = true) (x : ℕ) :
    semanticAnswerOver 𝒜 (I.appendLaws [whichLaw κ p]) (statusQ I x) = statusOver 𝒜 I κ p x := by
  classical
  have ans (A : Atoms) (W : World) :
      answerOfA A (I.appendLaws [whichLaw κ p]) (statusQ I x) W = if Holds I κ p A W x then .yes else .no := by
    have hb : fsemA A I.nDesc W (I.laws ++ [whichLaw κ p]) [] (.law I.laws.length [.d x]) ↔
        Holds I κ p A W x := by
      rw [fsemA]
      split
      · rename_i lw h
        obtain rfl : whichLaw κ p = lw := by simpa using h
        simp [whichLaw, Holds, fsemA, Tm.eval]
      · rename_i h; simp at h
    simp only [answerOfA, statusQ, InputA.appendLaws, hb, fsemA, if_true]
  have adm (A : Atoms) (W : World) := admissibleA_appendLaws_iff A I [whichLaw κ p] hc W
  refine ofPoss_eq_of_has fun a => ?_
  rw [possSemOver_has]
  simp only [PossibleAnsOver, ans, adm]
  cases a <;> simp [Poss.has, ite_eq_iff]

/-- The evaluator over supplier families, once per description, with state allowance `b` and allowance `k` of open
entries; no answer if some run returns no verdict. -/
def whichOver (I : InputA) (F : SupplierFamily) (κ p : Fml) (b : Option ℕ) (k : ℕ) : Option WhichStatus :=
  (List.range I.nDesc).mapM fun x =>
    match Supplied.runFamily (I.appendLaws [whichLaw κ p]) F (.polar (statusQ I x)) b k with
    | some (.verdict v) => some (x, v)
    | _ => none

theorem whichOver_correct {F : SupplierFamily} {b : Option ℕ} {k : ℕ} {st : WhichStatus}
    (hc : ∀ c ∈ I.constraints, callsBelow I.laws.length c = true) (h : whichOver I F κ p b k = some st) :
    st = (List.range I.nDesc).map fun x => (x, statusOver F.denote I κ p x) := by
  unfold whichOver at h
  generalize List.range I.nDesc = l at h
  induction l generalizing st with
  | nil => simpa using h.symm
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e, he, t, ht, rfl⟩ := h
    split at he
    · rename_i v hv
      cases he
      rw [ih ht, List.map_cons, Supplied.runFamily_sound _ _ _ _ _ _ hv, semanticAnswerOver_whichQ hc]
    · cases he

end Cascade.Answer.WhichOverSuppliers
