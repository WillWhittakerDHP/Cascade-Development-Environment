import CascadeMemory.Reference.Evaluator.ClosureCost
import Combined.Public
import Cascade.Answer.Organizations

/-!
# Admission counted on the searching routes

Admission on the polar, `which` and listed-organization routes is `Cascade.Input.checkWF` and a scope check of the
question.  `admissionC` takes the same decision through the tabulated check `Combined.Public.wfC` (`admissionC_val`)
within `admissionBound` (`admissionC_work_le`).  With it each route's total covers the check of the input, the scope
check of the question and the searches (`polar_work_le`, `which_work_le`, `organizations_work_le`).

The totals leave out, for listed organizations, the port test of `Cascade.Alternatives.runF` and the combining of the
verdicts, and for `which` the joining of the statuses into one answer.  Each total adds steps of two cost models, that
of `Ops.Costed` for admission and the operations of the frontier search.  Grounding and the choice of a variable order
are in neither.
-/

set_option autoImplicit false

namespace Cascade.Ops.CountedAdmission

open Combined.Public Combined.CostP Alternatives Reference ClosureCost
open _root_.Ops (Costed tabC lengthC)
open _root_.Inquiry (withWhich whichQ whichOK closureRunW)

/-- The tabulated check of `I` and the scope check of the formulas `φs` with `dep` free variables, on one table of the
organization, which is charged. -/
def admissionC (dep : ℕ) (I : Input) (φs : List Fml) : Costed Bool :=
  let t := tabC I.org
  let w := wfC I t.val
  let l := lengthC I.laws
  let s := allP (fmlOKP I l.val dep) φs
  ⟨w.val && s.val, t.work + w.work + l.work + s.work + 1⟩

theorem admissionC_val (dep : ℕ) (I : Input) (φs : List Fml) :
    (admissionC dep I φs).val = (I.checkWF && φs.all (I.fmlOK I.laws.length dep)) := by
  simp [admissionC, wfC_val, fmlOKP_val, lengthC]

/-- A bound on the steps of `admissionC`: reading the organization, `Combined.Public.wfE`, and the scope check. -/
def admissionBound (I : Input) (φs : List Fml) : ℕ :=
  (tabC I.org).work + (wfE I.org.n (subTOf I.org.n (tabC I.org).val) (muMOf I.org.n (tabC I.org).val) I.cands.length
    I.reports.length I.constraints.length (I.constraints.map Fml.size).sum I.laws.length (lawTOf I)).eval +
  I.laws.length + (φs.map Fml.size).sum * (I.laws.length + 8) + φs.length + 3

theorem admissionC_work_le (dep : ℕ) (I : Input) (φs : List Fml) :
    (admissionC dep I φs).work ≤ admissionBound I φs := by
  have h1 := wfC_work_le I
  have h2 := allP_work_le_sum (fmlOKP I I.laws.length dep) φs
  have h3 : (φs.map fun φ => (fmlOKP I I.laws.length dep φ).work).sum ≤
      (φs.map fun φ => φ.size * (I.laws.length + 8)).sum :=
    List.sum_le_sum fun φ _ => fmlOKP_work_le I _ dep φ
  rw [List.sum_map_mul_right] at h3
  simp only [admissionC, admissionBound, lengthC]
  omega

theorem polar_work_le {I : Input} {q : Question} {b : Option ℕ} {v : Verdict} (h : run I (.polar q) b = .verdict v) :
    (admissionC 0 I [q.presup, q.body]).val = true ∧
    (admissionC 0 I [q.presup, q.body]).work + (runStats I (.polar q) b).2.ops ≤
      admissionBound I [q.presup, q.body] + boundPolar I q := by
  have ⟨hw, hq⟩ : I.checkWF = true ∧ I.checkQ q = true := by
    unfold run runStats at h
    dsimp only at h
    split_ifs at h; simp_all
  refine ⟨by simpa [admissionC_val, hw, Input.checkQ] using hq, ?_⟩
  exact Nat.add_le_add (admissionC_work_le ..) (runStats_ops_le I q b v hw hq h)

theorem which_work_le {I : Input} {κ p : Fml} {b w : Option ℕ}
    (h : ∀ x < I.nDesc, ∃ v, (closureRunW (withWhich I κ p) (whichQ I x) b w).1 = .verdict v) :
    (admissionC 1 I [κ, p]).val = (I.checkWF && whichOK I κ p) ∧
    (admissionC 1 I [κ, p]).work +
        ((List.range I.nDesc).map fun x => (closureRunW (withWhich I κ p) (whichQ I x) b w).2).sum ≤
      admissionBound I [κ, p] +
        ((List.range I.nDesc).map fun x => closureBound (withWhich I κ p) (whichQ I x)).sum := by
  refine ⟨by simp [admissionC_val, whichOK], Nat.add_le_add (admissionC_work_le ..) (List.sum_le_sum fun x hx => ?_)⟩
  exact closureRunW_ops_le (h x (List.mem_range.1 hx)).choose_spec

theorem organizations_work_le {I : Input} {q : Question} {Os : List Org} {b : Option ℕ}
    (h : ∀ O ∈ Os, ∃ v, run (withOrg I O) (.polar q) b = .verdict v) :
    let adm := allP (fun O => admissionC 0 (withOrg I O) [q.presup, q.body]) Os
    adm.val = Os.all (fun O => (withOrg I O).checkWF && (withOrg I O).checkQ q) ∧
    adm.work + (Os.map fun O => (runStats (withOrg I O) (.polar q) b).2.ops).sum ≤
      (Os.map fun O => admissionBound (withOrg I O) [q.presup, q.body] + boundPolar (withOrg I O) q).sum +
        Os.length + 1 := by
  refine ⟨by simp [admissionC_val, Input.checkQ], ?_⟩
  have h1 := allP_work_le_sum (fun O => admissionC 0 (withOrg I O) [q.presup, q.body]) Os
  have h2 := List.sum_le_sum fun O hO => (polar_work_le (h O hO).choose_spec).2
  rw [List.sum_map_add] at h2
  omega

end Cascade.Ops.CountedAdmission
