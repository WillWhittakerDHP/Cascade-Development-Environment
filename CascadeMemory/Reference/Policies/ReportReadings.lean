import Cascade.Reference.Evaluator
import Cascade.Supply

/-!
# Accepting some reports of a source, and reading a report both ways

What a report requires under a policy is a formula (`reportFml`), so a report can be accepted by itself, as a
constraint, whatever its source's policy is.  Accepting some reports in this way admits the interpretations in which
those hold (`accept_admissible`).  Constraining by the formula and by its negation gives the accepted and the rejected
family of `Supply.Frame`, and the evaluator returns the semantic verdict for both inputs (`run_both_readings`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Policies

/-- What `r` requires under `p`, as a formula. -/
def reportFml (r : Report) : Policy → Fml
  | .record => .tt
  | .ifDenotes => .or (.not (.denotes (.d r.desc))) (.attrIs r.attr (.d r.desc) r.claim)
  | .strict => .attrIs r.attr (.d r.desc) r.claim

/-- The input with further constraints. -/
def require (I : InputA) (φs : List Fml) : InputA := { I with constraints := φs ++ I.constraints }

variable {A : Atoms} {I : InputA}

theorem fsemA_reportFml {n : ℕ} {W : World} {L : List Law} (r : Report) (p : Policy) :
    fsemA A n W L [] (reportFml r p) ↔ reportHolds W r p := by
  cases p <;> cases h : W.ref r.desc <;> simp [reportFml, fsemA, reportHolds, Tm.eval, h]

theorem require_admissible {φs : List Fml} {W : World} :
    AdmissibleA A (require I φs) W ↔ AdmissibleA A I W ∧ ∀ φ ∈ φs, fsemA A I.nDesc W I.laws [] φ :=
  ⟨fun h => ⟨⟨h.dom, h.exist, fun c hc => h.cons c (List.mem_append_right _ hc), h.rep⟩,
    fun φ hφ => h.cons φ (List.mem_append_left _ hφ)⟩,
   fun ⟨h, hφ⟩ => ⟨h.dom, h.exist, fun c hc => (List.mem_append.1 hc).elim (hφ c) (h.cons c), h.rep⟩⟩

theorem accept_admissible {cs : List (Report × Policy)} {W : World} :
    AdmissibleA A (require I (cs.map fun c => reportFml c.1 c.2)) W ↔
      AdmissibleA A I W ∧ ∀ c ∈ cs, reportHolds W c.1 c.2 := by
  simp only [require_admissible, List.forall_mem_map, fsemA_reportFml]

theorem fmlOK_require {φs : List Fml} : Supplied.fmlOK (require I φs) = Supplied.fmlOK I := by
  funext w n dep φ
  induction φ generalizing dep <;> simp only [Supplied.fmlOK, *] <;> rfl

theorem run_both_readings (D : Decider) (r : Report) (p : Policy) (q : Question)
    (hwf : Supplied.checkWF I D.wholes = true) (hr : r.desc < I.nDesc) (hq : Supplied.checkQ I D.wholes q = true) :
    let F : Supply.Frame World (Report × Policy) := ⟨{W | AdmissibleA D.toAtoms I W}, []⟩
    let c : Report × Policy → World → Prop := fun x W => reportHolds W x.1 x.2
    {W | AdmissibleA D.toAtoms (require I [reportFml r p]) W} = F.accepted c (r, p) ∧
      {W | AdmissibleA D.toAtoms (require I [.not (reportFml r p)]) W} = F.rejected c (r, p) ∧
      ∀ φ ∈ [reportFml r p, .not (reportFml r p)], Supplied.run (require I [φ]) D (.polar q) none =
        .verdict (semanticAnswerA D.toAtoms (require I [φ]) q) := by
  refine ⟨?_, ?_, fun φ hφ => Supplied.run_eq_semanticAnswerA _ D D.decides_toAtoms q ?_ ?_⟩
  · ext W; simp [require_admissible, fsemA_reportFml, Supply.Frame.accepted, Family.restrict]
  · ext W; simp [require_admissible, fsemA, fsemA_reportFml, Supply.Frame.rejected, Family.restrict]
  · have h : Supplied.fmlOK I D.wholes I.laws.length 0 φ = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl <;> cases p <;> simp [reportFml, Supplied.fmlOK, Supplied.tmOK, hr]
    simp only [Supplied.checkWF, fmlOK_require] at hwf ⊢
    simp only [require, List.singleton_append, List.all_cons, h, Bool.true_and]
    exact hwf
  · rw [Supplied.checkQ, fmlOK_require]; exact hq

end Cascade.Reference.Policies
