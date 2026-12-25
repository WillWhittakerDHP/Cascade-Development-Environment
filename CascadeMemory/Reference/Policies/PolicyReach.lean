import CascadeMemory.Reference.Policies.ReportReadings
import Cascade.Family

/-!
# What the three report policies can express

A policy is a way of accepting an answer (`accepted`): `record` accepts any, `ifDenotes` any but *no*, `strict` only
*yes*.  For a report the question is whether its attribute has the claimed value, asked if its description denotes
(`reportHolds_iff_accepted`).  With another presupposition `κ` in place of denotation the same three acceptances give a
statement with a scope `κ` of application, and each is a constraint of the language (`require_scoped`).

Under fixed policies further reports restrict the family (`added_reports`), so an answer once determined is never
replaced by another (`no_override`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Policies

open Cascade.Answer

variable {A : Atoms} {I : InputA}

/-- The answers a policy accepts. -/
def accepted : Policy → Ans → Prop
  | .record, _ => True
  | .ifDenotes, a => a ≠ .no
  | .strict, a => a = .yes

theorem reportHolds_iff_accepted (W : World) (r : Report) (p : Policy) :
    reportHolds W r p ↔ accepted p (answerOfA A I ⟨.denotes (.d r.desc), .attrIs r.attr (.d r.desc) r.claim⟩ W) := by
  cases p <;> cases h : W.ref r.desc <;> simp [reportHolds, accepted, answerOfA, fsemA, Tm.eval, h]

/-- What accepting `φ` under `p`, with scope `κ`, requires. -/
def scopedFml (κ φ : Fml) : Policy → Fml
  | .record => .tt
  | .ifDenotes => .or (.not κ) φ
  | .strict => .and κ φ

theorem require_scoped (κ φ : Fml) (p : Policy) (W : World) :
    AdmissibleA A (require I [scopedFml κ φ p]) W ↔ AdmissibleA A I W ∧ accepted p (answerOfA A I ⟨κ, φ⟩ W) := by
  rw [require_admissible, List.forall_mem_singleton]
  refine and_congr_right fun _ => ?_
  by_cases hκ : fsemA A I.nDesc W I.laws [] κ <;> by_cases hφ : fsemA A I.nDesc W I.laws [] φ <;>
    cases p <;> simp [scopedFml, accepted, answerOfA, fsemA, hκ, hφ]

theorem added_reports (rs : List Report) :
    {W | AdmissibleA A { I with reports := I.reports ++ rs } W} =
      Family.restrict {W | AdmissibleA A I W} fun W => ∀ r ∈ rs, reportHolds W r (I.policyOf r.source) :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.dom, h.exist, h.cons, fun r hr => h.rep r (List.mem_append_left _ hr)⟩,
      fun r hr => h.rep r (List.mem_append_right _ hr)⟩,
    fun h => ⟨h.1.dom, h.1.exist, h.1.cons, fun r hr => (List.mem_append.1 hr).elim (h.1.rep r) (h.2 r)⟩⟩

theorem no_override {X : Type} {q : World → X} {a b : X} (rs : List Report)
    (h : Field.Determined {W | AdmissibleA A I W} q a)
    (h' : Field.Determined {W | AdmissibleA A { I with reports := I.reports ++ rs } W} q b) : a = b := by
  rw [added_reports] at h'
  obtain ⟨W, hW⟩ := h'.1
  exact (h.2 W hW.1).symm.trans (h'.2 W hW)

end Cascade.Reference.Policies
