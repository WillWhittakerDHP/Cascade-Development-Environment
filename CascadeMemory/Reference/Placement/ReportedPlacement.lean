import CascadeMemory.Reference.Supplier.NoAtoms
import CascadeMemory.Reference.Tokens.Identification

/-!
# Reports and placement

A report reads the value of an attribute and no structural atom.  So two suppliers under which each constraint has the
same truth value at an interpretation both admit it or both exclude it, whatever is reported and under whatever policy
(`admissibleA_supplier_irrel`).  A report can exclude a supplier through a constraint that ties a structural atom to the
reported attribute (`report_excludes_supplier`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.Reference.Supplier (noAtoms)
open Cascade.Reference.Tokens (Aat)

theorem admissibleA_supplier_irrel {A A' : Atoms} {I : InputA} {W : World}
    (h : ∀ c ∈ I.constraints, fsemA A I.nDesc W I.laws [] c ↔ fsemA A' I.nDesc W I.laws [] c) :
    AdmissibleA A I W ↔ AdmissibleA A' I W :=
  ⟨fun hW => ⟨hW.dom, hW.exist, fun c hc => (h c hc).1 (hW.cons c hc), hW.rep⟩,
    fun hW => ⟨hW.dom, hW.exist, fun c hc => (h c hc).2 (hW.cons c hc), hW.rep⟩⟩

/-- Description 0 denotes bearer 0; if that bearer has attribute 0, it is a constituent of whole 0; the given reports
are read strictly. -/
def linked (rs : List Report) : InputA :=
  ⟨1, [[some 0]], rs, [(0, .strict)], [.or (.not (.attrIs 0 (.d 0) true)) (.constituent 0 (.d 0))], []⟩

theorem report_excludes_supplier :
    (∃ W, AdmissibleA noAtoms (linked []) W) ∧
    (∀ W, ¬ AdmissibleA noAtoms (linked [⟨0, 0, 0, true⟩]) W) ∧
    ∃ W, AdmissibleA (Aat 0) (linked [⟨0, 0, 0, true⟩]) W := by
  have dom : ∀ d, (if d = 0 then some 0 else none : Option Nat) ∈ (linked []).candOf d := by
    rintro (_ | d) <;> simp [linked, InputA.candOf]
  refine ⟨⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩, dom, by simp, ?_,
      by simp [linked]⟩, fun W h => ?_,
    ⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩, dom, by simp, ?_, ?_⟩⟩
  · simp [linked, fsemA, Tm.eval]
  · obtain ⟨b, hb, hv⟩ : ∃ b, W.ref 0 = some b ∧ W.val 0 b = true := by
      simpa [linked, InputA.policyOf, reportHolds] using h.rep _ (List.mem_singleton_self _)
    simpa [linked, fsemA, Tm.eval, hb, hv, noAtoms] using h.cons _ (List.mem_singleton_self _)
  · simp [linked, fsemA, Tm.eval, Aat]
  · simp [linked, InputA.policyOf, reportHolds]

end Cascade.Reference.Placement
