import Cascade.Support

/-!
# Advice as a premise, with the present fault open

A case `(f, d, l)` says whether there is a fault now, whether the maintenance is done, and whether there is a fault
later.  The advice that maintenance prevents the later fault, and the premise that it is done, together form a support
for excluding the later fault, while whether there is a fault now stays open (`maintenance_without_diagnosis`).
-/

set_option autoImplicit false

namespace Cascade.Supply
open Cascade.Answer Cascade.Support

theorem maintenance_without_diagnosis :
    let prem : Bool → Bool × Bool × Bool → Prop := fun p c => cond p (c.2.1 = true) (c.2.1 = true → c.2.2 = false)
    IsSupport Set.univ prem (fun c => c.2.2) {true} Set.univ Set.univ ∧
      Field.Underdetermined (fam Set.univ prem Set.univ) (fun c => c.1) := by
  intro prem -- `prem false` is the advice, `prem true` that the maintenance is done
  refine ⟨(isSupport_iff_single subset_rfl fun c hc => ?_).2 fun p _ h => ?_, ?_⟩
  · simpa using hc.2 false trivial (hc.2 true trivial)
  · refine h (false, !p, true) ⟨trivial, fun r hr => ?_⟩ rfl
    obtain rfl : r = !p := Bool.eq_not.2 hr.2
    cases p <;> simp [prem]
  · exact ⟨(true, true, false), ⟨trivial, by simp [prem]⟩, (false, true, false), ⟨trivial, by simp [prem]⟩, by simp⟩

end Cascade.Supply
