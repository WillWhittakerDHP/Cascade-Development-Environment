import Cascade.Support
import CascadeMemory.DutyAssignment.Services.LinkFailure

/-!
# What the service rests on: law, duties, or the choice of histories

A law, the duties and the admission of intended histories, entered as premises of one catalogue.  Loss of the service is
excluded by the intended histories alone, or by the two end duties with either the law or the channel's duty between
them, and by no set of premises that contains none of these three (`service_rests_on`).  A law enters only as the set of
histories it admits.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

/-- What can be supplied about a night: that only the intended histories are admitted, that sending and receipt agree,
or that a part keeps its chain duty.  The windows enter through the duties, each a test on its part's window. -/
inductive ServicePremise
  | intended | transmission | duty (j : Three)

/-- The histories each premise admits. -/
def ServicePremise.holds : ServicePremise → Set Hist
  | .intended => Division.G
  | .transmission => ΓLaw
  | .duty j => chain j

open ServicePremise in
theorem service_rests_on (S : Set ServicePremise) :
    Support.Excludes Set.univ (fun p x => x ∈ p.holds) (· ∈ W) {False} S ↔
      intended ∈ S ∨ duty .controller ∈ S ∧ duty .pump ∈ S ∧ (transmission ∈ S ∨ duty .channel ∈ S) := by
  have key : Support.Excludes Set.univ (fun p x => x ∈ p.holds) (· ∈ W) {False} S ↔
      ∀ x, (∀ p ∈ S, x ∈ p.holds) → x ∈ W := by simp [Support.Excludes, Support.fam]
  rw [key]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hi, hc⟩ := hc
    have fails : ∀ x ∉ W, ¬ ∀ p ∈ S, x ∈ p.holds := fun x hx hp => hx (h x hp)
    by_cases h1 : duty .controller ∈ S
    · by_cases h2 : duty .pump ∈ S
      · refine fails (mk true true false false) (by simp [W]) ?_
        rintro (_ | _ | _ | _ | _) hp <;> simp_all [holds, chain, imp]
      · refine fails (mk true true true false) (by simp [W]) ?_
        rintro (_ | _ | _ | _ | _) hp <;> simp_all [holds, chain, imp, ΓLaw]
    · refine fails (mk true false false false) (by simp [W]) ?_
      rintro (_ | _ | _ | _ | _) hp <;> simp_all [holds, chain, imp, ΓLaw]
  · rintro (h | ⟨h1, h2, h | h⟩) x hx
    · exact G_sub_W (hx _ h)
    · exact fun hm => hx _ h2 ((hx _ h : x .s = x .r) ▸ hx _ h1 hm)
    · exact fun hm => hx _ h2 (hx _ h (hx _ h1 hm))

end Cascade.DutyAssignment.Services.Division
