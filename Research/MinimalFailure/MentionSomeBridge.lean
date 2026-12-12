import Research.MinimalFailure.Basic
import Inquiry.Resolution

/-!
# The disjunctive fit is a mention-some issue (critic, B047)

With responses `P × X` and `R i (p, x) := x ∈ C p i`, `Fits C S` is membership of `S`
in `Inquiry.Resolution.mentionSome R`; a minimal failure is a finite obstruction
(missing face of the nerve of `R`). So m3nmskr4's bounds are witness-size bounds for a
mention-some issue whose response set is a disjoint union over hypotheses.
-/

namespace MinimalFailure

variable {ι P X : Type}

/-- Response relation of the disjunctive fit. -/
def fitR (C : P → ι → Set X) : ι → P × X → Prop := fun i q => q.2 ∈ C q.1 i

theorem fits_iff_mem_mentionSome (C : P → ι → Set X) (S : Finset ι) :
    Fits C S ↔ (S : Set ι) ∈ Inquiry.Resolution.mentionSome (fitR C) := by
  constructor
  · rintro ⟨p, x, hx⟩
    exact ⟨(p, x), fun i hi => hx i hi⟩
  · rintro ⟨⟨p, x⟩, hx⟩
    exact ⟨p, x, fun i hi => hx i hi⟩

theorem minFail_iff_mentionSome [DecidableEq ι] (C : P → ι → Set X) (S : Finset ι) :
    MinFail C S ↔
      (S : Set ι) ∉ Inquiry.Resolution.mentionSome (fitR C) ∧
        ∀ r ∈ S, ((S.erase r : Finset ι) : Set ι) ∈ Inquiry.Resolution.mentionSome (fitR C) := by
  simp only [MinFail, fits_iff_mem_mentionSome]

end MinimalFailure
