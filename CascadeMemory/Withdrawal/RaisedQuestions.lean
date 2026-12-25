import CascadeMemory.Withdrawal.Reopening

/-!
# Questions that a reopened answer raises

Withdrawing premises can make an excluded answer `x` of a question `q` possible again.  A settled question is raised by
this (`RaisedBy`) when it keeps its one answer in every situation still admitted where `q` is not answered `x`, and
loses it in some admitted situation where it is (`raisedBy_iff`).  Over a consistent catalogue that excludes `x`, some
question is raised exactly when `x` is possible again (`exists_raisedBy_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Reopening

open Cascade.Answer Cascade.Support

variable {M A B P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {r : M → B} {C W : Set P} {x : A} {b : B}

/-- The question `r`, settled at `b` by the premises `C`, is no longer settled at `b` when `W` is withdrawn, and `r` is
`b` in every situation still admitted where the answer to `q` is not `x`. -/
def RaisedBy (base : Set M) (prem : P → M → Prop) (q : M → A) (x : A) (C W : Set P) (r : M → B) (b : B) : Prop :=
  Field.Determined (fam base prem C) r b ∧ ¬ Field.Determined (fam base prem (C \ W)) r b ∧
    ∀ m ∈ fam base prem (C \ W), q m ≠ x → r m = b

theorem raisedBy_iff (h : Field.Determined (fam base prem C) r b) : RaisedBy base prem q x C W r b ↔
    (∀ m ∈ fam base prem (C \ W), q m ≠ x → r m = b) ∧ ∃ m ∈ fam base prem (C \ W), q m = x ∧ r m ≠ b := by
  have := h.1.mono (fam_anti (base := base) (prem := prem) (Set.sdiff_subset (s := C) (t := W)))
  simp only [RaisedBy, Field.Determined, this, true_and, and_iff_right (show _ ∧ _ from h)]
  grind

theorem exists_raisedBy_iff (hne : (fam base prem C).Nonempty) (hx : Excludes base prem q {x} C) :
    (∃ (r : M → Prop) (b : Prop), RaisedBy base prem q x C W r b) ↔ x ∈ Field (fam base prem (C \ W)) q := by
  constructor
  · rintro ⟨r, b, h⟩
    obtain ⟨m, hm, hq, -⟩ := ((raisedBy_iff h.1).1 h).2
    exact ⟨m, hm, hq⟩
  · rintro ⟨m, hm, hq⟩
    have h : Field.Determined (fam base prem C) (q · = x) False := ⟨hne, fun m hm => eq_false (hx m hm)⟩
    exact ⟨_, _, (raisedBy_iff h).2 ⟨fun _ _ => eq_false, m, hm, hq, by simp [hq]⟩⟩

end Cascade.Withdrawal.Reopening
