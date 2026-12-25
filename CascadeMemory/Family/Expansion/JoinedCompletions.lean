import CascadeMemory.Family.Expansion.ExactCompletions

/-!
# Joining two completions

On the family, a kernel `E` completes `S` for `Q` when `E ⊓ S ≤ Q`.  Two completions whose join does not complete
violate distributivity at `S`: this is so of a coarsest completion and any completion not below it, hence whenever
no completion is the greatest.  That the lattice of equivalence relations is not distributive does not suffice for
this: on three or more points it never is (`Cascade.Language.Identifications.DistributiveEncoding.not_distrib`), and
`Cascade.Answer.Readings.Pooling.Located.exists_coarsest_iff` gives a greatest completion on every family where `s`
is constant.
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

variable {X : Type*} {S Q E F : Setoid X}

theorem join_not_distrib (hE : Maximal (fun E : Setoid X => E ⊓ S ≤ Q) E) (hF : F ⊓ S ≤ Q) (h : ¬ F ≤ E) :
    (E ⊔ F) ⊓ S ≠ E ⊓ S ⊔ F ⊓ S := fun e =>
  h (le_sup_right.trans (hE.2 (e.trans_le (sup_le hE.1 hF)) le_sup_left))

end Cascade.Family.Expansion.Refinement
