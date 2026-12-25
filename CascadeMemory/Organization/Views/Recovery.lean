import CascadeMemory.Organization.Views.Separation

/-!
# Separation is recovery of every attribution

Views separate the attributions inside `S` iff every one of them is recovered from its images as the set of all
members of `S` with admitted readings.  By `separates_iff_isolating` this holds iff each member of `S` is isolated by
one view.

Separation implies that members of `S` on which all views agree are equal: compare their singletons.  The converse
fails for the two Boolean coordinates, which distinguish points but not attributions
(`Cascade.Observation.Views.JointImageMarginals.separation_not_marginal`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Agreement.Rejoining.Reconstruction (E R R_subset E_R_E)

theorem separates_iff_recovers {W ι : Type} {L : ι → Type} (S : Set W) (v : ∀ i, W → L i) :
    Separates S v ↔ ∀ A ⊆ S, R S v (E v A) = A :=
  ⟨fun h A hA => h _ A (R_subset _) hA (E_R_E hA),
    fun h G G' hG hG' e => (h G hG).symm.trans ((congrArg (R S v) e).trans (h G' hG'))⟩

end Cascade.Organization.Views
