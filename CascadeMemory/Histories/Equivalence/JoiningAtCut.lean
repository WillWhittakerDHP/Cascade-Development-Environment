import Cascade.Relational

/-!
# Joining histories at a cut

Assemble the parts of a process, cut it, and join what comes before with what comes after wherever the data kept at the
cut agree (`Relational.viaValue`).  Joining through the presents and hidden witnesses themselves is `Relational.comp`.
For one given continuation the two agree exactly under middle exchange, and the kept data need not determine what
crosses (`Relational.Separations.me_neither`).  They agree for every continuation, those that couple the parts included,
exactly when the data tell all that the past says about what crosses the cut (`middleExchange_forall_iff`).  There
`R a m` says that the past `a` can end with `m` at the cut, the presents and hidden witnesses of all parts together, and
`h m` is what is kept; `LeftSat R h` says that a past which can end at `m` can end at every `m'` with the same kept
data.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Relational

theorem middleExchange_forall_iff {α μ ν : Type} {R : α → μ → Prop} {h : μ → ν} :
    (∀ (γ : Type) (S : μ → γ → Prop), MiddleExchange R h S) ↔ LeftSat R h := by
  refine ⟨fun H a m m' hm he => ?_, fun H _ _ => me_of_leftSat H⟩
  obtain ⟨_, hr, rfl⟩ := H μ Eq a m' ⟨h m, ⟨m, hm, rfl⟩, m', he.symm, rfl⟩
  exact hr

end Cascade.Histories.Equivalence
