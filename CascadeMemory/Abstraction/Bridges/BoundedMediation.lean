import CascadeMemory.Abstraction.Bridges.Examples.HypothesisLimits
import CascadeMemory.Form.Graph.Certificates.TranslatedObservation
import Organization.Redescription

/-!
# Mediation within a bound

`MediatedLe R l x y` bounds the length of the mediating route by `l`; `x → y` is mediated iff it is mediated within some
bound (`mediated_iff_mediatedLe`).  A quotient with strongly connected blocks makes no mediated step out of an
unmediated one (`coarse_adjUnmediated_of_adjUnmediated`), but it can shorten a mediating route: a step mediated within
`3` and not within `2` can be mediated within `2` in the quotient (`mediatedLe_not_reflected`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation
open Cascade.Form.Graph.Certificates.TranslatedObservation (NReach reflTransGen_iff_nreach)

variable {V : Type*} {R : V → V → Prop} {x y : V}

/-- `x → y` is mediated within `l`: a route of at most `l` steps from `x` to `y` passes through a third vertex, and its
intermediate vertices avoid `x` and `y`. The vertex `c` is the last one before `y`. -/
def MediatedLe (R : V → V → Prop) (l : ℕ) (x y : V) : Prop :=
  ∃ c ∈ avoid x y, ∃ n < l, NReach (StepIn R (avoid x y)) n x c ∧ R c y

theorem mediated_iff_mediatedLe : Mediated R x y ↔ ∃ l, MediatedLe R l x y := by
  simp only [mediated_iff_exists, reflTransGen_iff_nreach, MediatedLe]
  exact ⟨fun ⟨c, h1, h2, ⟨n, hn⟩, h⟩ => ⟨n + 1, c, ⟨h1, h2⟩, n, n.lt_succ_self, hn, h⟩,
    fun ⟨_, c, h, n, _, hn, h'⟩ => ⟨c, h.1, h.2, ⟨n, hn⟩, h'⟩⟩

theorem mediatedLe_not_reflected :
    let R : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ ({(0, 3), (0, 1), (1, 2), (2, 1), (2, 3)} : Finset _)
    let f : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    (∀ b, BlockStrong R f b) ∧ MediatedLe (Coarse R f) 2 (f 0) (f 3) ∧ ¬ MediatedLe R 2 0 3 ∧ MediatedLe R 3 0 3 := by
  intro R f
  have hR : ∀ a, R a 3 → a ∈ avoid 0 3 → a = 2 ∧ ¬ R 0 a := by unfold avoid; decide
  refine ⟨fun b => blockStrong_of_complete (by revert b; decide), ?_, ?_, ?_⟩
  · exact ⟨1, by unfold avoid; decide, 1, by omega,
      ⟨1, ⟨⟨by decide, 0, 1, rfl, rfl, by decide⟩, by unfold avoid; decide⟩, rfl⟩, by decide, 2, 3, rfl, rfl, by decide⟩
  · rintro ⟨c, hc, n, hn, h, h3⟩
    obtain ⟨rfl, h2⟩ := hR c h3 hc
    interval_cases n
    · exact absurd h (by unfold NReach; decide)
    · obtain ⟨z, hz, rfl⟩ := h
      exact h2 hz.1
  · exact ⟨2, by unfold avoid; decide, 2, by omega, ⟨1, ⟨by decide, by unfold avoid; decide⟩, 2,
      ⟨by decide, by unfold avoid; decide⟩, rfl⟩, by decide⟩

end Cascade.Abstraction.Bridges
