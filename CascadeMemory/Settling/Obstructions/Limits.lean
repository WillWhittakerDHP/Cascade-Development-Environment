import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Where the obstruction certificate is not complete

1. `InfiniteFamily`: an infinite live family where every case is point-settleable with one reading
   (`InfiniteFamily.point`), no obstruction exists (`InfiniteFamily.no_obstruction`: every nonempty
   inseparable part has a common response), and yet nothing is settleable at any allowance
   (`InfiniteFamily.never`).  So with infinite access the certificate `not_settleable_of_obstruction`
   is sound but not complete.
2. `EmptyCases`: with an empty response type the empty family has no obstruction, having no nonempty
   part, yet it is not settleable without a reading (`EmptyCases.empty_Y_zero`).  With an empty outcome
   type too, one reading settles it (`EmptyCases.empty_Y_one`).
-/

namespace Cascade.Settling.Limits

open _root_.Inquiry.Resolution Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-! ## 1. Infinite family: no obstruction, still never settleable -/

namespace InfiniteFamily

def R (x y : ℕ) : Prop := x = y
def t (i x : ℕ) : Bool := decide (x = i)

theorem point : PointSettleable R t Set.univ 1 (Set.univ : Set ℕ) := by
  intro x _
  refine ⟨.ask x (fun _ => .done x), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro x' ⟨-, h⟩
  simpa [t, R] using h

theorem no_obstruction (Δ : Set ℕ) (hne : Δ.Nonempty) (hsep : Inseparable t Set.univ Δ) :
    Δ ∈ mentionSome R := by
  obtain ⟨d, hd⟩ := hne
  refine ⟨d, fun x hx => ?_⟩
  have := hsep d trivial x hx d hd
  simpa [t, R] using this

theorem not_settles_infinite :
    ∀ (σ : Tree ℕ Bool ℕ) (n : ℕ) (Γ : Set ℕ), σ.Within Set.univ n → Γ.Infinite →
      ¬ settles R t σ Γ
  | .done y, _, Γ, _, hΓ, hs => by
      obtain ⟨a, ha, b, hb, hab⟩ := hΓ.nontrivial
      exact hab ((hs a ha).trans (hs b hb).symm)
  | .ask _ _, 0, _, hw, _, _ => hw.elim
  | .ask i k, n + 1, Γ, hw, hΓ, hs => by
      refine not_settles_infinite (k false) n (cell t Γ i false) (hw.2 false) ?_ (hs false)
      have : cell t Γ i false = Γ \ {i} := by
        ext x; simp [cell, t]
      rw [this]
      exact hΓ.diff (Set.finite_singleton i)

theorem never (n : ℕ) : ¬ Settleable R t Set.univ n (Set.univ : Set ℕ) := by
  rintro ⟨σ, hw, hs⟩
  exact not_settles_infinite σ n _ hw Set.infinite_univ hs

end InfiniteFamily

/-! ## 2. Boundary: empty response type, empty outcome type -/

namespace EmptyCases

theorem empty_Y_zero : ¬ Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 0 (∅ : Set Empty) := by
  rw [settleable_zero_iff]
  rintro ⟨y, -⟩
  exact y.elim

theorem empty_Y_one : Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 1 (∅ : Set Empty) :=
  ⟨.ask () (fun o => o.elim), ⟨trivial, fun o => o.elim⟩, fun o => o.elim⟩

end EmptyCases

end Cascade.Settling.Limits
