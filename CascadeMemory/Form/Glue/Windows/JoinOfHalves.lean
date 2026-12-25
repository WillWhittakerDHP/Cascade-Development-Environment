import Cascade.Assembly
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# The solutions of two groups of windows

If two groups of windows cover all positions, the readings that satisfy both are the join of the solutions of the first
group on its positions `A` and those of the second on `B`, over agreement on `A ∩ B` (`image_eq_join`).  No order on
the windows is assumed.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.JoinOfHalves
open Cascade.Assembly JoinDependency

variable {P ι κ : Type} {V : P → Type}

theorem image_eq_join {U : ι → Set P} {W : κ → Set P} {A B : Set P} (hU : ∀ i, U i ⊆ A) (hW : ∀ j, W j ⊆ B)
    (hAB : ∀ p, p ∈ A ∨ p ∈ B) (e : ∀ i, Set (∀ p : U i, V p)) (f : ∀ j, Set (∀ p : W j, V p)) :
    (fun g : ∀ p, V p => (res A g, res B g)) '' {g | (∀ i, res (U i) g ∈ e i) ∧ ∀ j, res (W j) g ∈ f j} =
      join {x | ∀ i, resSub (hU i) x ∈ e i} {y | ∀ j, resSub (hW j) y ∈ f j}
        (fun x y => resSub Set.inter_subset_left x = resSub (Set.inter_subset_right : A ∩ B ⊆ B) y) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨g, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, h⟩
    let g p : V p := if hp : p ∈ A then x ⟨p, hp⟩ else y ⟨p, (hAB p).resolve_left hp⟩
    have hgx : res A g = x := funext fun p => dif_pos p.2
    have hgy : res B g = y := funext fun p => by
      by_cases hp : p.1 ∈ A
      · exact (dif_pos hp).trans (congrFun h ⟨p, hp, p.2⟩)
      · exact dif_neg hp
    refine ⟨g, ⟨fun i => ?_, fun j => ?_⟩, Prod.ext hgx hgy⟩
    · exact Set.mem_of_eq_of_mem (congrArg (resSub (hU i)) hgx) (hx i)
    · exact Set.mem_of_eq_of_mem (congrArg (resSub (hW j)) hgy) (hy j)

end Cascade.Form.Glue.Windows.JoinOfHalves
