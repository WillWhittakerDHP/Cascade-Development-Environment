import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card

/-!
# A shortest word passes no place twice

Give each position of a word a place.  If the part between two positions with one place can always be cut out of a
shortest word of a set, and its positions have their places in `R`, then the set contains a word at most as long as `R`
is large (`exists_length_le_encard_of_cut`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Runs

theorem exists_length_le_encard_of_cut {A T : Type*} {P : List A → Prop} (place : List A → ℕ → T) (R : Set T)
    (h : ∃ w, P w)
    (hR : ∀ w, P w → (∀ v, v.length < w.length → ¬ P v) → ∀ i < w.length, place w i ∈ R)
    (cut : ∀ w, P w → (∀ v, v.length < w.length → ¬ P v) → ∀ i j, i < j → j < w.length → place w i = place w j →
      P (w.take i ++ w.drop j)) :
    ∃ w, P w ∧ (w.length : ℕ∞) ≤ R.encard := by
  obtain ⟨w, hw, hm⟩ := exists_minimalFor_of_wellFoundedLT P List.length h
  have hm (v : List A) (hv : v.length < w.length) : ¬ P v := fun hp => hv.not_ge (hm hp hv.le)
  have ne (i j) (hij : i < j) (hj : j < w.length) : place w i ≠ place w j := fun e =>
    hm _ (by simp; omega) (cut w hw hm i j hij hj e)
  have inj : Function.Injective fun i : Fin w.length => place w i := .of_lt_imp_ne fun i j h => ne i j h j.2
  refine ⟨w, hw, ?_⟩
  calc (w.length : ℕ∞) = (Set.range fun i : Fin w.length => place w i).encard := by
        rw [← Set.image_univ, inj.encard_image, Set.encard_univ]; simp
    _ ≤ _ := Set.encard_le_encard (Set.range_subset_iff.2 fun i => hR w hw hm i i.2)

end Cascade.Dynamics.Runs
