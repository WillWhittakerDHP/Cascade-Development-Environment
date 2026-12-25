import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# Shortest words

Label the places of a word.  If, in a shortest word with a property, the stretch between two places with the same label
can be cut out without losing the property, no label repeats in it, so some word with the property is no longer than the
number of labels that occur (`exists_short`).  The label of a place may depend on the whole word, for instance the state
reached there, a pair of states, or what the rest of the word can still do, and cutting has to be justified only for
shortest words.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.ShortWords

theorem exists_short {A T : Type*} {P : List A → Prop} (g : List A → ℕ → T) (R : Set T) (h : ∃ w, P w)
    (hR : ∀ w, P w → (∀ v, v.length < w.length → ¬ P v) → ∀ i < w.length, g w i ∈ R)
    (cut : ∀ w, P w → (∀ v, v.length < w.length → ¬ P v) → ∀ i j, i < j → j < w.length → g w i = g w j →
      P (w.take i ++ w.drop j)) :
    ∃ w, P w ∧ (w.length : ℕ∞) ≤ R.encard := by
  obtain ⟨w, hw, hm⟩ := exists_minimalFor_of_wellFoundedLT P List.length h
  have hm (v : List A) (hv : v.length < w.length) : ¬ P v := fun hp => hv.not_ge (hm hp hv.le)
  have inj : Function.Injective fun i : Fin w.length => g w i := .of_lt_imp_ne fun i j hij e =>
    hm _ (by simp; omega) (cut w hw hm i j hij j.2 e)
  refine ⟨w, hw, ?_⟩
  calc (w.length : ℕ∞) = (Set.range fun i : Fin w.length => g w i).encard := by
        rw [← Set.image_univ, inj.encard_image, Set.encard_univ]; simp
    _ ≤ _ := Set.encard_le_encard (Set.range_subset_iff.2 fun i => hR w hw hm i i.2)

end Cascade.Dynamics.ShortWords
