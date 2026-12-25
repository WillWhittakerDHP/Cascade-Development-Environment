import Mathlib.Data.List.Induction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Subsingleton

/-!
# When a word of resets forgets the beginning

Each letter either keeps the state or resets it to a fixed value.  The state after a finite word is the value of the
last reset in it, and the beginning if there is none (`run_eq`), so over at least two possible beginnings the word
determines the final state exactly when it contains a reset (`determined_iff_reset`).  The thermostat of
`History.determined_iff_edged` is the case of words of length three.  For letters that act by other maps the criterion
fails: a map that is not constant can have a constant square (`constant_square_of_nonconstant`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

variable {S A : Type*}

/-- The state after the word `w` from the state `s`.  Letter `a` resets the state to `v` if `c a = some v` and keeps
it if `c a = none`. -/
def run (c : A → Option S) (w : List A) (s : S) : S := w.foldl (fun x a => (c a).getD x) s

theorem run_eq (c : A → Option S) (w : List A) (s : S) : run c w s = (w.filterMap c).getLast?.getD s := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have : run c (w ++ [a]) s = (c a).getD (run c w s) := by simp [run]
    rw [this, ih, List.filterMap_append]
    cases h : c a <;> simp [h]

theorem determined_iff_reset (c : A → Option S) (w : List A) {I : Set S} (hI : I.Nontrivial) :
    (∃ v, ∀ s ∈ I, run c w s = v) ↔ ∃ a ∈ w, (c a).isSome := by
  simp only [run_eq]
  cases h : (w.filterMap c).getLast? with
  | none =>
    obtain ⟨s, hs, t, ht, hne⟩ := hI
    rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff] at h
    refine iff_of_false (fun ⟨v, hv⟩ => hne ((hv s hs).trans (hv t ht).symm)) fun ⟨a, ha, hs⟩ => ?_
    simp [h a ha] at hs
  | some v =>
    obtain ⟨a, ha, hv⟩ := List.mem_filterMap.1 (List.mem_of_getLast? h)
    exact iff_of_true ⟨v, fun _ _ => rfl⟩ ⟨a, ha, by simp [hv]⟩

theorem constant_square_of_nonconstant :
    let f : Fin 3 → Fin 3 := ![0, 0, 1]
    (∃ s, f s ≠ s) ∧ (¬ ∃ v, ∀ s, f s = v) ∧ ∀ s, f (f s) = 0 := by decide

end Cascade.State.Observation.ResetWords
