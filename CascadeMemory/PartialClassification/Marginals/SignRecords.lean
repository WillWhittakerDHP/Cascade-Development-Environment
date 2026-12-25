import Cascade.Answer.Field
import Mathlib.Data.Fin.VecNotation

/-!
# Signs on entries and answers over the completions

A sign record gives some entries a value; its completions are the assignments that satisfy the law and agree with it.
With the same record, an entry without a sign is determined under one law and open under another
(`unsigned_entry_determined`).  No entry carries two signs, and yet the law can leave no completion, while each record
with one sign fewer has one (`no_completion`).
-/

set_option autoImplicit false

namespace Cascade.PartialClassification.SignRecords

open Cascade.Answer

variable {ι : Type}

/-- The completions of the sign record `s` under the law `A`. -/
def completions (A : Set (ι → Bool)) (s : ι → Option Bool) : Set (ι → Bool) := {x ∈ A | ∀ i, ∀ b ∈ s i, x i = b}

theorem unsigned_entry_determined :
    Field.Determined (completions {x : Fin 2 → Bool | x 0 = x 1} ![some true, none]) (· 1) true ∧
      Field.Underdetermined (completions Set.univ ![some true, none]) (· (1 : Fin 2)) := by
  refine ⟨⟨⟨fun _ => true, by simp [completions, Fin.forall_fin_two]⟩, ?_⟩,
    ![true, true], ?_, ![true, false], ?_, by simp⟩
  · rintro x ⟨h, hs⟩
    exact h.symm.trans (hs 0 true rfl)
  all_goals simp [completions, Fin.forall_fin_two]

theorem no_completion :
    completions {x : Fin 2 → Bool | x 0 ≠ x 1} (fun _ => some true) = ∅ ∧
      ∀ i, (completions {x : Fin 2 → Bool | x 0 ≠ x 1} (Function.update (fun _ => some true) i none)).Nonempty := by
  constructor
  · ext x
    simp only [completions, Fin.forall_fin_two, Option.mem_some_iff, forall_eq', Set.mem_setOf_eq,
      Set.mem_empty_iff_false, iff_false]
    exact fun ⟨h, h₀, h₁⟩ => h (h₀.trans h₁.symm)
  · refine Fin.forall_fin_two.2 ⟨⟨![false, true], ?_⟩, ![true, false], ?_⟩ <;>
      simp [completions, Fin.forall_fin_two, Function.update]

end Cascade.PartialClassification.SignRecords
