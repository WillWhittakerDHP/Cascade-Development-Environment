import CascadeMemory.Histories.Edits.Limits.CorrectionReach

/-!
# When contents are determined by what rules read

`reads d u` says that the rule of the computed entry `d` may read `u`.  If no infinite chain of computed entries reads
on from entry to entry, there is exactly one consistent assignment (`existsUnique_consistent`).  With finitely many
entries that hypothesis allows cycles that contain a stored entry.  It cannot be weakened if the rules are not known
(`existsUnique_consistent_iff`): without it, if there are contents at all, some rules that read only what `reads` allows
leave the contents undetermined.

In `Limits.Examples.Hidden`, where no entry rests on another and a correction still changes an entry that it does not
reach (`Limits.Examples.Hidden.bound_fails`), the contents are unique
(`Limits.Examples.Hidden.existsUnique_consistent`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.CorrectionReach

variable {E C : Type}

theorem existsUnique_consistent_iff [Nonempty C] (kind : E → Bool) (reads : E → E → Prop) :
    (∀ rule : E → (E → Option C) → Option C, ReadsOnly kind reads rule → ∀ σ, ∃! κ, Consistent kind rule σ κ) ↔
      WellFounded (flip fun d u => kind d = true ∧ reads d u) := by
  classical
  refine ⟨fun h => ?_, fun hwf rule h => existsUnique_consistent hwf h⟩
  by_contra hwf
  set r := flip fun d u => kind d = true ∧ reads d u
  have hnext (d : E) (hd : ¬ Acc r d) : ∃ u, (kind d = true ∧ reads d u) ∧ ¬ Acc r u := by
    by_contra hn
    push Not at hn
    exact hd ⟨d, fun u hu => hn u hu⟩
  choose next hread hacc using hnext
  obtain ⟨x, hx⟩ : ∃ x, ¬ Acc r x := by
    by_contra hn
    push Not at hn
    exact hwf ⟨hn⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  -- each entry of an endless chain copies the next one
  let rule : E → (E → Option C) → Option C := fun d κ => if hd : ¬ Acc r d then κ (next d hd) else none
  have hrule : ReadsOnly kind reads rule := fun d _ κ κ' hκ => by
    by_cases hd : ¬ Acc r d
    · simpa [rule, hd] using hκ _ (hread d hd).2
    · simp [rule, not_not.1 hd]
  have hc (v : Option C) : Consistent kind rule (fun _ => none) fun d => if ¬ Acc r d then v else none := fun d => by
    by_cases hd : ¬ Acc r d
    · simp [rule, hd, (hread d hd).1, hacc d hd]
    · simp [rule, hd]
  have := congrFun ((h rule hrule _).unique (hc none) (hc (some c))) x
  simp [hx] at this

end Cascade.Histories.Edits.CorrectionReach

namespace Cascade.Histories.Edits.Limits.Examples.Hidden
open CorrectionReach

theorem existsUnique_consistent (σ : Fin 2 → Option ℕ) :
    WellFounded (flip S.Dep) ∧ ∃! κ, Consistent kind rule σ κ := by
  refine ⟨⟨fun a => ⟨a, fun y h => absurd h (not_dep _ _)⟩⟩, CorrectionReach.existsUnique_consistent
    (reads := fun d u => d = 1 ∧ u = 0) ?_ (fun d hd κ κ' h => ?_) σ⟩
  · exact Subrelation.wf (r := (· < · : Fin 2 → Fin 2 → Prop)) (fun {a b} ⟨_, hb, ha⟩ => by subst ha hb; decide)
      wellFounded_lt
  · by_cases h1 : d = 1 <;> simp [rule, h1, h 0]

end Cascade.Histories.Edits.Limits.Examples.Hidden
