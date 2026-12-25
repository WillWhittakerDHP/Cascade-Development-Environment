import Cascade.Answer.Readings

/-!
# Fields of the example reading spaces

* Every reading of `exThree` has the field `{yes, no}`, and every relative reading of `exSelf` has the field
  `{true, false}`.
* Where some stratum member admits no meaning within its contract, no reading is relative, and invariance and forcing
  hold vacuously (`vacuous`).  In `exFixed` no reading is family-fixed
  (`Cascade.Answer.Readings.fixed_may_not_exist`), so family-fixed invariance is vacuous there.
* Invariance over the readings uniform through an observation implies family-fixed invariance
  (`UniformInvariance.uniformInvariant_fixedInvariant`).  Whether the converse fails depends on the observation:
  through the identity it does (`exDiffer_strict_id`), and through a constant the two are equivalent
  (`UniformInvariance.uniformInvariant_const_iff`).
-/

namespace Cascade.Answer.Readings.Examples.ForcedAndRelativeFields
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

theorem exThree_field (M : Fin 3 → Bool) : exThree.field M = {Ans.yes, Ans.no} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩
    by_cases hx : x = 1
    · subst hx; right; rfl
    · left; simp [exThree, hx]
  · rintro (rfl | rfl)
    · exact ⟨0, trivial, Or.inl (by decide), by simp [exThree]⟩
    · exact ⟨1, trivial, Or.inl (by decide), by simp [exThree]⟩

theorem vacuous {S : Space X Sig A} {x : X} (hb : S.base x) (hn : ∀ σ, ¬ S.within x σ) :
    (∀ M, ¬ S.Relative M) ∧ S.Invariant ∧ ∀ a, S.Forced a :=
  ⟨fun M hM => hn _ (hM x hb), fun M _ hM _ => absurd (hM x hb) (hn _),
   fun _ => ⟨x, hb, fun σ hw => absurd hw (hn σ)⟩⟩

theorem exSelf_relative_field (M : Bool → Bool) (hM : exSelf.Relative M) :
    exSelf.field M = {true, false} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩; cases x <;> simp [exSelf]
  · rintro (rfl | rfl)
    · exact ⟨true, trivial, hM true trivial, rfl⟩
    · exact ⟨false, trivial, hM false trivial, rfl⟩

theorem exDiffer_strict_id : exDiffer.FixedInvariant ∧ ¬ exDiffer.UniformInvariant id := by
  refine ⟨fixedInvariant_not_invariant.1, fun h => fixedInvariant_not_invariant.2 ?_⟩
  exact fun M M' hM hM' => h M M' hM hM' ⟨M, fun _ => rfl⟩ ⟨M', fun _ => rfl⟩

end Cascade.Answer.Readings.Examples.ForcedAndRelativeFields
