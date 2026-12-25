import Cascade.Answer.Readings
import CascadeMemory.Answer.Readings.FieldsOfReadings
import CascadeMemory.Sufficiency.PointDetermination.FixedImageLadder

open Cascade.Answer.Readings.FieldsOfReadings (InertExtension)


/-!
# Intersections of fields, and readings under inert members

* `iInter_hits_eq_forced`: the intersection of all hitting sets of possible answers is exactly the
  forced set, with no extra hypothesis.
* `iInter_relative_eq_forced`: the same for completion-relative fields, given `Nonempty (X → Sig)`;
  `iInter_relative_ne_forced_of_empty` shows that hypothesis is needed.
* `inert_changes_relative_and_field`: an `InertExtension` can change which readings are relative and
  the field of a reading relative in the smaller space, although it preserves invariance (`invariant_iff_of_inert`).
* `relative_factors_const_iff_fixed`: the relative readings uniform through a constant observation are exactly the
  family-fixed ones.
-/

namespace Cascade.Answer.Readings.FieldsOfReadings.HittingSets
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}


theorem exists_bad_of_not_forced {S : Space X Sig A} {a : A} (hf : ¬ S.Forced a) :
    ∀ x, S.base x → ∃ σ, S.within x σ ∧ ¬ (S.cons x σ ∧ S.ans x σ = a) := by
  intro x hb
  by_contra hn
  push Not at hn
  exact hf ⟨x, hb, hn⟩

theorem iInter_hits_eq_forced (S : Space X Sig A) :
    (⋂ (F : Set A) (_ : F ⊆ {a | S.Possible a} ∧ Sufficiency.PointDetermination.Ladder.ReadHits S F), F) =
      {a | S.Forced a} := by
  ext a
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hf
    have hH : Sufficiency.PointDetermination.Ladder.ReadHits S ({b | S.Possible b} \ {a}) := by
      intro x hb
      obtain ⟨σ, hw, hn⟩ := exists_bad_of_not_forced hf x hb
      exact ⟨σ, hw, fun hc => ⟨⟨x, hb, σ, hw, hc, rfl⟩, fun he => hn ⟨hc, he⟩⟩⟩
    exact (h _ ⟨Set.diff_subset, hH⟩).2 rfl
  · rintro ⟨x, hb, hf⟩ F ⟨-, hH⟩
    obtain ⟨σ, hw, hi⟩ := hH x hb
    obtain ⟨hc, he⟩ := hf σ hw
    exact he ▸ hi hc

theorem iInter_relative_eq_forced [Nonempty (X → Sig)] (S : Space X Sig A) :
    (⋂ (M : X → Sig) (_ : S.Relative M), S.field M) = {a | S.Forced a} := by
  ext a
  simpa only [Set.mem_iInter, Set.mem_setOf_eq] using
    (Supply.RetainedImage.ForcedFields.forced_iff_mem_all (S := S) a).symm

/-- No meanings, one member off the stratum: no readings at all, so the intersection is everything,
while nothing is forced. -/
def exNoSig : Space Unit Empty Unit where
  base := fun _ => False
  within := fun _ _ => True
  cons := fun _ _ => True
  ans := fun _ _ => ()

theorem iInter_relative_ne_forced_of_empty :
    (⋂ (M : Unit → Empty) (_ : exNoSig.Relative M), exNoSig.field M) ≠ {a | exNoSig.Forced a} := by
  intro h
  have h1 : () ∈ (⋂ (M : Unit → Empty) (_ : exNoSig.Relative M), exNoSig.field M) := by
    simp only [Set.mem_iInter]
    intro M; exact (M ()).elim
  rw [h] at h1
  obtain ⟨x, hb, -⟩ := h1
  exact hb


/-- Old stratum `{false}`; the new member `true` admits only the meaning `false` and fails the
constraints under it, but satisfies them under the out-of-contract meaning `true`. -/
def exInS : Space Bool Bool Bool where
  base := fun x => x = false
  within := fun x σ => x = false ∨ σ = false
  cons := fun x σ => x = false ∨ σ = true
  ans := fun x _ => x

def exInT : Space Bool Bool Bool := { exInS with base := fun _ => True }

theorem inert_changes_relative_and_field :
    InertExtension exInS exInT ∧ exInS.Relative (fun _ => true) ∧
      ¬ exInT.Relative (fun _ => true) ∧
      exInS.field (fun _ => true) ≠ exInT.field (fun _ => true) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ _ => trivial, fun x _ hx => ?_⟩, ?_, ?_, ?_⟩
  · have hx' : x = «true» := by simpa [exInS] using hx
    subst hx'
    refine ⟨⟨false, by simp [exInS]⟩, fun σ hσ hc => ?_⟩
    simp [exInS] at hσ hc
    rw [hσ] at hc; cases hc
  · intro x hx; exact Or.inl hx
  · intro h
    have := h true trivial
    simp [exInT, exInS] at this
  · intro h
    have ht : true ∈ exInT.field (fun _ => true) :=
      exInT.field_mem_iff.mpr ⟨true, trivial, Or.inr rfl, rfl⟩
    rw [← h] at ht
    obtain ⟨x, hb, -, he⟩ := exInS.field_mem_iff.mp ht
    simp only [exInS] at hb he
    rw [hb] at he; cases he

theorem relative_factors_const_iff_fixed (S : Space X Sig A) (M : X → Sig) :
    (S.Relative M ∧ Factors (fun _ : X => ()) M) ↔ ∃ σ, S.Fixed σ ∧ M = fun _ => σ := by
  constructor
  · rintro ⟨hM, g, hg⟩
    have e : M = fun _ => g () := funext hg
    exact ⟨g (), by rw [e] at hM; exact hM, e⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fixed_relative hσ, fixed_factors _ σ⟩

end Cascade.Answer.Readings.FieldsOfReadings.HittingSets
