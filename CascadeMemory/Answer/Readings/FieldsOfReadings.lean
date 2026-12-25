import Cascade.Answer.Readings
import CascadeMemory.Sufficiency.PointDetermination.FixedImageLadder
import CascadeMemory.Supply.RetainedImage.ForcedFields

open Cascade.Supply.RetainedImage.ForcedFields (exLower)

/-!
# Which answer sets are fields of readings

* `multiField_attained_iff`: an answer set is the field of some multi-reading (a nonempty set of
  meanings within the contract chosen at each stratum member) iff it consists of possible answers and
  *hits* every stratum member: each member has some meaning within its contract that either fails the
  constraints or answers inside the set.  Every such set contains the forced answers (`forced_subset_of_hits`).
* `single_fields_strict`: single-valued (completion-relative) readings can attain strictly fewer fields:
  on one open member with answer = meaning, `{true, false}` is a multi-reading field and no relative
  reading's field.
* `possible_forced_of_inert`: adding stratum members that have some meaning within their contract
  but satisfy the constraints under none changes neither the possible nor the forced answers, hence not
  invariance (`invariant_iff_of_inert`). It can change which readings are relative and what their fields are
  (`HittingSets.inert_changes_relative_and_field`), which `Form.Joint.JInput.stratum_insensitive` excludes for joint
  forms.
* `empty_contract_creates_invariance`: the added members must have a meaning within their contract: adding one member
  with an empty contract turns a non-invariant space invariant (vacuously).
-/

namespace Cascade.Answer.Readings.FieldsOfReadings
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

/-- A multi-reading chooses, at each stratum member, a nonempty set of meanings within the contract. -/
def MultiRelative (S : Space X Sig A) (G : X → Set Sig) : Prop :=
  ∀ x, S.base x → (G x).Nonempty ∧ ∀ σ ∈ G x, S.within x σ

/-- Its field pools every chosen meaning. -/
def multiField (S : Space X Sig A) (G : X → Set Sig) : Set A :=
  {a | ∃ x, S.base x ∧ ∃ σ ∈ G x, S.cons x σ ∧ S.ans x σ = a}


theorem multiField_attained_iff (S : Space X Sig A) (F : Set A) :
    (∃ G, MultiRelative S G ∧ multiField S G = F) ↔
      (F ⊆ {a | S.Possible a} ∧ Sufficiency.PointDetermination.Ladder.ReadHits S F) := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro a ⟨x, hb, σ, hσ, hc, he⟩
      exact ⟨x, hb, σ, (hG x hb).2 σ hσ, hc, he⟩
    · intro x hb
      obtain ⟨σ, hσ⟩ := (hG x hb).1
      exact ⟨σ, (hG x hb).2 σ hσ, fun hc => ⟨x, hb, σ, hσ, hc, rfl⟩⟩
  · rintro ⟨hP, hH⟩
    refine ⟨fun x => {σ | S.within x σ ∧ (S.cons x σ → S.ans x σ ∈ F)}, ?_, ?_⟩
    · intro x hb
      obtain ⟨σ, hw, hi⟩ := hH x hb
      exact ⟨⟨σ, hw, hi⟩, fun τ hτ => hτ.1⟩
    · ext a
      constructor
      · rintro ⟨x, -, σ, ⟨-, hi⟩, hc, rfl⟩
        exact hi hc
      · intro ha
        obtain ⟨x, hb, σ, hw, hc, he⟩ := hP ha
        exact ⟨x, hb, σ, ⟨hw, fun _ => he ▸ ha⟩, hc, he⟩

theorem forced_subset_of_hits {S : Space X Sig A} {F : Set A}
    (h : Sufficiency.PointDetermination.Ladder.ReadHits S F) {a : A} (ha : S.Forced a) : a ∈ F := by
  obtain ⟨x, hb, hf⟩ := ha
  obtain ⟨σ, hw, hi⟩ := h x hb
  obtain ⟨hc, he⟩ := hf σ hw
  exact he ▸ hi hc

theorem single_fields_strict :
    (∃ G, MultiRelative exLower G ∧ multiField exLower G = Set.univ) ∧
      ∀ M, exLower.Relative M → exLower.field M ≠ Set.univ := by
  refine ⟨(multiField_attained_iff exLower Set.univ).mpr ⟨?_, ?_⟩, ?_⟩
  · intro a _
    exact ⟨(), trivial, a, trivial, trivial, rfl⟩
  · intro x _
    exact ⟨true, trivial, fun _ => Set.mem_univ _⟩
  · intro M _ h
    have h1 : (!M ()) ∈ exLower.field M := h ▸ Set.mem_univ _
    rw [field_mem_iff] at h1
    obtain ⟨x, -, -, hx⟩ := h1
    cases x
    cases hM : M () <;> simp [exLower, hM] at hx

/-- `T` extends `S` by **inert** members: same contract, constraints and answers; the extra stratum
members have some meaning within the contract and satisfy the constraints under none. -/
structure InertExtension (S T : Space X Sig A) : Prop where
  within : T.within = S.within
  cons : T.cons = S.cons
  ans : T.ans = S.ans
  base_le : ∀ x, S.base x → T.base x
  inert : ∀ x, T.base x → ¬ S.base x → (∃ σ, S.within x σ) ∧ ∀ σ, S.within x σ → ¬ S.cons x σ

theorem possible_forced_of_inert {S T : Space X Sig A} (h : InertExtension S T) (a : A) :
    (T.Possible a ↔ S.Possible a) ∧ (T.Forced a ↔ S.Forced a) := by
  obtain ⟨hw, hc, ha, hle, hin⟩ := h
  constructor
  · constructor
    · rintro ⟨x, hb, σ, hσ, hcs, he⟩
      rw [hw] at hσ; rw [hc] at hcs; rw [ha] at he
      by_cases hS : S.base x
      · exact ⟨x, hS, σ, hσ, hcs, he⟩
      · exact absurd hcs ((hin x hb hS).2 σ hσ)
    · rintro ⟨x, hb, σ, hσ, hcs, he⟩
      exact ⟨x, hle x hb, σ, by rw [hw]; exact hσ, by rw [hc]; exact hcs, by rw [ha]; exact he⟩
  · constructor
    · rintro ⟨x, hb, hf⟩
      by_cases hS : S.base x
      · refine ⟨x, hS, fun σ hσ => ?_⟩
        have := hf σ (by rw [hw]; exact hσ)
        rw [hc, ha] at this
        exact this
      · obtain ⟨⟨σ, hσ⟩, hno⟩ := hin x hb hS
        have := (hf σ (by rw [hw]; exact hσ)).1
        rw [hc] at this
        exact absurd this (hno σ hσ)
    · rintro ⟨x, hb, hf⟩
      refine ⟨x, hle x hb, fun σ hσ => ?_⟩
      rw [hw] at hσ
      rw [hc, ha]
      exact hf σ hσ

theorem invariant_iff_of_inert {S T : Space X Sig A} (h : InertExtension S T) :
    T.Invariant ↔ S.Invariant := by
  rw [invariant_iff, invariant_iff]
  constructor
  · intro hT a hp
    exact ((possible_forced_of_inert h a).2).1 (hT a ((possible_forced_of_inert h a).1.2 hp))
  · intro hS a hp
    exact ((possible_forced_of_inert h a).2).2 (hS a ((possible_forced_of_inert h a).1.1 hp))

/-- `exDiffer` with an extra member `none` whose contract is empty. -/
def exDifferPlus : Space (Option Bool) Bool Unit where
  base := fun _ => True
  within := fun x _ => x.isSome
  cons := fun x σ => x = some σ
  ans := fun _ _ => ()

/-- The same space judged only on the old members. -/
def exDifferOld : Space (Option Bool) Bool Unit := { exDifferPlus with base := fun x => x.isSome }

theorem empty_contract_creates_invariance : ¬ exDifferOld.Invariant ∧ exDifferPlus.Invariant := by
  constructor
  · intro h
    rw [invariant_iff] at h
    have hp : exDifferOld.Possible () := ⟨some true, rfl, true, rfl, rfl, rfl⟩
    obtain ⟨x, hb, hf⟩ := h () hp
    cases x with
    | none => exact absurd hb (by simp [exDifferOld, exDifferPlus])
    | some b =>
      have := (hf (!b) (by simp [exDifferOld, exDifferPlus])).1
      cases b <;> simp [exDifferOld, exDifferPlus] at this
  · intro M M' hM _
    exact absurd (hM none trivial) (by simp [exDifferPlus])

end Cascade.Answer.Readings.FieldsOfReadings
