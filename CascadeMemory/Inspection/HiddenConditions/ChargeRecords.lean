import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# What a successful charge discloses, and which reading of the parts a tested record answers

A successful charge test and an untested record with the sewer observed to be charged, with the same odor reading, leave
the same insides, so every question about the inside has the same answers after either (`charge_act_or_observation`).
If some charged inside gives that odor reading, the question whether the test was made separates the two
(`charge_act_settled`).

Under `orgOut`, after a tested odor, whether a designated trap, check valve or cleanout is closed stays open
(`tested_odor`), while *every participant is closed* is settled as false.  Under `orgOut`, after a tested quiet reading,
*every participant is closed* is open, and so is whether a designated trap or check valve is closed; a designated
cleanout is settled as closed (`every_participant_closed`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.SealAndCheckValve

open Cascade.Answer Cascade.Family

theorem charge_act_or_observation (org : SealAndCheckValve.Org) (o : Bool) {A : Type} (q : Inside → A) :
    Field (restrict (Γ org) (ev true o)) (q ∘ Prod.fst) =
        q '' {x | x.sewer = .charged ∧ gasAtFixture org x = o} ∧
      Field (restrict (Γ org) fun m => ev false o m ∧ m.1.sewer = .charged) (q ∘ Prod.fst) =
        q '' {x | x.sewer = .charged ∧ gasAtFixture org x = o} := by
  constructor <;> ext a <;> constructor
  · rintro ⟨⟨x, t, o'⟩, ⟨hm, rfl, rfl⟩, rfl⟩
    simp only [Γ, lawful, Set.mem_ofPred_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hm
    exact ⟨x, ⟨hm.2, hm.1.symm⟩, rfl⟩
  · rintro ⟨x, ⟨hc, rfl⟩, rfl⟩
    exact ⟨(x, ⟨true, _⟩), ⟨by simp [Γ, lawful, gasAtFixture, hc], rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨x, t, o'⟩, ⟨hm, ⟨rfl, rfl⟩, hc⟩, rfl⟩
    simp only [Γ, lawful, Set.mem_ofPred_eq, Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨x, ⟨hc, hm.1.symm⟩, rfl⟩
  · rintro ⟨x, ⟨hc, rfl⟩, rfl⟩
    exact ⟨(x, ⟨false, gasAtFixture org x⟩), ⟨by simp [Γ, lawful], ⟨rfl, rfl⟩, hc⟩, rfl⟩

theorem charge_act_settled (org : SealAndCheckValve.Org) (o : Bool)
    (h : ∃ x : Inside, x.sewer = .charged ∧ gasAtFixture org x = o) :
    Field (restrict (Γ org) (ev true o)) (fun m => m.2.test) = {true} ∧
      Field (restrict (Γ org) fun m => ev false o m ∧ m.1.sewer = .charged) (fun m => m.2.test) = {false} := by
  obtain ⟨x, hc, rfl⟩ := h
  constructor <;> refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · exact ⟨(x, ⟨true, gasAtFixture org x⟩), ⟨by simp [Γ, lawful, hc], rfl, rfl⟩, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩; exact hm.2.1
  · exact ⟨(x, ⟨false, gasAtFixture org x⟩), ⟨by simp [Γ, lawful], ⟨rfl, rfl⟩, hc⟩, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩; exact hm.2.1.1

theorem every_participant_closed :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (fun m => orgOut.flatten.all (!passes · m.1)) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false))
        (fun m => orgOut.flatten.all (!passes · m.1)) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => !passes .trap m.1) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => !passes .check m.1) ∧
      Field.Determined (restrict (Γ orgOut) (ev true false)) (fun m => !passes .cleanout m.1) true := by
  have w : (xs 2 .closes .seated .clear .charged, (⟨true, false⟩ : Drain.Outside)) ∈
      restrict (Γ orgOut) (ev true false) := by decide
  refine ⟨⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .stuck .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩, ⟨_, w⟩, ?_⟩ <;>
  · rintro ⟨x, y⟩ hm; revert x y hm; decide

end Cascade.Inspection.HiddenConditions.SealAndCheckValve
