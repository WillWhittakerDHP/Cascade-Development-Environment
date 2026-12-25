import Cascade.Answer.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Moving a claim about a whole to other bearers

A claim about a whole `X` may say that every member has a property, that some member has it, or what the members'
amounts add up to.  What it says of `T`, another whole that may overlap `X` or a single member `{m}`, depends on which.

* "Every" passes to `T` for every property iff `X` covers `T`, and gives "some" in `T` iff the two overlap
  (`every_some_transfer_iff`).
* "Some" passes to `T` iff `T` covers the members of `X` at which the property is not known to fail
  (`every_some_transfer_iff`).
* A total bounds the total of `T` for all amounts that are nonnegative on `X` iff `X` covers `T`; it fixes the total of
  `T` iff, among the bearers whose amounts are not known, `T` has none or the same as `X` (`total_transfer_iff`).  So
  the total alone fixes the amount of no single member of a whole with two or more.

Totals of overlapping wholes count the overlap twice (`Finset.sum_union_inter`).  A nonempty whole with total at least
`t` has a member with at least the average (`Finset.exists_le_of_sum_le`).  That some member has a property, that a
given one has it, and that the members have it jointly need different witnesses (`witnesses_differ`, where the account
`ω` says that the bearer `ω` alone has the property).
-/

set_option autoImplicit false

namespace Cascade.Reference.Bearing
open Cascade.Answer

variable {C : Type}

theorem every_some_transfer_iff (X T E : Set C) :
    ((∀ P : C → Prop, (∀ b ∈ X, P b) → ∀ b ∈ T, P b) ↔ T ⊆ X) ∧
    ((∀ P : C → Prop, (∀ b ∈ X, P b) → ∃ b ∈ T, P b) ↔ (T ∩ X).Nonempty) ∧
    ((∀ P : C → Prop, (∀ b ∈ E, ¬ P b) → (∃ b ∈ X, P b) → ∃ b ∈ T, P b) ↔ X \ E ⊆ T) :=
  ⟨⟨fun h => h (· ∈ X) fun _ => id, fun h _ hP b hb => hP b (h hb)⟩,
    ⟨fun h => h (· ∈ X) fun _ => id, fun ⟨b, hT, hX⟩ _ hP => ⟨b, hT, hP b hX⟩⟩,
    ⟨fun h b hb => by
      obtain ⟨_, hc, rfl⟩ := h (· = b) (fun _ hc e => hb.2 (e ▸ hc)) ⟨b, hb.1, rfl⟩
      exact hc,
    fun h _ hE ⟨b, hb, hP⟩ => ⟨b, h ⟨hb, fun he => hE b he hP⟩, hP⟩⟩⟩

theorem total_transfer_iff [DecidableEq C] (X T E : Finset C) :
    ((∀ f : C → ℝ, (∀ b ∈ X, 0 ≤ f b) → ∑ b ∈ T, f b ≤ ∑ b ∈ X, f b) ↔ T ⊆ X) ∧
    ((∀ f g : C → ℝ, (∀ b ∈ E, f b = g b) → ∑ b ∈ X, f b = ∑ b ∈ X, g b →
        ∑ b ∈ T, f b = ∑ b ∈ T, g b) ↔ T \ E = ∅ ∨ T \ E = X \ E) := by
  refine ⟨⟨fun h b hb => by_contra fun hX => ?_, fun h f hf =>
    Finset.sum_le_sum_of_subset_of_nonneg h fun b hb _ => hf b hb⟩, fun h => ?_, fun h f g hE hX => ?_⟩
  · have := h (Pi.single b 1) fun c hc => by simp [Pi.single_apply]; split_ifs <;> norm_num
    simp [hb, hX] at this
    exact absurd this (by norm_num)
  · refine or_iff_not_imp_left.2 fun hT => ?_
    have hTX : T \ E ⊆ X \ E := fun b hb => by
      simp only [Finset.mem_sdiff] at hb ⊢
      refine ⟨by_contra fun hX => ?_, hb.2⟩
      simpa [Finset.sum_pi_single, hb.1, hX] using h (Pi.single b 1) 0
        (fun c hc => by simp [show c ≠ b by rintro rfl; exact hb.2 hc])
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hT
    have haX := hTX ha
    refine hTX.antisymm fun c hc => ?_
    simp only [Finset.mem_sdiff] at ha haX hc ⊢
    refine ⟨by_contra fun hcT => ?_, hc.2⟩
    simpa [Finset.sum_pi_single, ha.1, haX.1, hc.1, hcT] using h (Pi.single a 1) (Pi.single c 1) (fun b hb => by
      simp [show b ≠ a by rintro rfl; exact ha.2 hb, show b ≠ c by rintro rfl; exact hc.2 hb])
  · have key (S : Finset C) : ∑ b ∈ S, (f b - g b) = ∑ b ∈ S \ E, (f b - g b) :=
      (Finset.sum_subset Finset.sdiff_subset fun b hb hn => sub_eq_zero.2 (hE b (by simp_all))).symm
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, key] at hX ⊢
    rcases h with h | h <;> simp [h, hX]

theorem witnesses_differ :
    (Field.Determined Set.univ (fun ω : Bool => ∃ b, b = ω) True ∧
      ∀ b, Field.Underdetermined Set.univ (fun ω : Bool => b = ω)) ∧
    ((Set.univ : Set Bool).Nontrivial ∧ ∀ b : Bool, ¬ ({b} : Set Bool).Nontrivial) :=
  ⟨⟨⟨⟨true, trivial⟩, by simp⟩, fun b => ⟨b, trivial, !b, trivial, by simp⟩⟩, Set.nontrivial_univ, by simp⟩

end Cascade.Reference.Bearing
