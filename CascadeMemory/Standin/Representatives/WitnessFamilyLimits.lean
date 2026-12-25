import CascadeMemory.Standin.Representatives.WitnessFamilies

open Cascade.Representatives (Poss)


/-!
# Witness families: withdrawal, the two negations and nested histories

* A witness family of `G ∩ e` is one of `G` exactly when `G ∩ e` and `G` have the same possible questions
  (`fresh_survives_withdrawal_iff`); the family `{{0}, {1}}` for the cap of `CapExample` is one (`CapFresh.survives`).
* One family can be a witness family for both readings of negation although the report is undetermined of a member of
  the carrier (`BothReadings.serves_both`).
* Two families with the same possible questions can differ in them after a cap (`CapUndetermined.undetermined`).
* For nested histories `reuse` can exceed the largest `fresh` (`NestedGap.nested_gap`).
-/

namespace Cascade.Standin.Representatives.WitnessFamilies.Limits

open Set

section General
variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q}

theorem fresh_survives_withdrawal_iff {G e W : Set M} (hW : Witness sat Qs (G ∩ e) W) :
    Witness sat Qs G W ↔ Same sat Qs (G ∩ e) G := by
  constructor
  · intro h q hq
    exact (hW.2 q hq).symm.trans (h.2 q hq)
  · intro h
    exact ⟨hW.1.trans inter_subset_left, fun q hq => (hW.2 q hq).trans (h q hq)⟩

end General

/-! For the questions of `CapExample`, a witness family after the cap is one without it. -/
namespace CapFresh
open Examples.CapExample

theorem fresh : Witness sat univ (Examples.CapExample.G ∩ cap) {{0}, {1}} := by
  rw [G_inter_cap]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem survives : Witness sat univ Examples.CapExample.G {{0}, {1}} :=
  (fresh_survives_withdrawal_iff CapFresh.fresh).2 cap_same_profile

end CapFresh

/-! The report of `NegationExample`, with the questions "contains `i`" only. -/
namespace BothReadings
open Examples.NegationExample


theorem un_meets : Examples.NegationExample.G ∩ R.un ≠ ∅ := by
  intro h
  have : (∅ : Finset (Fin 2)) ∈ Examples.NegationExample.G ∩ R.un := ⟨mem_univ _, rfl⟩
  rw [h] at this; exact this

theorem weak_carrier : weakNeg R Examples.NegationExample.G = {∅, {0, 1}} := by
  ext x
  simp only [weakNeg, R, Examples.NegationExample.G, mem_inter_iff, mem_univ, true_and, mem_union, mem_setOf_eq,
    mem_singleton_iff, mem_insert_iff]
  revert x; decide

theorem serves_both :
    Examples.NegationExample.G ∩ R.un ≠ ∅ ∧
      strongNeg R Examples.NegationExample.G ≠ weakNeg R Examples.NegationExample.G ∧
      Witness Examples.CapExample.sat univ (strongNeg R Examples.NegationExample.G) {{0, 1}} ∧
      Witness Examples.CapExample.sat univ (weakNeg R Examples.NegationExample.G) {{0, 1}} := by
  refine ⟨un_meets, readings_differ, ?_, ?_⟩
  · rw [strong_carrier]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  · rw [weak_carrier]
    refine (witness_iff (by intro x hx; simp at hx; simp [hx])).2 ?_
    rintro i - -
    exact ⟨{0, 1}, rfl, by fin_cases i <;> simp [Examples.CapExample.sat]⟩

end BothReadings

/-! The families `{{0, 1}}` and `CapExample.G` before and after the cap. -/
namespace CapUndetermined
open Examples.CapExample

theorem undetermined :
    Same sat univ ({{0, 1}} : Set (Finset (Fin 2))) Examples.CapExample.G ∧
      ¬ Same sat univ (({{0, 1}} : Set (Finset (Fin 2))) ∩ cap) (Examples.CapExample.G ∩ cap) := by
  constructor
  · intro q _
    constructor
    · exact Poss.mono (by intro x hx; simp only [mem_singleton_iff] at hx; simp [hx, Examples.CapExample.G])
    · rintro -; exact ⟨{0, 1}, rfl, by fin_cases q <;> simp [sat]⟩
  · intro h
    have hp : Representatives.Poss sat (Examples.CapExample.G ∩ cap) (0 : Fin 2) := by
      rw [G_inter_cap]; exact ⟨{0}, by simp, by simp [sat]⟩
    obtain ⟨x, ⟨hx, hc⟩, -⟩ := (h 0 (mem_univ _)).2 hp
    simp only [mem_singleton_iff] at hx
    subst hx
    exact top_not_in_cap hc

end CapUndetermined

/-! Members `0`, `1`, `2`; question `0` is true of `0` and `2`, question `1` of `1` and `2`, question `2` of `2` alone;
the histories are `E false = {0, 1}` and `E true = {0, 1, 2}`. -/
namespace NestedGap

def sat (x q : Fin 3) : Prop :=
  (x, q) ∈ ({(0, 0), (2, 0), (1, 1), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3))

instance (x q : Fin 3) : Decidable (sat x q) := by unfold sat; infer_instance

def Ef : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => Finset.univ

def E (j : Bool) : Set (Fin 3) := ↑(Ef j)

def G : Finset (Fin 3) := Finset.univ

def J : Finset Bool := Finset.univ

theorem nested : E false ⊆ E «true» := by intro x _; simp [E, Ef]

theorem fresh_small_le : fresh sat univ E NestedGap.G false ≤ 2 := by
  have hw : Witness sat univ ((↑NestedGap.G : Set (Fin 3)) ∩ E false) ↑({0, 1} : Finset (Fin 3)) := by
    refine (witness_iff ?_).2 ?_
    · intro y hy; exact ⟨by simp [NestedGap.G], hy⟩
    · rintro q - ⟨x, ⟨-, hx⟩, hq⟩
      have key : ∀ x q : Fin 3, x ∈ Ef false → sat x q →
          ∃ y ∈ ({0, 1} : Finset (Fin 3)), sat y q := by decide
      obtain ⟨y, hy, hyq⟩ := key x q hx hq
      exact ⟨y, by exact_mod_cast hy, hyq⟩
  exact Nat.sInf_le ⟨_, hw, rfl⟩

theorem fresh_large_le : fresh sat univ E NestedGap.G true ≤ 1 := by
  have hw : Witness sat univ ((↑NestedGap.G : Set (Fin 3)) ∩ E true) ↑({2} : Finset (Fin 3)) := by
    refine (witness_iff ?_).2 ?_
    · intro y _; exact ⟨by simp [NestedGap.G], by simp [E, Ef]⟩
    · rintro q - ⟨x, ⟨-, hx⟩, hq⟩
      have key : ∀ x q : Fin 3, x ∈ Ef true → sat x q →
          ∃ y ∈ ({2} : Finset (Fin 3)), sat y q := by decide
      obtain ⟨y, hy, hyq⟩ := key x q hx hq
      exact ⟨y, by exact_mod_cast hy, hyq⟩
  exact Nat.sInf_le ⟨_, hw, rfl⟩

theorem reuse_ge : 3 ≤ reuse sat univ E NestedGap.G J := by
  refine le_csInf (reuse_nonempty NestedGap.G J) ?_
  rintro n ⟨W, hW, rfl⟩
  have h := (serves_iff hW.1).1 hW
  have mem : ∀ (j : Bool) (q x : Fin 3), x ∈ Ef j → sat x q →
      (∀ y, y ∈ Ef j → sat y q → y = x) → x ∈ W := by
    intro j q x hx hq huniq
    obtain ⟨y, hyW, hyE, hyq⟩ :=
      h j (Finset.mem_univ _) q (mem_univ _) ⟨x, Finset.mem_univ _, hx, hq⟩
    exact huniq y hyE hyq ▸ hyW
  have h0 : (0 : Fin 3) ∈ W := mem false 0 0 (by decide) (by decide) (by decide)
  have h1 : (1 : Fin 3) ∈ W := mem false 1 1 (by decide) (by decide) (by decide)
  have h2 : (2 : Fin 3) ∈ W := mem true 2 2 (by decide) (by decide) (by decide)
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ W := by
    intro x _; fin_cases x <;> assumption
  simpa using Finset.card_le_card hsub

theorem nested_gap :
    E false ⊆ E true ∧ fresh sat univ E NestedGap.G false ≤ 2 ∧ fresh sat univ E NestedGap.G true ≤ 1 ∧
      3 ≤ reuse sat univ E NestedGap.G J :=
  ⟨nested, fresh_small_le, fresh_large_le, reuse_ge⟩

end NestedGap

end Cascade.Standin.Representatives.WitnessFamilies.Limits
