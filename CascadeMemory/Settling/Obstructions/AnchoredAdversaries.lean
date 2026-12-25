import CascadeMemory.Settling.Obstructions.AdversarySystems
import CascadeMemory.Settling.Strategies.Settleability
import CascadeMemory.Choice.Transversal.Basic

/-!
# Anchored adversary systems

* `reports_fail_iff_one_system`: for a menu of reports, one adversary system
  serves every report; only the fibre depends on the report tried.
* `anchored_adversary`, `not_settleable_of_anchored`: an *anchored* adversary always keeps the
  cell of one fixed case `x`, when every agreement cell of `x` on at most
  `n` accessible tests is unwarranted.
* `blockCert_adversary`: a block-sensitivity certificate is an
  adversary system, and an anchored one (every part contains `x`).
-/

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.Schema
open Classical
open Choice.Transversal (jointCell)

variable {X Y ι O : Type}

theorem reports_fail_iff_one_system {J : Type} {β : J → Type} (R : X → Y → Prop)
    (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) (f : (j : J) → X → β j) :
    (∀ j, ¬ ReportSuffices R t A n Γ (f j)) ↔
      ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ ∀ j, ∃ b, OutcomeCells.cell Γ (f j) b ∈ F n := by
  constructor
  · intro h
    refine ⟨_, adversary_unsettleable R t A, fun j => ?_⟩
    have := h j
    unfold ReportSuffices at this
    push_neg at this
    exact this
  · rintro ⟨F, hF, hj⟩ j hs
    obtain ⟨b, hb⟩ := hj j
    exact not_settleable_of_adversary hF hb (hs b)

theorem anchored_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) (x : X)
    (hx : ∀ T : Finset ι, (↑T ⊆ A) → T.card ≤ n → ¬ ∃ y, ∀ z ∈ jointCell t ↑T Γ x, R z y) :
    Adversary R t A (fun k => {S | ∃ T : Finset ι, ↑T ⊆ A ∧ T.card + k ≤ n ∧ S = jointCell t ↑T Γ x})
    := by
  refine ⟨fun k S ⟨T, hT, hc, hS⟩ => hS ▸ hx T hT (by omega), ?_⟩
  rintro k S ⟨T, hT, hc, rfl⟩ i hi
  refine ⟨t i x, insert i T, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hT hj
  · have := Finset.card_insert_le i T; omega
  · ext z
    constructor
    · rintro ⟨⟨hz, hzT⟩, hzi⟩
      refine ⟨hz, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hzi
      · exact hzT j hj
    · rintro ⟨hz, hzT⟩
      exact ⟨⟨hz, fun j hj => hzT j (Finset.mem_insert_of_mem hj)⟩,
        hzT i (Finset.mem_insert_self i T)⟩

theorem not_settleable_of_anchored {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} (x : X)
    (hx : ∀ T : Finset ι, (↑T ⊆ A) → T.card ≤ n → ¬ ∃ y, ∀ z ∈ jointCell t ↑T Γ x, R z y) :
    ¬ Settleable R t A n Γ := by
  refine not_settleable_of_adversary (anchored_adversary R t A n Γ x hx) ⟨∅, by simp, by simp, ?_⟩
  ext z; simp [jointCell]

theorem blockCert_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (x : X) (B : Fin (n + 1) → Set ι) (hB : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (xs : Fin (n + 1) → X) (hag : ∀ j, ∀ i ∈ A, i ∉ B j → t i (xs j) = t i x)
    (hR : ∀ j y, ¬ (R x y ∧ R (xs j) y)) :
    Adversary R t A
      (fun k => {S | x ∈ S ∧ k + 1 ≤ (Finset.univ.filter (fun j => xs j ∈ S)).card}) := by
  refine ⟨fun k S ⟨hxS, hc⟩ ⟨y, hy⟩ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ : (Finset.univ.filter (fun j => xs j ∈ S)).Nonempty :=
      Finset.card_pos.mp (by omega)
    exact hR j y ⟨hy x hxS, hy _ (Finset.mem_filter.mp hj).2⟩
  · rintro k S ⟨hxS, hc⟩ i hi
    refine ⟨t i x, ⟨hxS, rfl⟩, ?_⟩
    have hsub : Finset.univ.filter (fun j => xs j ∈ S) ⊆
        Finset.univ.filter (fun j => xs j ∈ cell t S i (t i x)) ∪
          Finset.univ.filter (fun j => i ∈ B j) := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).2
      by_cases hiB : i ∈ B j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS, hag j i hi hiB⟩)
    have hone : (Finset.univ.filter (fun j => i ∈ B j)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      exact Set.disjoint_left.mp (hB a b hab) (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    show k + 1 ≤ _
    omega

end Cascade.Settling.Remedies
