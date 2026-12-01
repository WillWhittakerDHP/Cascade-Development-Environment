import Cascade.Family
import Cascade.Bracket
import Mathlib.Order.GaloisConnection.Basic

/-!
# Cascade.Family.Hull — hulls of families of sets, and the two-search principle

For a family whose members are sets, the **hull** is the pair of its intersection and its union, and the
**concretization** of a pair `(L, U)` is the interval of sets between them; they form a Galois connection
(`hull_gc`).  Searching only the intersection and the union decides a monotone question soundly in both
directions (`hull_sound_yes`, `hull_sound_no`), and exactly — for **every** monotone question — iff the
family contains both (`twoSearch_exact_iff`); intervals do (`interval_bot_top`, `interval_exact`).  The hull of
a correlated family is sound but not complete (`hull_not_complete`, `hull_closure_strict`).

These are the inclusion instance of the bracket theorem and its converse (`Cascade.Bracket.decides`,
`Cascade.Bracket.twoSearch_iff_of_preorder`): antisymmetry turns "equivalent to a member" into membership
of the intersection and the union.  The module is separate from `Cascade.Family`, whose operations do not
need the bracket theorem.
-/

namespace Cascade.Family
open Cascade.Answer

/-! ## Hull and concretization: an actual Galois connection with a consumer -/

section Hull
variable {E : Type}

/-- Concretization of an interval `[L, U]` of structures (`L` in the dual order). -/
def conc (I : (Set E)ᵒᵈ × Set E) : Set (Set E) := {X | OrderDual.ofDual I.1 ⊆ X ∧ X ⊆ I.2}

/-- Hull of a family: its meet (guaranteed part) and join (possible part). -/
def hull (F : Set (Set E)) : (Set E)ᵒᵈ × Set E := (OrderDual.toDual (⋂₀ F), ⋃₀ F)

/-- **The hull is the best interval approximation**: `hull F ≤ I ↔ F ⊆ conc I`. -/
theorem hull_gc : GaloisConnection (hull (E := E)) conc := by
  intro F I
  simp only [hull, conc, Prod.le_def, OrderDual.toDual_le]
  constructor
  · rintro ⟨h1, h2⟩ X hX
    exact ⟨fun e he => (Set.mem_sInter.mp (h1 he)) X hX, fun e he => h2 ⟨X, hX, he⟩⟩
  · intro h
    refine ⟨fun e he => Set.mem_sInter.mpr fun X hX => (h hX).1 he, ?_⟩
    rintro e ⟨X, hX, he⟩
    exact (h hX).2 he

/-- A question on structures is monotone (upward closed): monotone along inclusion in the sense of
`Cascade.Bracket.Mono`. -/
def MonoQ (Q : Set E → Prop) : Prop := ∀ X Y, X ⊆ Y → Q X → Q Y

theorem monoQ_iff {Q : Set E → Prop} : MonoQ Q ↔ Cascade.Bracket.Mono (fun X Y : Set E => X ⊆ Y) Q := Iff.rfl

/-- Soundness of the upper search: if no answer `yes` is possible on the join, none is possible
in the family. -/
theorem hull_sound_yes {Q : Set E → Prop} (hQ : MonoQ Q) {F : Set (Set E)} :
    (∃ X ∈ F, Q X) → Q (⋃₀ F) :=
  Cascade.Bracket.exists_imp (fun _ hX => Set.subset_sUnion_of_mem hX) hQ

/-- Soundness of the lower search. -/
theorem hull_sound_no {Q : Set E → Prop} (hQ : MonoQ Q) {F : Set (Set E)} :
    (∃ X ∈ F, ¬ Q X) → ¬ Q (⋂₀ F) :=
  Cascade.Bracket.not_of_exists_not (fun _ hX => Set.sInter_subset_of_mem hX) hQ

/-- Under inclusion, the meet bottoms a family exactly when it is a member. -/
theorem bottoms_sInter_iff (F : Set (Set E)) :
    Cascade.Bracket.Bottoms (fun X Y : Set E => X ⊆ Y) F (⋂₀ F) ↔ ⋂₀ F ∈ F :=
  ⟨fun ⟨_, _, hX, h⟩ => (le_antisymm h (Set.sInter_subset_of_mem hX)) ▸ hX,
    fun h => Cascade.Bracket.bottoms_of_mem h fun _ hX => Set.sInter_subset_of_mem hX⟩

/-- Under inclusion, the join tops a family exactly when it is a member. -/
theorem tops_sUnion_iff (F : Set (Set E)) :
    Cascade.Bracket.Tops (fun X Y : Set E => X ⊆ Y) F (⋃₀ F) ↔ ⋃₀ F ∈ F :=
  ⟨fun ⟨_, _, hX, h⟩ => (le_antisymm (Set.subset_sUnion_of_mem hX) h) ▸ hX,
    fun h => Cascade.Bracket.tops_of_mem h fun _ hX => Set.subset_sUnion_of_mem hX⟩

/-- **Two-search exactness criterion.** The two searches (`Q` on the join, `Q` on the meet) decide
the possible answers of **every** monotone question exactly iff the family contains its own bottom
and top.  No nonemptiness hypothesis is needed: either side fails for the empty family.  This is the
inclusion instance of `Cascade.Bracket.twoSearch_iff_of_preorder`. -/
theorem twoSearch_exact_iff (F : Set (Set E)) :
    (∀ Q : Set E → Prop, MonoQ Q →
        ((∃ X ∈ F, Q X) ↔ Q (⋃₀ F)) ∧ ((∃ X ∈ F, ¬ Q X) ↔ ¬ Q (⋂₀ F))) ↔
      (⋂₀ F ∈ F ∧ ⋃₀ F ∈ F) :=
  (Cascade.Bracket.twoSearch_iff_of_preorder (le := fun X Y : Set E => X ⊆ Y) (Γ := F)
    (b := ⋂₀ F) (t := ⋃₀ F) (fun _ => subset_rfl) (fun _ _ _ => subset_trans)).trans (and_congr (bottoms_sInter_iff F) (tops_sUnion_iff F))

/-- Every nonempty interval contains its bottom and top, hence is decided exactly by two
searches. -/
theorem interval_bot_top {L U : Set E} (hLU : L ⊆ U) :
    ⋂₀ conc (OrderDual.toDual L, U) = L ∧ ⋃₀ conc (OrderDual.toDual L, U) = U := by
  have hL : L ∈ conc (OrderDual.toDual L, U) := ⟨le_rfl, hLU⟩
  have hU : U ∈ conc (OrderDual.toDual L, U) := ⟨hLU, le_rfl⟩
  refine ⟨le_antisymm (Set.sInter_subset_of_mem hL) ?_, le_antisymm ?_ (Set.subset_sUnion_of_mem hU)⟩
  · exact Set.subset_sInter fun X hX => hX.1
  · exact Set.sUnion_subset fun X hX => hX.2

theorem interval_exact {L U : Set E} (hLU : L ⊆ U) {Q : Set E → Prop} (hQ : MonoQ Q) :
    ((∃ X ∈ conc (OrderDual.toDual L, U), Q X) ↔ Q U) ∧
      ((∃ X ∈ conc (OrderDual.toDual L, U), ¬ Q X) ↔ ¬ Q L) := by
  have hb := interval_bot_top hLU
  have hL : L ∈ conc (OrderDual.toDual L, U) := ⟨le_rfl, hLU⟩
  have hU : U ∈ conc (OrderDual.toDual L, U) := ⟨hLU, le_rfl⟩
  have h1 : ⋂₀ conc (OrderDual.toDual L, U) ∈ conc (OrderDual.toDual L, U) := by
    rw [hb.1]; exact hL
  have h2 : ⋃₀ conc (OrderDual.toDual L, U) ∈ conc (OrderDual.toDual L, U) := by
    rw [hb.2]; exact hU
  have := (twoSearch_exact_iff (conc (OrderDual.toDual L, U))).mpr ⟨h1, h2⟩ Q hQ
  rwa [hb.1, hb.2] at this

/-- **The hull of a correlated family is not complete**: two alternatives, each without a
two-step passage `0 → 1 → 2`, whose join has one (invented passage). -/
theorem hull_not_complete :
    ∃ (F : Set (Set (Fin 3 × Fin 3))) (Q : Set (Fin 3 × Fin 3) → Prop), MonoQ Q ∧
      ¬ (∃ X ∈ F, Q X) ∧ Q (⋃₀ F) := by
  refine ⟨{{(0, 1)}, {(1, 2)}}, fun X => (0, 1) ∈ X ∧ (1, 2) ∈ X,
    fun X Y h hX => ⟨h hX.1, h hX.2⟩, ?_, ?_⟩
  · rintro ⟨X, hX, h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl <;> simp at h1 h2
  · exact ⟨⟨{(0, 1)}, by simp, rfl⟩, ⟨{(1, 2)}, by simp, rfl⟩⟩

/-- The closure `conc ∘ hull` can strictly enlarge a family: correlation is lost. -/
theorem hull_closure_strict :
    ∃ F : Set (Set (Fin 3 × Fin 3)), F ⊂ conc (hull F) := by
  refine ⟨{{(0, 1)}, {(1, 2)}}, ⟨hull_gc.le_u_l _, fun h => ?_⟩⟩
  have hmem : ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) ∈ conc (hull {{(0, 1)}, {(1, 2)}}) := by
    refine ⟨?_, ?_⟩
    · intro e he
      have h1 := Set.mem_sInter.mp he {(0, 1)} (by simp)
      have h2 := Set.mem_sInter.mp he {(1, 2)} (by simp)
      simp only [Set.mem_singleton_iff] at h1 h2
      rw [h1] at h2; simp at h2
    · rintro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact ⟨{(0, 1)}, by simp, rfl⟩
      · exact ⟨{(1, 2)}, by simp, rfl⟩
  have := h hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h'
  · have : ((1 : Fin 3), (2 : Fin 3)) ∈ ({(0, 1)} : Set (Fin 3 × Fin 3)) := by
      rw [← h']; simp
    simp at this
  · have : ((0 : Fin 3), (1 : Fin 3)) ∈ ({(1, 2)} : Set (Fin 3 × Fin 3)) := by
      rw [← h']; simp
    simp at this

end Hull

end Cascade.Family
