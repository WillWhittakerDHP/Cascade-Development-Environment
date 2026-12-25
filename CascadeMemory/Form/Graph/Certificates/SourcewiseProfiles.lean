import CascadeMemory.Form.Graph.Certificates.CutsAndBundles

/-!
# Profiles are not determined source by source

Two presentations can have equal profiles whenever some source is withdrawn, in particular under each source alone,
and different profiles with both sources available (`profile_sourcewise_not_joint`).  In the example `round` and `path`
are two ways to connect three vertices in both directions; one source forbids the first, the other the second, and the
claim that every vertex reaches every other tells the presentation from the one that forbids nothing.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles.Examples.SourcewiseProfiles

open Relation

def round : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
def path : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 1), (1, 0)}

/-- `false` forbids `round` and `true` forbids `path`. -/
def P : Set (Set (Fin 3 × Fin 3) × Set Bool) := {(round, {false}), (path, {true})}

theorem reach_round (x y : Fin 3) : Reach round x y := by
  have h01 : Reach round 0 1 := .single (by simp [round])
  have h12 : Reach round 1 2 := .single (by simp [round])
  have h20 : Reach round 2 0 := .single (by simp [round])
  fin_cases x <;> fin_cases y <;>
    first | exact .refl | assumption | exact h01.trans h12 | exact h12.trans h20 | exact h20.trans h01

theorem reach_path (x y : Fin 3) : Reach path x y := by
  have h01 : Reach path 0 1 := .single (by simp [path])
  have h12 : Reach path 1 2 := .single (by simp [path])
  have h21 : Reach path 2 1 := .single (by simp [path])
  have h10 : Reach path 1 0 := .single (by simp [path])
  fin_cases x <;> fin_cases y <;>
    first | exact .refl | assumption | exact h01.trans h12 | exact h21.trans h10

theorem round_or_path_subset {F : Set (Fin 3 × Fin 3)} (hF : F ⊆ round ∪ path) (h : ∀ x y, Reach F x y) :
    round ⊆ F ∨ path ⊆ F := by
  have out x y (hxy : x ≠ y) : ∃ z, (x, z) ∈ F :=
    ((ReflTransGen.cases_head (h x y)).resolve_left hxy).imp fun _ => And.left
  have into x y (hxy : x ≠ y) : ∃ z, (z, y) ∈ F :=
    ((ReflTransGen.cases_tail (h x y)).resolve_left hxy.symm).imp fun _ => And.right
  have h01 : (0, 1) ∈ F := by
    obtain ⟨z, hz⟩ := out 0 1 (by decide)
    have := hF hz; simp [round, path] at this; exact this ▸ hz
  have h12 : (1, 2) ∈ F := by
    obtain ⟨z, hz⟩ := into 0 2 (by decide)
    have := hF hz; simp [round, path] at this; exact this ▸ hz
  by_cases h20 : (2, 0) ∈ F
  · left; rintro _ (rfl | rfl | rfl) <;> assumption
  · right
    obtain ⟨z, hz⟩ := out 2 0 (by decide)
    obtain ⟨y, hy⟩ := into 1 0 (by decide)
    have hz' := hF hz
    have hy' := hF hy
    simp [round, path] at hz' hy'
    have h21 : (2, 1) ∈ F := by grind
    have h10 : (1, 0) ∈ F := by grind
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption

theorem profile_sourcewise_not_joint :
    (∀ A, A ≠ Set.univ → Profile (Models (round ∪ path) P A) = Profile (Models (round ∪ path) ∅ A)) ∧
      Reach round ∈ Profile (Models (round ∪ path) (∅ : Set (_ × Set Bool)) Set.univ) ∧
      Reach round ∉ Profile (Models (round ∪ path) P Set.univ) := by
  have mem A F : F ∈ Models (round ∪ path) P A ↔
      F ⊆ round ∪ path ∧ (false ∈ A → ¬ round ⊆ F) ∧ (true ∈ A → ¬ path ⊆ F) := by
    simp [Models, AllowedBy, active, P, or_imp, forall_and, and_imp]
  have all A F : F ∈ Models (round ∪ path) (∅ : Set (_ × Set Bool)) A ↔ F ⊆ round ∪ path := by
    simp [Models, AllowedBy, active]
  refine ⟨fun A hA => Set.Subset.antisymm (Set.image_mono fun F hF => (all A F).2 ((mem A F).1 hF).1) ?_,
    ⟨round, (all _ _).2 Set.subset_union_left, rfl⟩, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    by_cases hr : ∀ x y, Reach F x y
    · have eq {G : Set (Fin 3 × Fin 3)} (hG : ∀ x y, Reach G x y) : Reach G = Reach F :=
        funext fun x => funext fun y => propext ⟨fun _ => hr x y, fun _ => hG x y⟩
      have ne1 : ¬ path ⊆ round := fun h => by simpa [round] using h (show (2, 1) ∈ path by simp [path])
      have ne2 : ¬ round ⊆ path := fun h => by simpa [path] using h (show (2, 0) ∈ round by simp [round])
      by_cases h0 : false ∈ A
      · have h1 : true ∉ A := fun h1 => hA (Set.eq_univ_of_forall (by simp [h0, h1]))
        exact ⟨path, (mem A _).2 ⟨Set.subset_union_right, fun _ => ne2, fun h => absurd h h1⟩, eq reach_path⟩
      · exact ⟨round, (mem A _).2 ⟨Set.subset_union_left, fun h => absurd h h0, fun _ => ne1⟩, eq reach_round⟩
    · exact ⟨F, (mem A F).2 ⟨(all A F).1 hF, fun _ h => hr fun x y => (reach_round x y).mono h,
        fun _ h => hr fun x y => (reach_path x y).mono h⟩, rfl⟩
  · rintro ⟨F, hF, e⟩
    obtain ⟨hU, h0, h1⟩ := (mem _ F).1 hF
    exact (round_or_path_subset hU fun x y => e ▸ reach_round x y).elim (h0 trivial) (h1 trivial)

end Cascade.Form.Graph.Certificates.CutsAndBundles.Examples.SourcewiseProfiles
