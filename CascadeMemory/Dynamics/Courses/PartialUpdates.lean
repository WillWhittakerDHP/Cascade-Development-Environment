import CascadeMemory.Dynamics.Courses.AffectedRegion
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Piecewise

/-!
# Where a difference can have spread when only some coordinates are updated

At stage `n` the coordinates in `U n` take the value that the law gives them, and the others keep theirs.  Both courses
use the same sets.

* The difference then lies in what the initial difference reaches in at most `n` stages of `D`
  (`differ_subset_iUnion`), so along `D`-paths (`iUnion_spread_const`).
* If every coordinate reads itself, exactly `n` stages suffice (`differ_subset_of_refl`).  Without this hypothesis they
  need not (`Examples.Kept.not_exact`).
* If the two courses update different sets, courses from one state can differ
  (`Examples.DifferentSets.differ_from_one_state`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses.AffectedRegion

variable {S V : Type*}

/-- What a coordinate reads when only the coordinates in `U` are updated: a coordinate outside `U` reads itself. -/
def ReadsWithin (D : S → S → Prop) (U : Set S) (x y : S) : Prop := (y ∈ U ∧ D x y) ∨ (y ∉ U ∧ x = y)

theorem IsLocal.piecewise {D : S → S → Prop} {F : (S → V) → S → V} (hF : IsLocal D F) (U : Set S)
    [DecidablePred (· ∈ U)] : IsLocal (ReadsWithin D U) fun c => U.piecewise (F c) c := by
  intro c c' y hy
  dsimp only
  by_cases h : y ∈ U
  · rw [Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_mem _ _ _ h]
    exact hF c c' y fun x hx => hy x (.inl ⟨h, hx⟩)
  · rw [Set.piecewise_eq_of_notMem _ _ _ h, Set.piecewise_eq_of_notMem _ _ _ h]
    exact hy y (.inr ⟨h, rfl⟩)

theorem spread_mono {D E : ℕ → S → S → Prop} (h : ∀ n x y, D n x y → E n x y) {A B : Set S} (hA : A ⊆ B) (n : ℕ) :
    spread D A n ⊆ spread E B n := by
  induction n with
  | zero => exact hA
  | succ n ih => exact fun y ⟨x, hx, hd⟩ => ⟨x, ih hx, h n x y hd⟩

theorem spread_readsWithin_subset (D : S → S → Prop) (U : ℕ → Set S) (A : Set S) (n : ℕ) :
    spread (fun k => ReadsWithin D (U k)) A n ⊆ ⋃ m ≤ n, spread (fun _ => D) A m := by
  induction n with
  | zero => exact fun y h => Set.mem_iUnion₂.2 ⟨0, le_rfl, h⟩
  | succ n ih =>
    rintro y ⟨x, hx, h⟩
    obtain ⟨m, hm, hx⟩ := Set.mem_iUnion₂.1 (ih hx)
    rcases h with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Set.mem_iUnion₂.2 ⟨m + 1, Nat.succ_le_succ hm, x, hx, h⟩
    · exact Set.mem_iUnion₂.2 ⟨m, hm.trans n.le_succ, hx⟩

theorem iUnion_spread_const (D : S → S → Prop) (A : Set S) :
    ⋃ n, spread (fun _ => D) A n = {y | ∃ x ∈ A, Relation.ReflTransGen D x y} := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing y with
    | zero => exact ⟨y, h, .refl⟩
    | succ n ih =>
      obtain ⟨z, hz, hd⟩ := h
      obtain ⟨x, hx, hp⟩ := ih z hz
      exact ⟨x, hx, hp.tail hd⟩
  · rintro ⟨x, hx, hp⟩
    induction hp with
    | refl => exact ⟨0, hx⟩
    | tail _ hd ih => exact ih.elim fun n hn => ⟨n + 1, _, hn, hd⟩

section Courses

variable {D : S → S → Prop} {F : (S → V) → S → V} (hF : IsLocal D F)
  (U : ℕ → Set S) [∀ n, DecidablePred (· ∈ U n)] (r r' : ℕ → S → V)
  (hr : ∀ n, r (n + 1) = (U n).piecewise (F (r n)) (r n))
  (hr' : ∀ n, r' (n + 1) = (U n).piecewise (F (r' n)) (r' n)) (n : ℕ)
include hF hr hr'

theorem differ_subset_spread_readsWithin :
    {y | r n y ≠ r' n y} ⊆ spread (fun k => ReadsWithin D (U k)) {y | r 0 y ≠ r' 0 y} n :=
  differ_subset_spread _ (fun k c => (U k).piecewise (F c) c) (fun k => hF.piecewise (U k)) r r' hr hr'
    n

theorem differ_subset_iUnion :
    {y | r n y ≠ r' n y} ⊆ ⋃ m ≤ n, spread (fun _ => D) {y | r 0 y ≠ r' 0 y} m :=
  (differ_subset_spread_readsWithin hF U r r' hr hr' n).trans (spread_readsWithin_subset D U _ n)

theorem differ_subset_of_refl (hD : ∀ x, D x x) :
    {y | r n y ≠ r' n y} ⊆ spread (fun _ => D) {y | r 0 y ≠ r' 0 y} n := by
  refine (differ_subset_spread_readsWithin hF U r r' hr hr' n).trans (spread_mono ?_ subset_rfl n)
  rintro k x y (⟨-, h⟩ | ⟨-, rfl⟩)
  exacts [h, hD _]

end Courses

namespace Examples.Kept

theorem not_exact :
    ∃ F : (Unit → Bool) → Unit → Bool, IsLocal (fun _ _ => False) F ∧
      ∃ r r' : ℕ → Unit → Bool, (∀ n, r (n + 1) = (∅ : Set Unit).piecewise (F (r n)) (r n)) ∧
        (∀ n, r' (n + 1) = (∅ : Set Unit).piecewise (F (r' n)) (r' n)) ∧
        ¬ {y | r 1 y ≠ r' 1 y} ⊆ spread (fun _ _ _ => False) {y | r 0 y ≠ r' 0 y} 1 := by
  refine ⟨fun _ _ => true, fun _ _ _ _ => rfl, fun _ _ => true, fun _ _ => false, by simp, by simp, fun h => ?_⟩
  obtain ⟨_, _, h⟩ := h (show () ∈ _ from Bool.true_eq_false_eq_False)
  exact h

end Examples.Kept

namespace Examples.DifferentSets

theorem differ_from_one_state :
    ∃ F : (Unit → Bool) → Unit → Bool, (∀ D, IsLocal D F) ∧
      ∃ c, (Set.univ : Set Unit).piecewise (F c) c ≠ (∅ : Set Unit).piecewise (F c) c := by
  refine ⟨fun _ _ => true, fun _ _ _ _ _ => rfl, fun _ => false, fun h => ?_⟩
  simpa using congrFun h ()

end Examples.DifferentSets

end Cascade.Dynamics.Courses.AffectedRegion
