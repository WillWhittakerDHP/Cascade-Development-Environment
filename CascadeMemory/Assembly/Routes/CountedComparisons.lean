import Cascade.TreeFamily
import Cascade.Assembly
import Mathlib

/-!
# Counted versions of the listed assembly routes

The shared-witness route returns its survivors with the number of steps it performs: tests of outside evidence, and
comparisons of two witnesses in removing repetitions from the message and in searching it.  Tests of inside evidence are
not counted.  The survivors are those of the route and the count is at most `shareCost` (`shareCount_spec`).  For single
interface values the bound is `ifaceCost` (`shareCost_singleton`).  When every outside part is allowed and their
interface values are distinct, `ifaceCost` is the number of pairs in the joint list plus `n + n * n` for `n` outside
parts (`ifaceCost_eq`).  The count itself can lie on either side of the number of pairs (`count_either_side`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Routes

open Cascade.Assembly Cascade.TreeFamily

variable {X Y W I : Type} [DecidableEq W] [DecidableEq I]

/-- `List.dedup`, with the number of comparisons performed. -/
def dedupCount : List W → List W × ℕ
  | [] => ([], 0)
  | a :: l =>
    let r := dedupCount l
    let t := anyCount (fun b => decide (a = b)) r.1
    (if t.1 then r.1 else a :: r.1, r.2 + t.2)

/-- The survivors of the shared-witness route, with the number of evidence tests and witness comparisons performed. -/
def shareCount (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (i : X → Bool) (o : Y → Bool) :
    List X × ℕ :=
  let e := filterCount (fun y => (o y, 1)) ys
  let m := dedupCount (e.1.flatMap κ)
  let s := filterCount (fun x => if i x then anyCount (fun p => decide (p.1 = p.2)) (ι x ×ˢ m.1) else (false, 0)) xs
  (s.1, e.2 + m.2 + s.2)

theorem dedupCount_spec (l : List W) :
    (dedupCount l).1 = l.dedup ∧ (dedupCount l).2 ≤ l.length * l.dedup.length := by
  induction l with
  | nil => simp [dedupCount]
  | cons a l ih =>
    have h := anyCount_snd_le (fun b => decide (a = b)) l.dedup
    simp only [dedupCount, ih.1, anyCount_fst]
    by_cases ha : a ∈ l
    · simp only [List.dedup_cons_of_mem ha, List.length_cons, Nat.succ_mul]
      exact ⟨by simp [ha], by omega⟩
    · simp only [List.dedup_cons_of_notMem ha, List.length_cons, Nat.succ_mul, Nat.mul_succ]
      exact ⟨by simp [ha], by omega⟩

theorem filterCount_snd_le_sum (f : X → Bool × ℕ) (b : X → ℕ) (h : ∀ x, (f x).2 ≤ b x) (xs : List X) :
    (filterCount f xs).2 ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp [filterCount]
  | cons x xs ih => simpa [filterCount] using Nat.add_le_add (h x) ih

theorem shareCount_spec (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (i : X → Bool) (o : Y → Bool) :
    (shareCount xs ys ι κ i o).1 = shareSurvivors xs ys ι κ i o ∧
      (shareCount xs ys ι κ i o).2 ≤ shareCost xs ys ι κ o := by
  have he := filterCount_snd_le (fun y => (o y, 1)) 1 ys fun _ _ => le_rfl
  have hm := dedupCount_spec ((ys.filter o).flatMap κ)
  have h₀ : (filterCount (fun y => (o y, 1)) ys).1 = ys.filter o := filterCount_fst _ _
  simp only [shareCount, h₀, hm.1]
  constructor
  · refine (filterCount_fst _ _).trans (List.filter_congr fun x _ => ?_)
    by_cases hi : i x
    · rw [Bool.eq_iff_iff]
      simp [hi, anyCount_fst, shareMsg]
    · simp [hi]
  · have hs := filterCount_snd_le_sum (fun x => if i x then anyCount (fun p => decide (p.1 = p.2))
      (ι x ×ˢ ((ys.filter o).flatMap κ).dedup) else (false, 0))
      (fun x => (ι x).length * ((ys.filter o).flatMap κ).dedup.length) (fun x => by
        split
        · exact (anyCount_snd_le _ _).trans (List.length_product _ _).le
        · simp) xs
    rw [List.sum_map_mul_right xs (fun x => (ι x).length)] at hs
    simp only [shareCost, shareMsg]
    have := hm.2
    omega

theorem shareCost_singleton (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (o : Y → Bool) :
    shareCost xs ys (fun x => [ι x]) (fun y => [κ y]) o = ifaceCost xs ys κ o := by
  simp [shareCost, ifaceCost, shareMsg, ifaceVals, ← List.map_eq_flatMap, Nat.cast_id]

theorem ifaceCost_eq (xs : List X) (ys : List Y) (κ : Y → I) (h : (ys.map κ).Nodup) :
    ifaceCost xs ys κ (fun _ => true) = ys.length + ys.length * ys.length + jointCost xs ys := by
  simp [ifaceCost, ifaceVals, jointCost, h.dedup]

theorem count_either_side :
    jointCost [()] [0, 1] <
        (shareCount [()] [0, 1] (fun _ => [0]) (fun y : Fin 2 => [y]) (fun _ => true) fun _ => true).2 ∧
      (shareCount [0, 1, 2, 3] [0, 1, 2, 3] (fun _ : Fin 4 => [()]) (fun _ : Fin 4 => [()]) (fun _ => true)
        fun _ => true).2 < jointCost [0, 1, 2, 3] [0, 1, 2, 3] := by
  decide

end Cascade.Assembly.Routes
