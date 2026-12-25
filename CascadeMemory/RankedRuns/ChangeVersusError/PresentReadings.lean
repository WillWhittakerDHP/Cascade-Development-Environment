import CascadeMemory.RankedRuns.ChangeVersusError.Threshold
import CascadeMemory.Inquiry.ChangeVersusRevision.Change

/-!
# What "changed" and "wrong" say about the present, for two reports

Each reading has its own best runs: `bestWith c r F` is the set of runs consistent with declaring exactly `F` false, of
minimal cost among those.  In the two-report setting of `Threshold`, "changed" is `F = ∅` and "wrong" (the earlier
report rejected) is `F = {false}`.

In the example the states `Bool × Bool` say whether a book and whether a magazine is on a table.  Under the law
`onlyBook` staying costs `0`, moving the book alone `1`, and moving the magazine is forbidden (`⊤`).  The later report
is "the book is on the table" and the earlier one "the book is off".  Both readings give the present attribution "book
on" (`sameA_present`) and they disagree about the past (`sameA_past`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

/-- Best runs among those declaring exactly `F` false. -/
def bestWith {W J : Type*} {n : ℕ} (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) (F : Finset J) :
    Set (Run W n) :=
  {h | Consistent r h F ∧ ∀ h', Consistent r h' F → cost c r h F ≤ cost c r h' F}

namespace TwoReport

variable {W : Type*} {c : W → W → ℕ∞} {ψ φ : Set W} {eψ eφ : ℕ∞}

theorem run2_eta (h : Run W 1) : run2 (h 0) (h 1) = h := by
  funext i; fin_cases i <;> rfl

@[simp] theorem run2_zero (a b : W) : run2 a b 0 = a := rfl
@[simp] theorem run2_one (a b : W) : run2 a b 1 = b := rfl

theorem consistent_two (h : Run W 1) (F : Finset Bool) :
    Consistent (reports ψ φ eψ eφ) h F ↔ (false ∈ F ↔ h 0 ∉ ψ) ∧ (true ∈ F ↔ h 1 ∉ φ) := by
  unfold Consistent; rw [Bool.forall_bool]; rfl

theorem cost_two (h : Run W 1) (F : Finset Bool) :
    cost (law c) (reports ψ φ eψ eφ) h F = c (h 0) (h 1) + errCost (reports ψ φ eψ eφ) F := by
  simp only [cost, stepCost, law, Fin.sum_univ_one]; rfl

theorem mem_bestWith (h : Run W 1) (F : Finset Bool) :
    h ∈ bestWith (law c) (reports ψ φ eψ eφ) F ↔
      Consistent (reports ψ φ eψ eφ) h F ∧
        ∀ a' b', Consistent (reports ψ φ eψ eφ) (run2 a' b') F →
          c (h 0) (h 1) + errCost (reports ψ φ eψ eφ) F ≤
            c a' b' + errCost (reports ψ φ eψ eφ) F := by
  simp only [bestWith, Set.mem_ofPred_eq, cost_two]
  apply and_congr_right; intro _
  constructor
  · intro H a' b' hc; simpa using H _ hc
  · intro H h' hc; rw [← run2_eta h'] at hc ⊢; simpa using H _ _ hc

theorem image_one (S : Set (Run W 1)) : (fun h : Run W 1 => h 1) '' S = {b | ∃ a, run2 a b ∈ S} := by
  ext b; constructor
  · rintro ⟨h, hS, rfl⟩; exact ⟨h 0, by rwa [run2_eta]⟩
  · rintro ⟨a, ha⟩; exact ⟨_, ha, rfl⟩

theorem image_zero (S : Set (Run W 1)) : (fun h : Run W 1 => h 0) '' S = {a | ∃ b, run2 a b ∈ S} := by
  ext a; constructor
  · rintro ⟨h, hS, rfl⟩; exact ⟨h 1, by rwa [run2_eta]⟩
  · rintro ⟨b, hb⟩; exact ⟨_, hb, rfl⟩

theorem errCost_empty : errCost (reports ψ φ eψ eφ) ∅ = 0 := by simp [errCost]

theorem errCost_false : errCost (reports ψ φ eψ eφ) {false} = eψ := by simp [errCost, reports]

end TwoReport

namespace TwoReport.Examples.BookMagazine

open TwoReport
open Inquiry.ChangeVersusRevision.Examples.BookTable (C bookOn)

/-- Only the book may move; moving costs `1`, staying `0`. -/
def onlyBook (w w' : C) : ℕ∞ := if w = w' then 0 else if w'.2 = w.2 then 1 else ⊤

abbrev bookOff : Set C := {w | w.1 = false}

theorem sameA_present :
    (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) ∅ = bookOn ∧
      (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) {false} =
        bookOn := by
  rw [image_one, image_one]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, mem_bestWith, consistent_two, run2_zero, run2_one,
      errCost_empty, errCost_false, onlyBook] <;> revert w <;> decide

theorem sameA_past :
    (fun h : Run C 1 => h 0) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) ∅ = bookOff ∧
      (fun h : Run C 1 => h 0) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) {false} =
        bookOn := by
  rw [image_zero, image_zero]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, mem_bestWith, consistent_two, run2_zero, run2_one,
      errCost_empty, errCost_false, onlyBook] <;> revert w <;> decide

end TwoReport.Examples.BookMagazine

end Cascade.RankedRuns
