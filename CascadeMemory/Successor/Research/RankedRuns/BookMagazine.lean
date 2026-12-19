import Research.RankedRuns.Threshold
import COMMISSIONS.«B3-A13».state.Change

/-!
# A011 · Ranked runs: what "changed" and "wrong" say about the present (book and magazine)

Within the two-report setting of `Threshold`, each reading has its own best runs:
`bestWith c r F` = the runs consistent with declaring exactly `F` false, of minimal cost among
those.  "Changed" is `F = ∅`; "wrong" (the earlier report rejected) is `F = {false}`.

States `Bool × Bool` = (book on the table, magazine on the table).  The law `onlyBook` (after
`B3A13.Change.Table.onlyBook`): staying costs `0`, a step that keeps the magazine where it was costs
`1`, moving the magazine is forbidden (`⊤`).  The later report (time 1) is always "the book is on
the table".

* Witness A (`earlier = book off`): `sameA_present`: both readings give the present attribution
  "book on, magazine either way"; `sameA_past`: they disagree about the past ("book was off" vs
  "book was on").  They differ only about the past.
* Witness B (`earlier = book off, magazine on`): `diffB_present`: "changed" gives
  {(on, on)}, "wrong" gives "book on, magazine either way".  The earlier report carried information
  about the magazine that only the "changed" reading keeps.
* The threshold decides between them in the full model: `diffB_presentAttr_two` (error cost 2,
  "changed" strictly better: present {(on, on)}) and `diffB_presentAttr_one` (error cost 1, a
  three-way tie with rejecting either report: present "book on" or (off, on)).
-/

set_option autoImplicit false

namespace A011.RankedRuns

/-- Best runs among those declaring exactly `F` false. -/
def bestWith {W J : Type*} {n : ℕ} (c : Law W n) (r : J → Report W n) (F : Finset J) :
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

/-- The present attribution of the whole model, reduced to pairs. -/
theorem presentAttr_two [DecidablePred (· ∈ ψ)] [DecidablePred (· ∈ φ)] :
    presentAttr (law c) (reports ψ φ eψ eφ) =
      {b | ∃ a, ∀ a' b', c a b + (if a ∈ ψ then 0 else eψ) + (if b ∈ φ then 0 else eφ) ≤
        c a' b' + (if a' ∈ ψ then 0 else eψ) + (if b' ∈ φ then 0 else eφ)} := by
  rw [presentAttr_eq, show (Fin.last 1) = 1 from rfl, image_one]
  ext b
  simp only [best, Set.mem_ofPred_eq]
  have hr : ∀ a b : W, rank (law c) (reports ψ φ eψ eφ) (run2 a b) =
      c a b + (if a ∈ ψ then 0 else eψ) + (if b ∈ φ then 0 else eφ) := by
    intro a b; rw [rank_run2]; congr 2 <;> congr
  constructor
  · rintro ⟨a, H⟩; exact ⟨a, fun a' b' => by rw [← hr, ← hr]; exact H _⟩
  · rintro ⟨a, H⟩; refine ⟨a, fun h' => ?_⟩; rw [← run2_eta h', hr, hr]; exact H _ _

end TwoReport

namespace BookMagazine

open TwoReport
/- The states `C = (book on table, magazine on table)` and the set `bookOn` are B3-A13's own. -/
open B3A13.Change.Table (C bookOn)

/-- Only the book may move; moving costs `1`, staying `0`. -/
def onlyBook (w w' : C) : ℕ∞ := if w = w' then 0 else if w'.2 = w.2 then 1 else ⊤

abbrev bookOff : Set C := {w | w.1 = false}
/-- Book off and magazine on. -/
abbrev offOn : Set C := {w | w = (false, true)}

theorem onlyBook_refl (w : C) : onlyBook w w = 0 := by simp [onlyBook]

/-- **Witness A, present**: "changed" and "wrong" give the same present attribution. -/
theorem sameA_present :
    (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) ∅ = bookOn ∧
      (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) {false} =
        bookOn := by
  rw [image_one, image_one]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, mem_bestWith, consistent_two, run2_zero, run2_one,
      errCost_empty, errCost_false, onlyBook] <;> revert w <;> decide

/-- **Witness A, past**: they disagree about the earlier condition. -/
theorem sameA_past :
    (fun h : Run C 1 => h 0) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) ∅ = bookOff ∧
      (fun h : Run C 1 => h 0) '' bestWith (law onlyBook) (reports bookOff bookOn 1 1) {false} =
        bookOn := by
  rw [image_zero, image_zero]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, mem_bestWith, consistent_two, run2_zero, run2_one,
      errCost_empty, errCost_false, onlyBook] <;> revert w <;> decide

/-- **Witness B, present**: the earlier report "book off, magazine on" informs the present only on
the "changed" reading. -/
theorem diffB_present :
    (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports offOn bookOn 1 1) ∅ =
        {(true, true)} ∧
      (fun h : Run C 1 => h 1) '' bestWith (law onlyBook) (reports offOn bookOn 1 1) {false} =
        bookOn := by
  rw [image_one, image_one]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_bestWith, consistent_two,
      run2_zero, run2_one, errCost_empty, errCost_false, onlyBook] <;> revert w <;> decide

/-- **Witness B in the full model, error cost 2**: "changed" is strictly better and the present
attribution is {(on, on)}. -/
theorem diffB_presentAttr_two :
    presentAttr (law onlyBook) (reports offOn bookOn 2 2) = {(true, true)} := by
  rw [presentAttr_two]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, onlyBook]
  revert w; decide

/-- **Witness B in the full model, error cost 1**: a three-way tie (changed, earlier report wrong,
later report wrong, each of cost 1); the present attribution is "book on" together with
(off, on), the present of the run that rejects the later report. -/
theorem diffB_presentAttr_one :
    presentAttr (law onlyBook) (reports offOn bookOn 1 1) =
      {w | w.1 = true ∨ w = (false, true)} := by
  rw [presentAttr_two]
  ext w
  simp only [Set.mem_ofPred_eq, onlyBook]
  revert w; decide

/-- The threshold theorem agrees: with error cost 2 every most plausible explanation is
"changed" (`d = 1 < 2`). -/
theorem diffB_changed_unique :
    ∀ h F, MostPlausible (law onlyBook) (reports offOn bookOn 2 2) h F → F = ∅ := by
  have hdis : Disjoint offOn bookOn := by
    rw [Set.disjoint_left]; rintro ⟨b, m⟩ h1 h2; simp_all
  rw [changed_unique_iff_of_refl onlyBook_refl hdis ⟨(false, true), rfl⟩ ⟨(true, true), rfl⟩]
  have : gap onlyBook offOn bookOn ≤ 1 :=
    (gap_le (show ((false, true) : C) ∈ offOn from rfl)
      (show ((true, true) : C) ∈ bookOn from rfl)).trans (by simp [onlyBook])
  refine this.trans_lt ?_
  simp only [min_self]; decide

end BookMagazine

end A011.RankedRuns
