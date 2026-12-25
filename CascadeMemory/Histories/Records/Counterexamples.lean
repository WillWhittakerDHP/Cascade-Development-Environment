import CascadeMemory.Histories.Records.Alignments

/-!
# Attribution of coverage, and fallible sources

* The count of occurrences that two reports support depends on how coverage is attributed.  In `cases2`, where source
  2's coverage is stated in its own names only, source 1's window lies in the covered interval and different leaks have
  different times, one count is left (`own_coverage_forces_alignment`).  `coverage_forces_iff` gives the exact
  condition for coverage to force two reported occurrences to be the same.
* With at most one faulty source, two independent reports of a leak settle that there is one, and a report with its
  copy does not (`corroboration_changes_present_answer`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records.Counterexamples
open Histories.Records Cascade.Answer

/-- The cases of `Examples.Corroboration`, but with source 2's coverage clause in **its own** names only:
"`m` was the only leak during `[0, 3]`". -/
def cases2 (rel : ℕ → ℕ → Prop) : Set Examples.Corroboration.Hist :=
  {h | ∃ a b, a ∈ h ∧ a ≤ 2 ∧ b ∈ h ∧ 1 ≤ b ∧ b ≤ 3 ∧ rel a b ∧ ∀ t ∈ h, t ≤ 3 → t = b}

theorem own_coverage_forces_alignment :
    Field (cases2 (fun _ _ => True)) Examples.Corroboration.count = {1} ∧ cases2 (· ≠ ·) = ∅ := by
  constructor
  · ext k
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨a, b, ha, ha2, hb, -, hb3, -, hcov⟩, rfl⟩
      have hab : a = b := hcov a ha (by omega)
      subst hab
      rw [Examples.Corroboration.count, Examples.Corroboration.count_pair ha (by omega) hb hb3
        (fun t ht ht3 => Or.inl (hcov t ht ht3))]
      simp
    · rintro rfl
      refine ⟨{1}, ⟨1, 1, by simp, by norm_num, by simp, le_rfl, by norm_num, trivial, ?_⟩, rfl⟩
      intro t ht _; simpa using ht
  · ext h
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, b, ha, ha2, hb, -, hb3, hne, hcov⟩
    exact hne (hcov a ha (by omega))

/-- A world: whether it leaks, whether observation process 0 is faulty, whether process 1 is. -/
abbrev FW := Bool × Bool × Bool

/-- A report "it leaks", sound unless its process is faulty. -/
def soundIf (fault : FW → Bool) (w : FW) : Prop := fault w = false → w.1 = true

/-- At most one observation process is faulty. -/
def oneFault (w : FW) : Prop := ¬ (w.2.1 = true ∧ w.2.2 = true)

/-- Two reports from independent processes. -/
def indepFam : Set FW := {w | oneFault w ∧ soundIf (fun w => w.2.1) w ∧ soundIf (fun w => w.2.2) w}

/-- A report and its copy: both tokens inherit process 0's fault. -/
def copyFam : Set FW := {w | oneFault w ∧ soundIf (fun w => w.2.1) w ∧ soundIf (fun w => w.2.1) w}

theorem corroboration_changes_present_answer :
    Field indepFam Prod.fst = {true} ∧ Field copyFam Prod.fst = {true, false} := by
  constructor
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff, indepFam, soundIf, oneFault,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨l, f0, f1⟩, ⟨hof, h0, h1⟩, rfl⟩
      cases l <;> cases f0 <;> cases f1 <;> simp_all
    · rintro rfl; exact ⟨(true, false, false), by simp, rfl⟩
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, copyFam, soundIf,
      oneFault, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, -, rfl⟩; cases w.1 <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(true, false, false), by simp, rfl⟩
      · exact ⟨(false, true, false), by simp, rfl⟩

end Cascade.Histories.Records.Counterexamples
