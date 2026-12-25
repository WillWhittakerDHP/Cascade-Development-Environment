import Cascade.Answer.Field
import CascadeMemory.Withdrawal.Supports.Nogoods

/-!
# A prescribed test with an absent result

A test has a contract: if every prerequisite `P i` holds and the action `A` is performed, the expected result `E`
follows. `Failed` is the family of situations where the contract holds, the action was performed and the result was
absent.

* `some_prerequisite_fails`, `all_hold_determined_false`: some prerequisite fails, so on a nonempty family "every
  prerequisite holds" is determined false.  The prerequisites together are inconsistent on `Failed` (`conflict_univ`).
* `single_underdetermined`: a given prerequisite is open as soon as the family has one situation where it holds and one
  where it fails.
* `conflict_minimal_iff`: no prerequisite can be dropped from this inconsistent set exactly when for each prerequisite
  there is a situation in which all the others hold.
* `culprit_of_others_established`: on a nonempty family, prerequisite `i` is determined false once every other
  prerequisite is determined true.
* `result_does_not_prove_prerequisites`: when the action was performed and the result seen, the prerequisites are open
  if some such situation has them all and some does not.
-/

namespace Cascade.Support.Conflicts
open Cascade.Answer
open Withdrawal.Supports (Inconsistent)

variable {M ι : Type} (P : ι → M → Prop) (A E : M → Prop)

/-- The situations in which the contract holds, the action was performed, and the expected result was absent. -/
def Failed (Γ : Set M) : Set M := {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ ¬ E m}

variable {P A E} {Γ : Set M}

theorem some_prerequisite_fails {m : M} (hm : m ∈ Failed P A E Γ) : ∃ i, ¬ P i m := by
  by_contra h
  exact hm.2.2.2 (hm.2.1 (fun i => by_contra fun hi => h ⟨i, hi⟩) hm.2.2.1)

theorem all_hold_determined_false (hne : (Failed P A E Γ).Nonempty) :
    Field.Determined (Failed P A E Γ) (fun m => ∀ i, P i m) False :=
  ⟨hne, fun _ hm => eq_false fun hall => let ⟨i, hi⟩ := some_prerequisite_fails hm; hi (hall i)⟩

theorem single_underdetermined {i : ι} {m m' : M} (hm : m ∈ Failed P A E Γ) (hm' : m' ∈ Failed P A E Γ)
    (h : P i m) (h' : ¬ P i m') : Field.Underdetermined (Failed P A E Γ) (P i) :=
  ⟨m, hm, m', hm', fun he => h' (he ▸ h)⟩

theorem conflict_univ : Inconsistent (Failed P A E Γ) P Set.univ :=
  Set.eq_empty_of_forall_notMem fun _ hm => let ⟨i, hi⟩ := some_prerequisite_fails hm.1; hi (hm.2 i trivial)

theorem conflict_minimal_iff (Δ : Set M) :
    (∀ i, ¬ Inconsistent Δ P (Set.univ \ {i})) ↔ ∀ i, ∃ m ∈ Δ, ∀ j, j ≠ i → P j m := by
  simp [Inconsistent, fam, Set.eq_empty_iff_forall_notMem]

theorem culprit_of_others_established (hne : (Failed P A E Γ).Nonempty) (i : ι)
    (hother : ∀ j, j ≠ i → Field.Determined (Failed P A E Γ) (P j) True) :
    Field.Determined (Failed P A E Γ) (P i) False :=
  ⟨hne, fun m hm => eq_false fun hi => by
    obtain ⟨j, hj⟩ := some_prerequisite_fails hm
    by_cases hji : j = i
    · exact hj (hji ▸ hi)
    · exact hj (of_eq_true ((hother j hji).2 m hm))⟩

theorem result_does_not_prove_prerequisites {m m' : M}
    (hm : m ∈ {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m})
    (hm' : m' ∈ {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m})
    (h : ∀ i, P i m) (h' : ¬ ∀ i, P i m') :
    Field.Underdetermined {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m} (fun m => ∀ i, P i m) :=
  ⟨m, hm, m', hm', fun he => h' ((show (∀ i, P i m) = (∀ i, P i m') from he).mp h)⟩

/-! ## A two-prerequisite example

A situation records whether power is available, whether the passage is open, whether the switch was operated
and whether discharge was seen.  Discharge occurs exactly when all three hold. -/

namespace Examples.PrescribedTest

/-- (power, passage, switch operated). -/
abbrev Sit := Bool × Bool × Bool

def prereq : Bool → Sit → Prop
  | true, s => s.1 = true
  | false, s => s.2.1 = true

def acted : Sit → Prop := fun s => s.2.2 = true
def discharged : Sit → Prop := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true

theorem each_open (b : Bool) :
    Field.Underdetermined (Failed prereq acted discharged Set.univ) (prereq b) := by
  cases b
  · exact single_underdetermined (m := (false, true, true)) (m' := (true, false, true))
      ⟨trivial, fun _ _ => by simp_all [prereq], rfl, by simp [discharged]⟩
      ⟨trivial, fun h _ => by have := h false; simp_all [prereq], rfl, by simp [discharged]⟩
      rfl (by simp [prereq])
  · exact single_underdetermined (m := (true, false, true)) (m' := (false, true, true))
      ⟨trivial, fun h _ => by have := h false; simp_all [prereq], rfl, by simp [discharged]⟩
      ⟨trivial, fun h _ => by have := h true; simp_all [prereq], rfl, by simp [discharged]⟩
      rfl (by simp [prereq])

theorem minimal : ∀ b, ¬ Inconsistent (Failed prereq acted discharged Set.univ) prereq (Set.univ \ {b}) := by
  rw [conflict_minimal_iff]
  intro b
  cases b
  · exact ⟨(true, false, true),
      ⟨trivial, fun h _ => by have := h false; simp_all [prereq], rfl, by simp [discharged]⟩,
      fun j hj => by cases j <;> simp_all [prereq]⟩
  · exact ⟨(false, true, true),
      ⟨trivial, fun h _ => by have := h true; simp_all [prereq], rfl, by simp [discharged]⟩,
      fun j hj => by cases j <;> simp_all [prereq]⟩

end Examples.PrescribedTest

end Cascade.Support.Conflicts
