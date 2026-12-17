import Cascade.Answer.Field

/-!
# Gen9Coverage.TestContract — a prescribed test: what an absent result does and does not establish

Recovered from the pre-Gen 9 planning discussion (`Post_ASI_Pre_Gen9_Plan.md`, "Time must describe the operation
actually observed" and "This makes diagnosis useful without requiring a diagnosis engine to do everything", in
the material Will brought in): *a manufacturer's prescribed test can supply a particularly useful contract:
prerequisites, action, observation interval and expected result.  But those elements must remain separate.
Performing the action does not prove its prerequisites, and an unobserved expected result does not automatically
identify the failed member … That initially identifies a conflict among assumptions, not a uniquely failed pump.*

A contract says: if every prerequisite holds and the action is performed, the expected result follows.  The
situations are whatever the account ranges over (histories, in the source).  Over Version N's answer field:

* `some_prerequisite_fails`, `all_hold_determined_false` — action performed, result absent: "every prerequisite
  holds" is settled, negatively.  The prerequisites form a conflict.
* `single_underdetermined` — and yet a given prerequisite stays open as soon as the family has one situation
  where it holds and one where it fails: the absent result identifies no member.
* `conflict_minimal_iff` — the conflict is minimal (no prerequisite can be dropped from it) exactly when each
  prerequisite has a situation in which it alone fails.
* `culprit_of_others_established` — the test identifies prerequisite `i` once every other prerequisite is
  established on the family: what "discriminating observations" must supply.
* `result_does_not_prove_prerequisites` — performing the action and seeing the result leaves the prerequisites
  open whenever the result can also arise without them.

Whether a contract is true of a product, and which prerequisites it has, is supply.
-/

namespace Gen9Coverage.TestContract
open Cascade.Answer

variable {M ι : Type} (P : ι → M → Prop) (A E : M → Prop)

/-- The situations in which the contract holds, the action was performed, and the expected result was absent. -/
def Failed (Γ : Set M) : Set M := {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ ¬ E m}

variable {P A E} {Γ : Set M}

/-- Some prerequisite fails in every such situation. -/
theorem some_prerequisite_fails {m : M} (hm : m ∈ Failed P A E Γ) : ∃ i, ¬ P i m := by
  by_contra h
  exact hm.2.2.2 (hm.2.1 (fun i => by_contra fun hi => h ⟨i, hi⟩) hm.2.2.1)

/-- **"Every prerequisite holds" is settled: no.** -/
theorem all_hold_determined_false (hne : (Failed P A E Γ).Nonempty) :
    Field.Determined (Failed P A E Γ) (fun m => ∀ i, P i m) False :=
  ⟨hne, fun _ hm => eq_false fun hall => let ⟨i, hi⟩ := some_prerequisite_fails hm; hi (hall i)⟩

/-- **No member is identified**: a prerequisite that holds in one compatible situation and fails in another
stays open. -/
theorem single_underdetermined {i : ι} {m m' : M} (hm : m ∈ Failed P A E Γ) (hm' : m' ∈ Failed P A E Γ)
    (h : P i m) (h' : ¬ P i m') : Field.Underdetermined (Failed P A E Γ) (P i) :=
  ⟨m, hm, m', hm', fun he => h' (he ▸ h)⟩

/-- The prerequisites in `S` cannot all hold on the family. -/
def Conflict (Δ : Set M) (S : Set ι) : Prop := ∀ m ∈ Δ, ∃ i ∈ S, ¬ P i m

theorem conflict_univ : Conflict (P := P) (Failed P A E Γ) Set.univ :=
  fun _ hm => let ⟨i, hi⟩ := some_prerequisite_fails hm; ⟨i, trivial, hi⟩

/-- **The whole set of prerequisites is a minimal conflict exactly when each can fail alone.** -/
theorem conflict_minimal_iff (Δ : Set M) :
    (∀ i, ¬ Conflict (P := P) Δ (Set.univ \ {i})) ↔ ∀ i, ∃ m ∈ Δ, ∀ j, j ≠ i → P j m := by
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    by_contra hne
    apply h
    intro m hm
    by_contra hno
    exact hne ⟨m, hm, fun j hj => by_contra fun hP => hno ⟨j, ⟨trivial, hj⟩, hP⟩⟩
  · rintro ⟨m, hm, hall⟩ hc
    obtain ⟨j, ⟨-, hj⟩, hP⟩ := hc m hm
    exact hP (hall j hj)

/-- **The test identifies prerequisite `i` once all the others are established on the family.** -/
theorem culprit_of_others_established (hne : (Failed P A E Γ).Nonempty) (i : ι)
    (hother : ∀ j, j ≠ i → Field.Determined (Failed P A E Γ) (P j) True) :
    Field.Determined (Failed P A E Γ) (P i) False :=
  ⟨hne, fun m hm => eq_false fun hi => by
    obtain ⟨j, hj⟩ := some_prerequisite_fails hm
    by_cases hji : j = i
    · exact hj (hji ▸ hi)
    · exact hj (of_eq_true ((hother j hji).2 m hm))⟩

/-- **Seeing the expected result does not prove the prerequisites.**  On the situations where the contract
holds, the action was performed and the result was seen, "every prerequisite holds" is open as soon as the
result can also occur without them. -/
theorem result_does_not_prove_prerequisites {m m' : M}
    (hm : m ∈ {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m})
    (hm' : m' ∈ {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m})
    (h : ∀ i, P i m) (h' : ¬ ∀ i, P i m') :
    Field.Underdetermined {m | m ∈ Γ ∧ ((∀ i, P i m) → A m → E m) ∧ A m ∧ E m} (fun m => ∀ i, P i m) :=
  ⟨m, hm, m', hm', fun he => h' ((show (∀ i, P i m) = (∀ i, P i m') from he).mp h)⟩

/-! ## A two-prerequisite example

A situation records whether power is available, whether the passage is open, whether the switch was operated
and whether discharge was seen.  Discharge occurs exactly when all three hold. -/

namespace Example

/-- (power, passage, switch operated). -/
abbrev Sit := Bool × Bool × Bool

def prereq : Bool → Sit → Prop
  | true, s => s.1 = true
  | false, s => s.2.1 = true

def acted : Sit → Prop := fun s => s.2.2 = true
def discharged : Sit → Prop := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true

/-- Switch operated, no discharge: each prerequisite alone is open. -/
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

/-- The two prerequisites form a minimal conflict. -/
theorem minimal : ∀ b, ¬ Conflict (P := prereq) (Failed prereq acted discharged Set.univ) (Set.univ \ {b}) := by
  rw [conflict_minimal_iff]
  intro b
  cases b
  · exact ⟨(true, false, true),
      ⟨trivial, fun h _ => by have := h false; simp_all [prereq], rfl, by simp [discharged]⟩,
      fun j hj => by cases j <;> simp_all [prereq]⟩
  · exact ⟨(false, true, true),
      ⟨trivial, fun h _ => by have := h true; simp_all [prereq], rfl, by simp [discharged]⟩,
      fun j hj => by cases j <;> simp_all [prereq]⟩

end Example

end Gen9Coverage.TestContract
