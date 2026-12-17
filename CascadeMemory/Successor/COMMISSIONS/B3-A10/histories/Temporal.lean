import Cascade.Answer.Field
import Mathlib.Tactic

/-!
# B3-A10 · Temporal claims: what durations settle, and when "did not respond" is warranted

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

PA-C07 lists condition words whose time-like meanings differ: passage at an instant, an achieved
episode, worsening between comparable dates, and "was called for and did not respond".  The
preparation's `Time/Menus.lean` proved, for real time, that durations are invariant under translation,
reflection and exchange of pieces of a window, so a record of durations cannot settle a question such a
rearrangement changes.  Here the principle is made exact for discrete windows:

* **A duration record settles exactly the rearrangement-invariant claims.**  The *occupation profile*
  of a history over a window counts the occasions spent at each value; every time-in-condition is read
  from it.  A claim is a function of the occupation profile exactly when it is invariant under every
  permutation of the occasions (`settled_by_durations_iff`).  The converse direction uses Mathlib's
  gluing of fibre equivalences (`Equiv.ofFiberEquiv`): equal profiles are related by a rearrangement
  (`exists_perm_of_profile_eq`).
* **Claims that need arrangement**: the value at an occasion, worsening from first to last, the
  number of episodes, and joint time spent in two conditions are all not rearrangement-invariant
  (`at_time_not_invariant`, `worsening_not_invariant`, `episodes_not_invariant`), and joint durations
  are not determined by the two marginal duration records (`joint_not_from_marginals`).
* **"Did not respond", "still pending" and "unobserved" are three different situations.**  A
  trigger calls for a response by a deadline.  An observer has watched for responses up to a coverage
  time.  Silence warrants "failed to respond in time" exactly when the coverage reaches the deadline
  (`failed_iff_covered`); otherwise both answers survive (`open_of_uncovered`), whether because the
  deadline has not yet passed (pending: time must pass) or because the deadline passed unwatched
  (unobserved: more coverage is needed).

Together with `Clocks.lean` this gives one organizing idea for PA-C05/C07/C09: a temporal claim is
settled by a supplied record exactly when it is invariant under the transformations the record cannot
see — re-gradings of the clock in one case, rearrangements of the window in the other.
-/

set_option autoImplicit false

namespace CascadeResearch.Temporal

open Cascade.Answer

variable {V : Type} {n : ℕ}

/-- The number of occasions of the window spent in the condition `P`. -/
def timeIn (x : Fin n → V) (P : V → Prop) [DecidablePred P] : ℕ := Fintype.card {i // P (x i)}

/-- **Durations do not see arrangement.** -/
theorem timeIn_perm (x : Fin n → V) (P : V → Prop) [DecidablePred P] (σ : Equiv.Perm (Fin n)) :
    timeIn (x ∘ σ) P = timeIn x P :=
  Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)

/-- The occupation profile: occasions spent at each value. -/
def profile [DecidableEq V] (x : Fin n → V) (v : V) : ℕ := timeIn x (· = v)

theorem profile_perm [DecidableEq V] (x : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    profile (x ∘ σ) = profile x := funext fun _ => timeIn_perm x _ σ

/-- **Equal occupation profiles are related by a rearrangement.** -/
theorem exists_perm_of_profile_eq [DecidableEq V] {x y : Fin n → V} (h : profile x = profile y) :
    ∃ σ : Equiv.Perm (Fin n), y ∘ σ = x := by
  have e : ∀ v, {i // x i = v} ≃ {i // y i = v} := fun v =>
    Fintype.equivOfCardEq (congrFun h v)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  exact Equiv.ofFiberEquiv_map e i

/-- **A duration record settles exactly the rearrangement-invariant claims.** -/
theorem settled_by_durations_iff [DecidableEq V] {A : Type} [Nonempty A] (Q : (Fin n → V) → A) :
    (∃ Q' : (V → ℕ) → A, ∀ x, Q x = Q' (profile x)) ↔ ∀ x (σ : Equiv.Perm (Fin n)), Q (x ∘ σ) = Q x := by
  classical
  constructor
  · rintro ⟨Q', hQ⟩ x σ
    rw [hQ, hQ, profile_perm]
  · intro hinv
    refine ⟨fun p => if h : ∃ x, profile x = p then Q (Classical.choose h) else Classical.arbitrary A,
      fun x => ?_⟩
    have h : ∃ x', profile x' = profile x := ⟨x, rfl⟩
    dsimp only
    rw [dif_pos h]
    obtain ⟨σ, hσ⟩ := exists_perm_of_profile_eq (Classical.choose_spec h).symm
    calc Q x = Q (Classical.choose h ∘ σ) := by rw [hσ]
      _ = Q (Classical.choose h) := hinv _ σ

/-! ## Claims that need arrangement -/

/-- A four-occasion window. -/
abbrev W := Fin 4 → ℕ

/-- The swap of the first two occasions. -/
def sw : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- The value at the first occasion. -/
def atFirst (x : W) : ℕ := x 0

/-- Did the value rise from the first occasion to the last? -/
def worsened (x : W) : Bool := decide (x 0 < x 3)

/-- The number of episodes of a condition: occasions where it holds and did not hold just before. -/
def episodes (x : W) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  Fintype.card {i : Fin 4 // P (x i) ∧ (i = 0 ∨ ∀ j : Fin 4, j.val + 1 = i.val → ¬ P (x j))}

theorem at_time_not_invariant : atFirst (![5, 1, 1, 1] ∘ sw) ≠ atFirst ![5, 1, 1, 1] := by decide

theorem worsening_not_invariant : worsened (![5, 1, 3, 3] ∘ sw) ≠ worsened ![5, 1, 3, 3] := by decide

/-- On-off-on-off and on-on-off-off: one rearrangement apart, two episodes against one. -/
theorem episodes_not_invariant :
    episodes ![1, 0, 1, 0] (· = 1) = 2 ∧ episodes (![1, 0, 1, 0] ∘ Equiv.swap 1 2) (· = 1) = 1 := by
  constructor <;> decide

/-- **Joint durations are not determined by marginal durations.**  Two conditions, each held on one of
two occasions: together on one occasion, or never together. -/
theorem joint_not_from_marginals :
    let x : Fin 2 → Bool × Bool := ![(true, true), (false, false)]
    let y : Fin 2 → Bool × Bool := ![(true, false), (false, true)]
    timeIn x (fun p => p.1 = true) = timeIn y (fun p => p.1 = true) ∧
    timeIn x (fun p => p.2 = true) = timeIn y (fun p => p.2 = true) ∧
    timeIn x (fun p => p.1 = true ∧ p.2 = true) ≠ timeIn y (fun p => p.1 = true ∧ p.2 = true) := by
  decide

/-! ## Called for, and did not respond -/

/-- When the response came: `none` if never, `some t` if at occasion `t`.  The trigger is at `0`. -/
abbrev Response := Option ℕ

/-- Did the response come before the deadline `d`? -/
def inTime (d : ℕ) : Response → Bool
  | none => false
  | some t => decide (t < d)

/-- The situations compatible with an observer having watched, up to coverage time `c`, and seen no
response. -/
def silentUpTo (c : ℕ) : Set Response := {r | ∀ t, r = some t → c ≤ t}

/-- **Silence warrants "did not respond in time" exactly when the watch covered the deadline.** -/
theorem failed_iff_covered (c d : ℕ) : Field (silentUpTo c) (inTime d) = {false} ↔ d ≤ c := by
  constructor
  · intro h
    by_contra hdc
    push Not at hdc
    have : inTime d (some c) ∈ Field (silentUpTo c) (inTime d) := ⟨some c, fun t ht => by
      simp only [Option.some.injEq] at ht; omega, rfl⟩
    rw [h] at this
    simp [inTime, hdc] at this
  · intro hdc
    ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | none => rfl
      | some t => have := hr t rfl; simp [inTime]; omega
    · rintro rfl; exact ⟨none, ⟨fun t ht => by simp at ht, rfl⟩⟩

/-- **Otherwise both answers survive** — pending if the deadline is still ahead, unobserved if it
passed unwatched. -/
theorem open_of_uncovered {c d : ℕ} (h : c < d) : Field (silentUpTo c) (inTime d) = {true, false} := by
  ext b
  simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, -, rfl⟩; cases inTime d r <;> simp
  · rintro (rfl | rfl)
    · exact ⟨some c, fun t ht => by simp only [Option.some.injEq] at ht; omega, by simp [inTime, h]⟩
    · exact ⟨none, ⟨fun t ht => by simp at ht, rfl⟩⟩

end CascadeResearch.Temporal
