import Cascade.Answer.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# What durations settle, and when "did not respond" is warranted

On a window of finitely many occasions:

* The *occupation profile* of a history counts the occasions spent at each value.  A claim about all histories on the
  window is a function of the profile exactly when it is invariant under every permutation of the occasions
  (`settled_by_durations_iff`), equal profiles being related by a rearrangement (`exists_perm_of_profile_eq`).  Monotone
  histories with equal profiles are equal (`eq_of_profile_eq_of_monotone`).
* The value at an occasion, a rise from first to last and the number of episodes are not rearrangement-invariant
  (`at_time_not_invariant`, `worsening_not_invariant`, `episodes_not_invariant`).
* The time spent in two conditions together is the time spent in their conjunction, so it is rearrangement-invariant
  (`timeIn_perm`); the times spent in each do not determine it (`joint_not_from_marginals`).

A trigger calls for a response by a deadline, and an observer has watched for responses up to a coverage time and seen
none.  This warrants that there was no response in time exactly when the coverage reaches the deadline
(`failed_iff_covered`); otherwise both answers survive (`open_of_uncovered`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

open Cascade.Answer

variable {V : Type} {n : ℕ}

/-- The number of occasions of the window spent in the condition `P`.  It stands for elapsed time only where every
occasion counts for the same time. -/
def timeIn (x : Fin n → V) (P : V → Prop) [DecidablePred P] : ℕ := Fintype.card {i // P (x i)}

theorem timeIn_perm (x : Fin n → V) (P : V → Prop) [DecidablePred P] (σ : Equiv.Perm (Fin n)) :
    timeIn (x ∘ σ) P = timeIn x P :=
  Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)

/-- The occupation profile: occasions spent at each value. -/
def profile [DecidableEq V] (x : Fin n → V) (v : V) : ℕ := timeIn x (· = v)

theorem profile_perm [DecidableEq V] (x : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    profile (x ∘ σ) = profile x := funext fun _ => timeIn_perm x _ σ

theorem exists_perm_of_profile_eq [DecidableEq V] {x y : Fin n → V} (h : profile x = profile y) :
    ∃ σ : Equiv.Perm (Fin n), y ∘ σ = x := by
  have e : ∀ v, {i // x i = v} ≃ {i // y i = v} := fun v =>
    Fintype.equivOfCardEq (congrFun h v)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  exact Equiv.ofFiberEquiv_map e i

theorem eq_of_profile_eq_of_monotone [LinearOrder V] {x y : Fin n → V} (hx : Monotone x) (hy : Monotone y)
    (h : profile x = profile y) : x = y := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq h
  exact Tuple.unique_monotone (σ := σ) (τ := 1) hx hy

theorem settled_by_durations_iff [DecidableEq V] {A : Type} [Nonempty A] (Q : (Fin n → V) → A) :
    (∃ Q' : (V → ℕ) → A, ∀ x, Q x = Q' (profile x)) ↔ ∀ x (σ : Equiv.Perm (Fin n)), Q (x ∘ σ) = Q x := by
  have := Function.factorsThrough_iff (f := profile (n := n) (V := V)) Q
  simp only [funext_iff, Function.comp] at this
  rw [← this]
  refine ⟨fun h x σ => h (profile_perm x σ), fun h x y e => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq e
  exact h y σ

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

theorem episodes_not_invariant :
    episodes ![1, 0, 1, 0] (· = 1) = 2 ∧ episodes (![1, 0, 1, 0] ∘ Equiv.swap 1 2) (· = 1) = 1 := by
  constructor <;> decide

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

/-- The situations compatible with an observer having watched, with exact detection, up to coverage time `c`, and seen
no response. -/
def silentUpTo (c : ℕ) : Set Response := {r | ∀ t, r = some t → c ≤ t}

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

theorem open_of_uncovered {c d : ℕ} (h : c < d) : Field (silentUpTo c) (inTime d) = {true, false} := by
  ext b
  simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, -, rfl⟩; cases inTime d r <;> simp
  · rintro (rfl | rfl)
    · exact ⟨some c, fun t ht => by simp only [Option.some.injEq] at ht; omega, by simp [inTime, h]⟩
    · exact ⟨none, ⟨fun t ht => by simp at ht, rfl⟩⟩

end Cascade.Histories.Time.Durations
