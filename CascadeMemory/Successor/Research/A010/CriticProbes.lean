import Research.A010.Recurrence
import Research.A010.Courses

open CascadeResearch.Histories (LTS Run Run.cons Run.nil)

/-!
# A010 critic-1 probes (not adopted)

Witnesses bearing on cards n32bbdpc, ak9jggr4, kwf2dx49, resq4et5.
-/

set_option autoImplicit false

namespace Research.A010.CriticProbes

open Research.A010

/-! ## n32bbdpc: a coarse description that is not a congruence, yet every one of its returns
warrants repetition along every trajectory; and a relation strictly coarser than `FutEq` under
which every return warrants repetition. -/

namespace Kappa

/-- Two chains `0 → 1 ↺` and `2 → 3 ↺`. -/
def f : Fin 4 → Fin 4 := ![1, 1, 3, 3]
/-- `κ` conflates `0` and `2` (different orbits) but not their successors. -/
def κ : Fin 4 → Bool := ![false, false, false, true]

theorem f_idem (x : Fin 4) : f (f x) = f x := by fin_cases x <;> rfl

theorem iter_succ (n : ℕ) (x : Fin 4) : f^[n + 1] x = f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, f_idem]

/-- `ker κ` is not a congruence for `(f, κ)`. -/
theorem not_congr : ¬ IsCongr f κ (fun x y => κ x = κ y) := by
  rintro ⟨-, h⟩
  have := h 0 2 rfl
  exact absurd this (by decide)

/-- Yet along every trajectory every `κ`-return warrants repetition of the `κ`-future. -/
theorem every_return_repeats (x₀ : Fin 4) (i j : ℕ) (hret : κ (f^[i] x₀) = κ (f^[j] x₀)) :
    ∀ k, κ (f^[i + k] x₀) = κ (f^[j + k] x₀) := by
  intro k
  cases k with
  | zero => simpa using hret
  | succ k =>
    rw [show i + (k + 1) = (i + k) + 1 by omega, show j + (k + 1) = (j + k) + 1 by omega,
      iter_succ, iter_succ]

/-- `ker κ` is strictly coarser than `FutEq f κ`: it relates `0` and `2`, which are not
future-equivalent. -/
theorem kernel_not_le_futEq : κ 0 = κ 2 ∧ ¬ FutEq f κ 0 2 := by
  refine ⟨rfl, fun H => ?_⟩
  have := H 1
  exact absurd this (by decide)

end Kappa

/-! ## ak9jggr4: laws disagreeing at the matching occasions, yet the return repeats. -/

theorem repeat_without_law_match :
    ∃ (F : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, x (n + 1) = F n (x n)) ∧ x 0 = x 2 ∧
      F 0 ≠ F 2 ∧ ∀ k, x (0 + k) = x (2 + k) := by
  refine ⟨fun n b => if n = 2 then false else b, fun _ => false, fun n => ?_, rfl, ?_,
    fun _ => rfl⟩
  · by_cases h : n = 2 <;> simp [h]
  · intro H
    have := congrFun H true
    simp at this

/-! ## kwf2dx49: a non-degenerate witness that elapsed time warrants persistence.
A valve that needs at least three ticks for any excursion (`0` closed, `1`, `2` open): closed (0)
may stay closed or begin to open (1); 1 goes to 2; 2 closes (0).  Unlike
`Courses.Valve.one_tick_persists`, which holds for any law because one tick has no interior
occasion, here the law does the work. -/

namespace SlowValve

def R : Fin 3 → Fin 3 → Prop := fun x y =>
  (x = 0 ∧ (y = 0 ∨ y = 1)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

/-- Two ticks apart (one interior occasion), closed at both: closed throughout. -/
theorem two_ticks_persists :
    ∀ s : ℕ → Fin 3, s 0 = 0 → s 2 = 0 → Courses.PathIn R 2 s → ∀ k ≤ 2, s k = 0 := by
  intro s h0 h2 hp k hk
  have h01 := hp 0 (by omega)
  have h12 := hp 1 (by omega)
  simp only [zero_add] at h01
  rw [h0] at h01
  rw [show (1 : ℕ) + 1 = 2 from rfl, h2] at h12
  have h1 : s 1 = 0 := by
    revert h01 h12
    generalize s 1 = a
    fin_cases a <;> simp [R]
  interval_cases k <;> assumption

/-- Three ticks apart an excursion is lawful, so the untimed test leaves persistence open. -/
theorem three_ticks_excursion :
    ∃ s : ℕ → Fin 3, s 0 = 0 ∧ s 3 = 0 ∧ Courses.PathIn R 3 s ∧ s 1 = 1 := by
  refine ⟨fun n => if n = 1 then 1 else if n = 2 then 2 else 0, rfl, rfl, fun k hk => ?_, rfl⟩
  interval_cases k <;> simp [R]

end SlowValve

/-! ## resq4et5 (i): permission inclusion without any C-respecting simulation.
States: `0` closed, `1` open, `2` closed (dead), `3` open (dead); `4` closed, `5` open. -/

namespace NoSim

open Courses

def S : LTS (Fin 6) Unit := ⟨fun x _ y =>
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 2)⟩
def C : Fin 6 → Prop := fun x => x = 0 ∨ x = 2 ∨ x = 4

theorem step0 {a : Unit} {y : Fin 6} (h : S.step 0 a y) : y = 1 := by
  revert h; fin_cases y <;> simp [S]
theorem step1 {a : Unit} {y : Fin 6} (h : S.step 1 a y) : y = 2 ∨ y = 3 := by
  revert h; fin_cases y <;> simp [S]
theorem step4 {a : Unit} {y : Fin 6} (h : S.step 4 a y) : y = 5 := by
  revert h; fin_cases y <;> simp [S]
theorem step5 {a : Unit} {y : Fin 6} (h : S.step 5 a y) : y = 2 := by
  revert h; fin_cases y <;> simp [S]

theorem run_dead {d : Fin 6} (hd : ∀ a y, ¬ S.step d a y) {w : List Unit} {z : Fin 6}
    (h : Run S d w z) : w = [] ∧ z = d := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs (hd _ _)

theorem dead2 : ∀ a y, ¬ S.step 2 a y := by intro a y; fin_cases y <;> simp [S]
theorem dead3 : ∀ a y, ¬ S.step 3 a y := by intro a y; fin_cases y <;> simp [S]

theorem perm0 {w : List Unit} (h : Permits S C 0 w) : w = [(), ()] := by
  obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := h
  cases hu with
  | nil => exact absurd (Or.inl rfl) hy
  | cons hs hr =>
    obtain rfl := step0 hs
    cases hr with
    | nil =>
      cases hv with
      | nil => exact absurd hz (by simp [C])
      | cons hs2 hr2 =>
        rcases step1 hs2 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := run_dead dead2 hr2; rfl
        · obtain ⟨rfl, rfl⟩ := run_dead dead3 hr2; exact absurd hz (by simp [C])
    | cons hs2 hr2 =>
      rcases step1 hs2 with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := run_dead dead2 hr2; exact absurd (Or.inr (Or.inl rfl)) hy
      · obtain ⟨rfl, rfl⟩ := run_dead dead3 hr2
        obtain ⟨rfl, rfl⟩ := run_dead dead3 hv
        exact absurd hz (by simp [C])

/-- The passage is witnessed at `0`. -/
theorem permits0 : Permits S C 0 [(), ()] :=
  ⟨[()], [()], 1, 2, rfl, Run.cons (by simp [S]) (Run.nil _), by simp [C],
    Run.cons (by simp [S]) (Run.nil _), by simp [C]⟩

/-- Everything permitted at `0` is permitted at `4`. -/
theorem permits_incl : ∀ w, Permits S C 0 w → Permits S C 4 w := by
  intro w h
  rw [perm0 h]
  exact ⟨[()], [()], 5, 2, rfl, Run.cons (by simp [S]) (Run.nil _), by simp [C],
    Run.cons (by simp [S]) (Run.nil _), by simp [C]⟩

/-- But no `C`-respecting simulation relates `0` to `4`. -/
theorem no_sim : ¬ ∃ r, IsSim S C r ∧ r 0 4 := by
  rintro ⟨r, hr, h04⟩
  obtain ⟨z1, hs1, hr1⟩ := hr.2 0 4 () 1 h04 (by simp [S])
  obtain rfl := step4 hs1
  obtain ⟨z2, hs2, hr2⟩ := hr.2 1 5 () 3 hr1 (by simp [S])
  obtain rfl := step5 hs2
  have := hr.1 3 2 hr2
  simp [C] at this

end NoSim

/-! ## resq4et5 (ii): `Forces` ignores courses that block before the word is spent.
`0` closed, `1` open, `2` closed and jammed (no steps). -/

namespace Jam

open Courses

def S : LTS (Fin 3) Unit := ⟨fun x _ y => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0)⟩
def C : Fin 3 → Prop := fun x => x ≠ 1

theorem dead2 : ∀ a y, ¬ S.step 2 a y := by intro a y; fin_cases y <;> simp [S]
theorem step0 {a : Unit} {y : Fin 3} (h : S.step 0 a y) : y = 1 ∨ y = 2 := by
  revert h; fin_cases y <;> simp [S]
theorem step1 {a : Unit} {y : Fin 3} (h : S.step 1 a y) : y = 0 := by
  revert h; fin_cases y <;> simp [S]

theorem forces_yet_may_jam_closed :
    Forces S C 0 [(), ()] ∧ (S.step 0 () 2 ∧ C 2 ∧ ∀ a y, ¬ S.step 2 a y) := by
  refine ⟨⟨⟨0, Run.cons (y := 1) (by simp [S]) (Run.cons (by simp [S]) (Run.nil _))⟩, ?_, ?_⟩,
    by simp [S], by simp [C], dead2⟩
  · intro z h
    cases h with
    | cons hs hr =>
      rcases step0 hs with rfl | rfl
      · cases hr with
        | cons hs2 hr2 =>
          obtain rfl := step1 hs2
          cases hr2 with
          | nil => simp [C]
      · cases hr with
        | cons hs2 _ => exact absurd hs2 (dead2 _ _)
  · rintro ⟨z, h⟩
    cases h with
    | cons hc hs hr =>
      rcases step0 hs with rfl | rfl
      · cases hr with
        | cons hc1 _ _ => exact hc1 rfl
      · cases hr with
        | cons _ hs2 _ => exact absurd hs2 (dead2 _ _)

end Jam

end Research.A010.CriticProbes
