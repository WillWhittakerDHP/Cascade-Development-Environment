import Mathlib.Tactic
import Research.B003.Refinement

/-!
# A010 · Recurrence: which notion of state a return is a return of

Nothing here is adopted.  Imports only Mathlib.

1. **Observational state.**  For an autonomous deterministic law `f` with an observable `h`, the
   future-equivalence `FutEq f h` (same observation now and after every number of steps) is the
   coarsest equivalence that refines `h` and is carried along by `f`.  A return in *any* such
   congruence forces the observed future to repeat (`observed_repeat_of_return`); a return in
   `FutEq` is *equivalent* to the observed future repeating (`futEq_return_iff`); a return of the
   bare observation forces nothing (`Lamp.obs_return_no_repeat`).
2. **The lamp.**  A toggle, a four-stage controller showing parity and a counter showing parity give
   the same lamp history (`Lamp.same_history`); full states return after 2, after 4 (not 2), never;
   all three return after 2 in `FutEq` (`Lamp.futEq_returns_two`).
3. **Inputs, protocol phase, changing organization.**  `x (n+1) = F n (x n)`: a return repeats for as
   many steps as the laws in force agree at the corresponding occasions (`repeat_of_law_match`,
   `repeat_of_law_match_upto`).  A protocol generated autonomously makes the pair autonomous; a
   hidden phase of known period `q` is matched when `q ∣ j - i` (`repeat_of_hidden_phase`).
   A full return under mismatched law does not repeat (`return_mismatched_law`).
-/

set_option autoImplicit false

namespace Research.A010

/-! ## 1. Observational state -/

section Observational
variable {X O : Type} (f : X → X) (h : X → O)

/-- Future-equivalence: the same observation now and after every number of steps. -/
def FutEq (x y : X) : Prop := ∀ k, h (f^[k] x) = h (f^[k] y)

/-- An equivalence-like relation that refines the observation and is carried along by the law. -/
def IsCongr (r : X → X → Prop) : Prop :=
  (∀ x y, r x y → h x = h y) ∧ (∀ x y, r x y → r (f x) (f y))

theorem futEq_isCongr : IsCongr f h (FutEq f h) := by
  refine ⟨fun x y hxy => by simpa using hxy 0, fun x y hxy k => ?_⟩
  have := hxy (k + 1)
  simpa [Function.iterate_succ_apply] using this

/-- Every congruence refining `h` is contained in future-equivalence: `FutEq` is the coarsest. -/
theorem isCongr_le_futEq {r : X → X → Prop} (hr : IsCongr f h r) {x y : X} (hxy : r x y) :
    FutEq f h x y := by
  intro k
  induction k generalizing x y with
  | zero => simpa using hr.1 x y hxy
  | succ k ih =>
    simpa [Function.iterate_succ_apply] using ih (hr.2 x y hxy)

/-- **A return in any congruence refining the observation forces the observed future to repeat.** -/
theorem observed_repeat_of_return {r : X → X → Prop} (hr : IsCongr f h r) (x₀ : X) {i j : ℕ}
    (hret : r (f^[i] x₀) (f^[j] x₀)) : ∀ k, h (f^[i + k] x₀) = h (f^[j + k] x₀) := by
  intro k
  have := isCongr_le_futEq f h hr hret k
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm k i,
    Nat.add_comm k j] at this

/-- **A return in future-equivalence is exactly the observed future repeating.** -/
theorem futEq_return_iff (x₀ : X) (i j : ℕ) :
    FutEq f h (f^[i] x₀) (f^[j] x₀) ↔ ∀ k, h (f^[i + k] x₀) = h (f^[j + k] x₀) := by
  unfold FutEq
  constructor <;> intro H k <;> have := H k <;>
    simpa [← Function.iterate_add_apply, Nat.add_comm] using this

end Observational

/-! ## 2. The lamp -/

namespace Lamp

def toggle : Bool → Bool := not
def tObs : Bool → Bool := id

def ctrl : Fin 4 → Fin 4 := fun s => s + 1

def counter : ℕ → ℕ := Nat.succ
def nObs : ℕ → Bool := fun n => decide (n % 2 = 1)

theorem toggle_iter (n : ℕ) : toggle^[n] false = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [toggle, h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [toggle, h, this]

theorem ctrl_iter (n : ℕ) : (ctrl^[n] 0).val = n % 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [ctrl, Fin.val_add, ih]
    show (n % 4 + 1 % 4) % 4 = (n + 1) % 4
    omega

theorem counter_iter (n : ℕ) : counter^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- **The three lamps give the same history, at every occasion.** -/
theorem same_history (n : ℕ) :
    tObs (toggle^[n] false) = B003.Refinement.FourPoint.q (ctrl^[n] 0) ∧ B003.Refinement.FourPoint.q (ctrl^[n] 0) = nObs (counter^[n] 0) := by
  refine ⟨?_, ?_⟩
  · simp only [tObs, id, toggle_iter, B003.Refinement.FourPoint.q, ctrl_iter]
    congr 1; apply propext; omega
  · simp only [B003.Refinement.FourPoint.q, ctrl_iter, nObs, counter_iter]
    congr 1; apply propext; omega

/-- Full returns: the toggle after two steps. -/
theorem toggle_full_return (n : ℕ) : toggle^[n + 2] false = toggle^[n] false := by
  rw [toggle_iter, toggle_iter]; congr 1; apply propext; omega

/-- The controller returns after four steps and not after two. -/
theorem ctrl_full_return (n : ℕ) : ctrl^[n + 4] 0 = ctrl^[n] 0 ∧ ctrl^[n + 2] 0 ≠ ctrl^[n] 0 := by
  refine ⟨Fin.ext ?_, fun h => ?_⟩
  · rw [ctrl_iter, ctrl_iter]; omega
  · have := congrArg Fin.val h
    rw [ctrl_iter, ctrl_iter] at this; omega

/-- The counter never returns. -/
theorem counter_no_return {i j : ℕ} (hij : i < j) : counter^[i] 0 ≠ counter^[j] 0 := by
  rw [counter_iter, counter_iter]; omega

/-- **All three return after two steps in future-equivalence relative to the lamp.** -/
theorem futEq_returns_two (n : ℕ) :
    FutEq toggle tObs (toggle^[n] false) (toggle^[n + 2] false) ∧
    FutEq ctrl B003.Refinement.FourPoint.q (ctrl^[n] 0) (ctrl^[n + 2] 0) ∧
    FutEq counter nObs (counter^[n] 0) (counter^[n + 2] 0) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show tObs (toggle^[k] (toggle^[n] false)) = tObs (toggle^[k] (toggle^[n + 2] false))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, toggle_iter, toggle_iter]
    have : (k + (n + 2)) % 2 = (k + n) % 2 := by omega
    rw [this]
  · simp only [← Function.iterate_add_apply, B003.Refinement.FourPoint.q, ctrl_iter]
    have : (k + (n + 2)) % 4 % 2 = (k + n) % 4 % 2 := by omega
    rw [this]
  · show nObs (counter^[k] (counter^[n] 0)) = nObs (counter^[k] (counter^[n + 2] 0))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, counter_iter, counter_iter]
    have : (k + (n + 2)) % 2 = (k + n) % 2 := by omega
    simp only [nObs, this]

/-- A finer observable (the controller's high stage) refines the state: then the controller's
future-equivalence return after two steps fails, and after four holds. -/
def cObs2 : Fin 4 → Bool × Bool := fun s => (decide (s.val % 2 = 1), decide (2 ≤ s.val))

theorem finer_observation_separates (n : ℕ) :
    ¬ FutEq ctrl cObs2 (ctrl^[n] 0) (ctrl^[n + 2] 0) ∧
    FutEq ctrl cObs2 (ctrl^[n] 0) (ctrl^[n + 4] 0) := by
  refine ⟨fun H => ?_, fun k => ?_⟩
  · have := H 0
    simp only [Function.iterate_zero, id, cObs2, ctrl_iter, Prod.mk.injEq] at this
    have h2 := this.2
    rcases Nat.lt_or_ge (n % 4) 2 with hl | hl
    · have : ¬ (2 ≤ n % 4) := by omega
      have h' : 2 ≤ (n + 2) % 4 := by omega
      simp [this, h'] at h2
    · have h' : ¬ (2 ≤ (n + 2) % 4) := by omega
      simp [hl, h'] at h2
  · simp only [← Function.iterate_add_apply, cObs2, ctrl_iter]
    have : (k + (n + 4)) % 4 = (k + n) % 4 := by omega
    rw [this]

/-- A return of the bare observation forces nothing: a three-cycle observed through "at stage 0"
shows `false` at occasions 1 and 2 but differs at 2 and 3. -/
theorem obs_return_no_repeat :
    ∃ (f : Fin 3 → Fin 3) (h : Fin 3 → Bool),
      h (f^[1] 0) = h (f^[2] 0) ∧ h (f^[2] 0) ≠ h (f^[3] 0) := by
  refine ⟨fun s => s + 1, fun s => decide (s = 0), ?_, ?_⟩ <;> decide

end Lamp

/-! ## 3. Inputs, protocol phase and changing organization -/

section NonAutonomous
variable {X : Type}

/-- **A return repeats for as many steps as the laws in force agree at the matching occasions.** -/
theorem repeat_of_law_match_upto (F : ℕ → X → X) (x : ℕ → X) (hx : ∀ n, x (n + 1) = F n (x n))
    {i j m : ℕ} (hret : x i = x j) (hF : ∀ k < m, F (i + k) = F (j + k)) :
    ∀ k ≤ m, x (i + k) = x (j + k) := by
  intro k hk
  induction k with
  | zero => simpa using hret
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, hx, hx, ih (by omega), hF k (by omega)]

theorem repeat_of_law_match (F : ℕ → X → X) (x : ℕ → X) (hx : ∀ n, x (n + 1) = F n (x n))
    {i j : ℕ} (hret : x i = x j) (hF : ∀ k, F (i + k) = F (j + k)) :
    ∀ k, x (i + k) = x (j + k) :=
  fun k => repeat_of_law_match_upto F x hx (m := k) hret (fun k' _ => hF k') k le_rfl

/-- **A full return under a mismatched law need not repeat.**  The present is `false` at occasions 0
and 2, the law at 0 holds still and the law at 2 toggles. -/
theorem return_mismatched_law :
    ∃ (F : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, x (n + 1) = F n (x n)) ∧ x 0 = x 2 ∧
      x 1 ≠ x 3 := by
  refine ⟨fun n b => if n = 2 then !b else b, fun n => decide (3 ≤ n), fun n => ?_, rfl, by decide⟩
  by_cases h : n = 2
  · subst h; rfl
  · simp only [h, ite_false]
    congr 1; apply propext; omega

/-- **A hidden protocol phase of known period is matched by elapsed time.**  If the law in force is
`G (p n)` for a phase `p` periodic with period `q`, a return of the visible present after a multiple
of `q` repeats, though the phase is never observed. -/
theorem repeat_of_hidden_phase {P : Type} (G : P → X → X) (p : ℕ → P) (q : ℕ)
    (hp : ∀ n, p (n + q) = p n) (x : ℕ → X) (hx : ∀ n, x (n + 1) = G (p n) (x n)) {i j : ℕ}
    (hij : i ≤ j) (hq : q ∣ j - i) (hret : x i = x j) : ∀ k, x (i + k) = x (j + k) := by
  have hpm : ∀ n m, p (n + m * q) = p n := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  obtain ⟨m, hm⟩ := hq
  refine repeat_of_law_match (fun n => G (p n)) x hx hret (fun k => ?_)
  have : j + k = (i + k) + m * q := by
    have := Nat.sub_add_cancel hij; rw [Nat.mul_comm] at hm; omega
  simp only [this, hpm]

end NonAutonomous

end Research.A010
