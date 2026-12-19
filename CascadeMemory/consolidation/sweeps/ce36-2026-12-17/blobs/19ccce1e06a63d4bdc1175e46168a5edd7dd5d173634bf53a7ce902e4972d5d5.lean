import Mathlib.Tactic

/-!
# A010 · Courses between observed endpoints: elapsed time, repeatability, and revised evidence

Nothing here is adopted.  Imports only Mathlib.

1. **Known elapsed time.**  Every lawful course of exactly `n` steps from `x` to `z` stays in `C`
   iff no `y ∉ C` is reachable from `x` in `k` steps and reaches `z` in `n - k` (`timed_between_iff`).
   The untimed criterion (B3-A10 `between_iff`) is its union over `n`.  Elapsed time can warrant
   persistence that the untimed law leaves open (`Valve.one_tick_persists`, `Valve.two_ticks_open`)
   and can force an excursion (`Alternating.two_ticks_forced`).
2. **A witnessed excursion and its repetition.**  A word *permits* a passage out of `C` and back
   when some course along it makes the passage, and *forces* it when it can be applied and every
   course along it (not every endpoint) leaves `C` and ends in `C`.  Under a deterministic law a
   permitted passage is forced (`det_permits_forces`); under a relation it may only be permitted
   (`Stiction.permits_not_forces`).  A passage permitted at `x` is permitted at any `z` simulating
   `x` respecting `C` (`permits_of_sim`), in particular after a full return; a return of the class
   `C` alone does not suffice (`Wear.class_return_blocks`).
3. **Evidence, designation and an independent ground.**  An answer is possible when some admissible
   history meeting the evidence has it, warranted when such histories exist and all have it.
   Re-attributing one reading to another bearer acts, for the first bearer, as removing that report
   (`Log.redesignate_removes_warrant`); a law-backed report preserves the return
   (`Log.independent_ground`).  Every history the inquiry considers is a completed course; only the
   family changes.
-/

set_option autoImplicit false

namespace Research.A010.Courses

/-! ## 1. Known elapsed time -/

section Timed
variable {X : Type} (R : X → X → Prop)

/-- `s` is lawful for its first `n` steps. -/
def PathIn (n : ℕ) (s : ℕ → X) : Prop := ∀ k < n, R (s k) (s (k + 1))

/-- `y` is reachable from `x` in exactly `n` steps. -/
def ReachIn (n : ℕ) (x y : X) : Prop := ∃ s : ℕ → X, s 0 = x ∧ s n = y ∧ PathIn R n s

/-- **The excursion test with known elapsed time.** -/
theorem timed_between_iff (C : X → Prop) (n : ℕ) (x z : X) :
    (∀ s : ℕ → X, s 0 = x → s n = z → PathIn R n s → ∀ k ≤ n, C (s k)) ↔
      ¬ ∃ k y, k ≤ n ∧ ¬ C y ∧ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  constructor
  · rintro H ⟨k, y, hk, hy, ⟨s₁, h10, h1k, hp1⟩, ⟨s₂, h20, h2e, hp2⟩⟩
    let s : ℕ → X := fun m => if m ≤ k then s₁ m else s₂ (m - k)
    have hsk : s k = y := by simp [s, h1k]
    have hs0 : s 0 = x := by simp [s, h10]
    have hsn : s n = z := by
      by_cases hnk : n ≤ k
      · have hkn : k = n := le_antisymm hk hnk
        subst hkn
        simp only [Nat.sub_self] at h2e
        simp [s, h1k, ← h2e, h20]
      · simp [s, hnk, h2e]
    have hp : PathIn R n s := by
      intro m hm
      by_cases h1 : m + 1 ≤ k
      · have hmk : m ≤ k := by omega
        simp only [s, hmk, h1, if_true]
        exact hp1 m (by omega)
      · by_cases h2 : m = k
        · subst h2
          have e : ¬ (m + 1 ≤ m) := by omega
          simp only [s, le_refl, if_true, e, if_false, h1k]
          have := hp2 0 (by omega)
          rw [h20] at this
          simpa [Nat.add_sub_cancel_left] using this
        · have hmk : ¬ m ≤ k := by omega
          simp only [s, hmk, h1, if_false]
          have := hp2 (m - k) (by omega)
          have e : m - k + 1 = m + 1 - k := by omega
          rwa [e] at this
    exact hy (hsk ▸ H s hs0 hsn hp k hk)
  · rintro H s hs0 hsn hp k hk
    by_contra hc
    refine H ⟨k, s k, hk, hc, ⟨s, hs0, rfl, fun m hm => hp m (by omega)⟩,
      ⟨fun m => s (m + k), by simp, ?_, fun m hm => ?_⟩⟩
    · show s (n - k + k) = z; rw [Nat.sub_add_cancel hk, hsn]
    · have := hp (m + k) (by omega)
      rwa [show m + k + 1 = m + 1 + k by omega] at this

end Timed

/-! A valve free to open or close at each tick; `false` is closed. -/
namespace Valve

def R : Bool → Bool → Prop := fun _ _ => True

/-- Closed at two inspections one tick apart: it was closed throughout. -/
theorem one_tick_persists :
    ∀ s : ℕ → Bool, s 0 = false → s 1 = false → PathIn R 1 s → ∀ k ≤ 1, s k = false := by
  intro s h0 h1 _ k hk
  interval_cases k <;> assumption

/-- Two ticks apart: it may have opened and closed again (and may have stayed closed). -/
theorem two_ticks_open :
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s ∧ s 1 = true) ∧
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s ∧ s 1 = false) :=
  ⟨⟨fun n => decide (n = 1), rfl, rfl, fun _ _ => trivial, rfl⟩,
   ⟨fun _ => false, rfl, rfl, fun _ _ => trivial, rfl⟩⟩

end Valve

/-! A mechanism that must change at every tick. -/
namespace Alternating

def R : Bool → Bool → Prop := fun x y => y = !x

/-- Closed at both inspections one tick apart is impossible (the endpoint field is empty). -/
theorem one_tick_impossible : ¬ ∃ s : ℕ → Bool, s 0 = false ∧ s 1 = false ∧ PathIn R 1 s := by
  rintro ⟨s, h0, h1, hp⟩
  have := hp 0 (by omega); rw [h0, h1] at this; exact absurd this (by simp [R])

/-- Two ticks apart, a course exists and every course opened in between. -/
theorem two_ticks_forced :
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s) ∧
    ∀ s : ℕ → Bool, s 0 = false → s 2 = false → PathIn R 2 s → s 1 = true := by
  refine ⟨⟨fun n => decide (n = 1), rfl, rfl, fun k hk => ?_⟩, fun s h0 _ hp => ?_⟩
  · interval_cases k <;> simp [R]
  · have := hp 0 (by omega); rw [h0] at this; simpa [R] using this

end Alternating

/-! ## 2. Witnessed excursions and repetition -/

section Repeat
variable {X L : Type}

/-- A labelled transition system and its runs. -/
structure LTS (X L : Type) where
  step : X → L → X → Prop

inductive Run (S : LTS X L) : X → List L → X → Prop
  | nil (x : X) : Run S x [] x
  | cons {x y z : X} {a : L} {w : List L} : S.step x a y → Run S y w z → Run S x (a :: w) z

theorem Run.append {S : LTS X L} {x y z : X} {u v : List L} (h₁ : Run S x u y)
    (h₂ : Run S y v z) : Run S x (u ++ v) z := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => exact Run.cons hs (ih h₂)

/-- The word **permits** a passage out of `C` and back. -/
def Permits (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  ∃ u v y z, w = u ++ v ∧ Run S x u y ∧ ¬ C y ∧ Run S y v z ∧ C z

/-- A run along `w` every present of which lies in `C`. -/
inductive RunIn (S : LTS X L) (C : X → Prop) : X → List L → X → Prop
  | nil {x : X} : C x → RunIn S C x [] x
  | cons {x y z : X} {a : L} {w : List L} : C x → S.step x a y → RunIn S C y w z →
      RunIn S C x (a :: w) z

/-- The word **forces** the passage: it can be applied, and every course along it (not merely every
endpoint) leaves `C`, and every course ends in `C`. -/
def Forces (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  (∃ z, Run S x w z) ∧ (∀ z, Run S x w z → C z) ∧ ¬ ∃ z, RunIn S C x w z

def Deterministic (S : LTS X L) : Prop := ∀ x a y y', S.step x a y → S.step x a y' → y = y'

theorem run_unique {S : LTS X L} (hS : Deterministic S) {x z z' : X} {w : List L}
    (h : Run S x w z) (h' : Run S x w z') : z = z' := by
  induction h generalizing z' with
  | nil => cases h'; rfl
  | cons hs _ ih =>
    cases h' with
    | cons hs' hr' => exact ih (hS _ _ _ _ hs hs' ▸ hr')

theorem RunIn.toRun {S : LTS X L} {C : X → Prop} {x z : X} {w : List L} (h : RunIn S C x w z) :
    Run S x w z := by
  induction h with
  | nil _ => exact Run.nil _
  | cons _ hs _ ih => exact Run.cons hs ih

theorem RunIn.prefix {S : LTS X L} {C : X → Prop} {x z : X} {u v : List L}
    (h : RunIn S C x (u ++ v) z) : ∃ y, Run S x u y ∧ C y := by
  induction u generalizing x with
  | nil =>
    cases h with
    | nil hc => exact ⟨_, Run.nil _, hc⟩
    | cons hc _ _ => exact ⟨_, Run.nil _, hc⟩
  | cons a u ih =>
    cases h with
    | cons _ hs hr =>
      obtain ⟨y, hy, hc⟩ := ih hr
      exact ⟨y, Run.cons hs hy, hc⟩

/-- **Under a deterministic law a permitted passage is forced.** -/
theorem det_permits_forces {S : LTS X L} (hS : Deterministic S) {C : X → Prop} {x : X}
    {w : List L} (h : Permits S C x w) : Forces S C x w := by
  obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := h
  refine ⟨⟨z, hu.append hv⟩, fun z' hz' => (run_unique hS (hu.append hv) hz') ▸ hz, ?_⟩
  rintro ⟨z', hin⟩
  obtain ⟨y', hy', hc⟩ := hin.prefix
  exact hy (run_unique hS hu hy' ▸ hc)

/-- A simulation that respects `C`. -/
def IsSim (S : LTS X L) (C : X → Prop) (r : X → X → Prop) : Prop :=
  (∀ x z, r x z → (C x ↔ C z)) ∧ ∀ x z a x', r x z → S.step x a x' → ∃ z', S.step z a z' ∧ r x' z'

theorem sim_run {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r) {x z x' : X}
    {w : List L} (hxz : r x z) (h : Run S x w x') : ∃ z', Run S z w z' ∧ r x' z' := by
  induction h generalizing z with
  | nil => exact ⟨z, Run.nil z, hxz⟩
  | cons hs _ ih =>
    obtain ⟨z₁, hs', hr₁⟩ := hr.2 _ _ _ _ hxz hs
    obtain ⟨z', hrun, hr'⟩ := ih hr₁
    exact ⟨z', Run.cons hs' hrun, hr'⟩

/-- **A passage permitted at `x` is permitted at any `z` that simulates `x` respecting `C`.**
Equality is such a simulation, so a full return re-permits every witnessed passage. -/
theorem permits_of_sim {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r)
    {x z : X} {w : List L} (hxz : r x z) (h : Permits S C x w) : Permits S C z w := by
  obtain ⟨u, v, y, e, rfl, hu, hy, hv, he⟩ := h
  obtain ⟨y', hu', hry⟩ := sim_run hr hxz hu
  obtain ⟨e', hv', hre⟩ := sim_run hr hry hv
  exact ⟨u, v, y', e', rfl, hu', fun h => hy ((hr.1 _ _ hry).2 h), hv', (hr.1 _ _ hre).1 he⟩

end Repeat

/-! A sticking valve (`false` closed): a pulse may open a closed valve or leave it closed. -/
namespace Stiction

def S : LTS Bool Unit := ⟨fun x _ y => x = true → y = false⟩

theorem permits_not_forces :
    Permits S (fun b => b = false) false [(), ()] ∧
      ¬ Forces S (fun b => b = false) false [(), ()] := by
  refine ⟨⟨[()], [()], true, false, rfl, Run.cons (y := true) (fun h => absurd h (by decide))
    (Run.nil _), by decide, Run.cons (y := false) (fun _ => rfl) (Run.nil _), rfl⟩, ?_⟩
  rintro ⟨-, -, H⟩
  exact H ⟨false, RunIn.cons rfl (y := false) (fun h => absurd h (by decide))
    (RunIn.cons rfl (y := false) (fun h => absurd h (by decide)) (RunIn.nil rfl))⟩

end Stiction

/-! A valve that seizes: new and closed (0), open (1), closed and seized (2). -/
namespace Wear

def S : LTS (Fin 3) Unit := ⟨fun x _ y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)⟩
def C : Fin 3 → Prop := fun x => x ≠ 1

instance : DecidablePred C := fun x => by unfold C; infer_instance

theorem from_two {u : List Unit} {y : Fin 3} (h : Run S 2 u y) : y = 2 := by
  cases h with
  | nil => rfl
  | cons hs _ => rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- **The passage was witnessed and the class `closed` returned, yet the passage is not permitted
again by any word.**  The full present did not return (0 ≠ 2). -/
theorem class_return_blocks :
    Permits S C 0 [(), ()] ∧ C 0 ∧ C 2 ∧ (0 : Fin 3) ≠ 2 ∧ ∀ w, ¬ Permits S C 2 w := by
  refine ⟨⟨[()], [()], 1, 2, rfl, Run.cons (Or.inl ⟨rfl, rfl⟩) (Run.nil _), fun h => h rfl,
    Run.cons (Or.inr ⟨rfl, rfl⟩) (Run.nil _), by decide⟩, by decide, by decide, by decide, ?_⟩
  rintro w ⟨u, v, y, z, -, hu, hy, -, -⟩
  exact hy (by rw [from_two hu]; decide)

end Wear

/-! ## 3. Evidence, designation and an independent ground -/

/-! The valve's log.  A history is the valve's position at occasions 0, 1, 2 (`false` closed) and
whether it was commanded in the interval; the law: uncommanded, it holds its position. -/
namespace Log

abbrev H := (Fin 3 → Bool) × Bool

def Adm (h : H) : Prop := h.2 = false → h.1 0 = h.1 1 ∧ h.1 1 = h.1 2

inductive Rep | closed0 | closed2 | noCommand
  deriving DecidableEq

def Sat (h : H) : Rep → Prop
  | .closed0 => h.1 0 = false
  | .closed2 => h.1 2 = false
  | .noCommand => h.2 = false

def Fam (ev : List Rep) (h : H) : Prop := Adm h ∧ ∀ r ∈ ev, Sat h r

def Possible (ev : List Rep) (Q : H → Prop) : Prop := ∃ h, Fam ev h ∧ Q h
def Warranted (ev : List Rep) (Q : H → Prop) : Prop := (∃ h, Fam ev h) ∧ ∀ h, Fam ev h → Q h

/-- Same condition at the two inspections (an endpoint question). -/
def Ret (h : H) : Prop := h.1 0 = h.1 2
/-- Closed throughout (a question about the course). -/
def Stayed (h : H) : Prop := h.1 0 = false ∧ h.1 1 = false ∧ h.1 2 = false

instance (h : H) : Decidable (Adm h) := by unfold Adm; infer_instance
instance (h : H) (r : Rep) : Decidable (Sat h r) := by cases r <;> unfold Sat <;> infer_instance
instance (ev : List Rep) (h : H) : Decidable (Fam ev h) := by unfold Fam; infer_instance
instance (h : H) : Decidable (Ret h) := by unfold Ret; infer_instance
instance (h : H) : Decidable (Stayed h) := by unfold Stayed; infer_instance

/-- Both readings attributed to this valve warrant the return, but not the course between. -/
theorem readings_warrant_return :
    Warranted [.closed0, .closed2] Ret ∧ ¬ Warranted [.closed0, .closed2] Stayed ∧
      Possible [.closed0, .closed2] Stayed := by
  unfold Warranted Possible; decide

/-- **Re-attributing the second reading to another valve removes the warrant for this valve's
return** while leaving it possible; nothing was deleted from the log. -/
theorem redesignate_removes_warrant :
    ¬ Warranted [.closed0] Ret ∧ Possible [.closed0] Ret := by
  unfold Warranted Possible; decide

/-- **An independent, law-backed ground preserves the conclusion** through the same
re-attribution, and even warrants the course; with no reading at all it still warrants sameness
of condition, though not which condition. -/
theorem independent_ground :
    Warranted [.closed0, .noCommand] Ret ∧ Warranted [.closed0, .noCommand] Stayed ∧
      Warranted [.noCommand] Ret ∧ ¬ Warranted [.noCommand] Stayed := by
  unfold Warranted; decide

/-- The command report is what warrants the course; without it the readings warrant only the
return. -/
theorem command_report_warrants_course :
    Warranted [.closed0, .closed2, .noCommand] Stayed ∧ ¬ Warranted [.closed0, .closed2] Stayed := by
  unfold Warranted; decide

end Log

/-! ## 4. Which return re-permits a witnessed passage

Under a total deterministic law every condition-respecting simulation is contained in future
equivalence with respect to the condition (`FutC`), and `FutC` is one (`futC_isSim`,
`isSim_le_futC`).  Under a relation, simulation is sufficient but not necessary: a passage witnessed
from `0` is permitted again from `1`, though `1` does not simulate `0` (`Branch.both_permit`,
`Branch.no_sim_0_1`). -/

section Det
variable {X L : Type}

def Total (S : LTS X L) : Prop := ∀ x a, ∃ y, S.step x a y

/-- Future equivalence with respect to the condition: after every word the two presents agree on
`C`. -/
def FutC (S : LTS X L) (C : X → Prop) (x z : X) : Prop :=
  ∀ w x' z', Run S x w x' → Run S z w z' → (C x' ↔ C z')

theorem futC_isSim {S : LTS X L} (hT : Total S) (C : X → Prop) :
    IsSim S C (FutC S C) := by
  refine ⟨fun x z h => h [] x z (Run.nil x) (Run.nil z), fun x z a x' hxz hs => ?_⟩
  obtain ⟨z', hz'⟩ := hT z a
  refine ⟨z', hz', fun w x'' z'' hx hz => ?_⟩
  exact hxz (a :: w) x'' z'' (Run.cons hs hx) (Run.cons hz' hz)

theorem isSim_le_futC {S : LTS X L} (hD : Deterministic S) {C : X → Prop} {r : X → X → Prop}
    (hr : IsSim S C r) {x z : X} (hxz : r x z) : FutC S C x z := by
  intro w x' z' hx hz
  obtain ⟨z'', hz'', hr''⟩ := sim_run hr hxz hx
  rw [run_unique hD hz hz'']
  exact hr.1 _ _ hr''

end Det

/-! Choosing late versus choosing early.  `0`: a, then b or c (via `4`); `1`: a to `2` (then only b)
or to `3` (then only c).  b leads out of the condition to `5`, d back to `6`, c to `7`.  The
condition is `≠ 5`.  Labels: 0 = a, 1 = b, 2 = c, 3 = d. -/
namespace Branch

def edges : List (Fin 8 × Fin 4 × Fin 8) :=
  [(0, 0, 4), (4, 1, 5), (4, 2, 7), (1, 0, 2), (1, 0, 3), (2, 1, 5), (3, 2, 7), (5, 3, 6)]

def S : LTS (Fin 8) (Fin 4) := ⟨fun x l y => (x, l, y) ∈ edges⟩
def C : Fin 8 → Prop := fun x => x ≠ 5

instance (x : Fin 8) (l : Fin 4) (y : Fin 8) : Decidable (S.step x l y) :=
  inferInstanceAs (Decidable ((x, l, y) ∈ edges))

theorem succ_1_a : ∀ z : Fin 8, ((1 : Fin 8), (0 : Fin 4), z) ∈ edges → z = 2 ∨ z = 3 := by
  decide
theorem no_c_from_2 : ∀ y : Fin 8, ((2 : Fin 8), (2 : Fin 4), y) ∉ edges := by decide
theorem no_b_from_3 : ∀ y : Fin 8, ((3 : Fin 8), (1 : Fin 4), y) ∉ edges := by decide

/-- `1` does not simulate `0` respecting `C`: after `a`, `0` can still do `b` and `c`; each
`a`-successor of `1` can do only one. -/
theorem no_sim_0_1 : ¬ ∃ r, IsSim S C r ∧ r 0 1 := by
  rintro ⟨r, hr, h01⟩
  obtain ⟨z, hz, h4z⟩ := hr.2 0 1 0 4 h01 (by decide)
  rcases succ_1_a z hz with rfl | rfl
  · obtain ⟨y, hy, -⟩ := hr.2 4 2 2 7 h4z (by decide)
    exact no_c_from_2 y hy
  · obtain ⟨y, hy, -⟩ := hr.2 4 3 1 5 h4z (by decide)
    exact no_b_from_3 y hy

/-- Both presents permit the passage out of `C` and back along `a b d`. -/
theorem both_permit : Permits S C 0 [0, 1, 3] ∧ Permits S C 1 [0, 1, 3] := by
  refine ⟨⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 4) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩,
    ⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 2) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩⟩

end Branch

/-! A valve that opens only through a slow cycle (reviewer's witness, critic-1): closed (0) may stay
closed or begin to open (1); 1 goes to 2; 2 closes (0).  Unlike `Valve.one_tick_persists`, which
holds for any law because one tick has no interior occasion, here the law does the work. -/
namespace SlowValve

def E : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (1, 2), (2, 0)]
def R : Fin 3 → Fin 3 → Prop := fun a b => (a, b) ∈ E

instance (a b : Fin 3) : Decidable (R a b) := inferInstanceAs (Decidable ((a, b) ∈ E))

theorem mid : ∀ a : Fin 3, R 0 a → R a 0 → a = 0 := by decide

/-- Closed at two inspections two ticks apart: the law forces that it stayed closed. -/
theorem two_ticks_persists :
    ∀ s : ℕ → Fin 3, s 0 = 0 → s 2 = 0 → PathIn R 2 s → ∀ k ≤ 2, s k = 0 := by
  intro s h0 h2 hp k hk
  have h1 : s 1 = 0 := by
    have a := hp 0 (by omega)
    have b := hp 1 (by omega)
    rw [h0] at a; rw [h2] at b
    exact mid _ a b
  interval_cases k <;> assumption

/-- Three ticks apart an excursion is lawful. -/
theorem three_ticks_excursion :
    ∃ s : ℕ → Fin 3, s 0 = 0 ∧ s 3 = 0 ∧ PathIn R 3 s ∧ s 1 = 1 :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then 2 else 0, rfl, rfl,
    fun k hk => by interval_cases k <;> decide, rfl⟩

end SlowValve

end Research.A010.Courses
