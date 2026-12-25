import Mathlib.Tactic
import CascadeMemory.Dynamics.Runs.Returns

open Cascade.Dynamics.Bisimulation (LTS)
open Cascade.Dynamics.Runs (Run Run.cons Run.nil)

/-!
# Courses between observed endpoints: elapsed time and repeatability

1. **Known elapsed time.**  A course of `n` steps that is at `y` after `k ≤ n` steps is a course of `k` steps to `y`
   and one of `n - k` steps from it (`exists_pathIn_through_iff`), also when the present at each occasion is
   restricted to a given set (`reachWithin_through_iff`).  Every lawful course of exactly `n` steps from `x` to `z`
   stays in `C` iff no `y ∉ C` is reachable from `x` in `k` steps and reaches `z` in `n - k` (`timed_between_iff`).
   Under the law of `Examples.SlowValve`, being closed at two occasions two ticks apart gives persistence, and three
   ticks apart does not (`Examples.SlowValve.two_ticks_persists`, `Examples.SlowValve.three_ticks_excursion`).
2. **A witnessed excursion and its repetition.**  A word *permits* a passage out of `C` and back
   when some course along it makes the passage, and *forces* it when it can be applied and every
   course along it leaves `C` and ends in `C`.  Under a deterministic law a
   permitted passage is forced (`det_permits_forces`); under a relation it may only be permitted
   (`Examples.endpoints_not_forces` in `Examples/TraceLimits.lean`).  A passage permitted at `x` is permitted at any
   `z` simulating `x` respecting `C` (`permits_of_sim`).  A return of the class `C` alone does not suffice
   (`Examples.ClassReturn.class_return_blocks`).
   Under a total deterministic law, every simulation respecting `C` is contained in future equivalence with respect to
   `C` (`FutC`), and `FutC` is itself one (`isSim_le_futC`, `futC_isSim`).  Neither is necessary for permitting the same
   words (`Examples.Shortcut.permits_eq_not_condTrace_le` for `FutC` under such a law, `Examples.BranchingLaw` for
   simulation under a relation, in `Examples/TraceLimits.lean`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses

/-! ## 1. Known elapsed time -/

section Timed
variable {X : Type} (R : X → X → Prop)

/-- `s` is lawful for its first `n` steps. -/
def PathIn (n : ℕ) (s : ℕ → X) : Prop := ∀ k < n, R (s k) (s (k + 1))

/-- `y` is reachable from `x` in exactly `n` steps. -/
def ReachIn (n : ℕ) (x y : X) : Prop := ∃ s : ℕ → X, s 0 = x ∧ s n = y ∧ PathIn R n s

/-- `z` is reached from `x` in exactly `n` steps, with the present at each occasion `k ≤ n` in `P k`. -/
def ReachWithin (P : ℕ → Set X) (n : ℕ) (x z : X) : Prop :=
  ∃ s : ℕ → X, s 0 = x ∧ s n = z ∧ PathIn R n s ∧ ∀ k ≤ n, s k ∈ P k

theorem exists_glue {X : Type*} {k : ℕ} {s t : ℕ → X} (h : s k = t 0) :
    ∃ r : ℕ → X, (∀ j ≤ k, r j = s j) ∧ ∀ j, r (k + j) = t j := by
  refine ⟨fun j => if j ≤ k then s j else t (j - k), fun j hj => if_pos hj, fun j => ?_⟩
  rcases j with _ | j
  · simpa using h
  · simp

variable {R}

theorem reachWithin_through_iff {P : ℕ → Set X} {n k : ℕ} (hk : k ≤ n) {x y z : X} :
    (∃ s, s 0 = x ∧ s k = y ∧ s n = z ∧ PathIn R n s ∧ ∀ j ≤ n, s j ∈ P j) ↔
      ReachWithin R P k x y ∧ ReachWithin R (fun j => P (k + j)) (n - k) y z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨s, rfl, rfl, rfl, hs, hP⟩
    exact ⟨⟨s, rfl, rfl, fun j hj => hs j (by omega), fun j hj => hP j (by omega)⟩, fun j => s (k + j), rfl, rfl,
      fun j hj => hs (k + j) (by omega), fun j hj => hP (k + j) (by omega)⟩
  · rintro ⟨⟨s, rfl, rfl, hs, hP⟩, t, h0, rfl, ht, hQ⟩
    obtain ⟨r, h1, h2⟩ := exists_glue h0.symm
    refine ⟨r, h1 0 k.zero_le, h1 k le_rfl, h2 m, fun j hj => ?_, fun j hj => ?_⟩
    · rcases lt_or_ge j k with h | h
      · rw [h1 j h.le, h1 (j + 1) h]; exact hs j h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h2, Nat.add_assoc, h2]; exact ht i (by omega)
    · rcases le_total j k with h | h
      · rw [h1 j h]; exact hP j h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h2]; exact hQ i (by omega)

theorem reachWithin_univ_iff {n : ℕ} {x z : X} : ReachWithin R (fun _ => Set.univ) n x z ↔ ReachIn R n x z := by
  simp [ReachWithin, ReachIn]

theorem exists_pathIn_through_iff {n k : ℕ} (hk : k ≤ n) {x y z : X} :
    (∃ s, PathIn R n s ∧ s 0 = x ∧ s k = y ∧ s n = z) ↔ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  rw [← reachWithin_univ_iff, ← reachWithin_univ_iff, ← reachWithin_through_iff (P := fun _ => Set.univ) hk]
  exact exists_congr fun s => by simp; tauto

variable (R)

theorem timed_between_iff (C : X → Prop) (n : ℕ) (x z : X) :
    (∀ s : ℕ → X, s 0 = x → s n = z → PathIn R n s → ∀ k ≤ n, C (s k)) ↔
      ¬ ∃ k y, k ≤ n ∧ ¬ C y ∧ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  constructor
  · rintro H ⟨k, y, hk, hy, h⟩
    obtain ⟨s, hp, h0, rfl, hn⟩ := (exists_pathIn_through_iff hk).2 h
    exact hy (H s h0 hn hp k hk)
  · exact fun H s h0 hn hp k hk => by_contra fun hc =>
      H ⟨k, s k, hk, hc, (exists_pathIn_through_iff hk).1 ⟨s, hp, h0, rfl, hn⟩⟩

end Timed

/-! A valve that needs at least three ticks for any excursion (`0` closed, `1`, `2` open): closed (0) may stay closed or
begin to open (1); 1 goes to 2; 2 closes (0). -/
namespace Examples.SlowValve

def R : Fin 3 → Fin 3 → Prop := fun x y =>
  (x = 0 ∧ (y = 0 ∨ y = 1)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

theorem two_ticks_persists :
    ∀ s : ℕ → Fin 3, s 0 = 0 → s 2 = 0 → PathIn R 2 s → ∀ k ≤ 2, s k = 0 := by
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

theorem three_ticks_excursion :
    ∃ s : ℕ → Fin 3, s 0 = 0 ∧ s 3 = 0 ∧ PathIn R 3 s ∧ s 1 = 1 := by
  refine ⟨fun n => if n = 1 then 1 else if n = 2 then 2 else 0, rfl, rfl, fun k hk => ?_, rfl⟩
  interval_cases k <;> simp [R]

end Examples.SlowValve

/-! ## 2. Witnessed excursions and repetition -/

section Repeat
variable {X L : Type}

/-- The word **permits** a passage out of `C` and back. -/
def Permits (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  ∃ u v y z, w = u ++ v ∧ Run S x u y ∧ ¬ C y ∧ Run S y v z ∧ C z

/-- A run along `w` every present of which lies in `C`. -/
inductive RunIn (S : LTS X L) (C : X → Prop) : X → List L → X → Prop
  | nil {x : X} : C x → RunIn S C x [] x
  | cons {x y z : X} {a : L} {w : List L} : C x → S.step a x y → RunIn S C y w z →
      RunIn S C x (a :: w) z

/-- The word **forces** the passage: it can be applied, and every course along it (not merely every
endpoint) leaves `C`, and every course ends in `C`.  Only courses that spend the whole word count: one that blocks
earlier is ignored (`ForcesMax` in `ConditionTraces.lean` counts it). -/
def Forces (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  (∃ z, Run S x w z) ∧ (∀ z, Run S x w z → C z) ∧ ¬ ∃ z, RunIn S C x w z

def Deterministic (S : LTS X L) : Prop := ∀ x a y y', S.step a x y → S.step a x y' → y = y'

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

theorem det_permits_forces {S : LTS X L} (hS : Deterministic S) {C : X → Prop} {x : X}
    {w : List L} (h : Permits S C x w) : Forces S C x w := by
  obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := h
  refine ⟨⟨z, hu.append hv⟩, fun z' hz' => (run_unique hS (hu.append hv) hz') ▸ hz, ?_⟩
  rintro ⟨z', hin⟩
  obtain ⟨y', hy', hc⟩ := hin.prefix
  exact hy (run_unique hS hu hy' ▸ hc)

/-- A simulation that respects `C`. -/
def IsSim (S : LTS X L) (C : X → Prop) (r : X → X → Prop) : Prop :=
  (∀ x z, r x z → (C x ↔ C z)) ∧ ∀ x z a x', r x z → S.step a x x' → ∃ z', S.step a z z' ∧ r x' z'

theorem sim_run {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r) {x z x' : X}
    {w : List L} (hxz : r x z) (h : Run S x w x') : ∃ z', Run S z w z' ∧ r x' z' :=
  h.exists_of_matching hr.2 hxz

theorem permits_of_sim {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r)
    {x z : X} {w : List L} (hxz : r x z) (h : Permits S C x w) : Permits S C z w := by
  obtain ⟨u, v, y, e, rfl, hu, hy, hv, he⟩ := h
  obtain ⟨y', hu', hry⟩ := sim_run hr hxz hu
  obtain ⟨e', hv', hre⟩ := sim_run hr hry hv
  exact ⟨u, v, y', e', rfl, hu', fun h => hy ((hr.1 _ _ hry).2 h), hv', (hr.1 _ _ hre).1 he⟩

def Total (S : LTS X L) : Prop := ∀ x a, ∃ y, S.step a x y

/-- Future equivalence with respect to the condition: after every word, the two presents agree on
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

end Repeat

/-! A valve that seizes: new and closed (0), open (1), closed and seized (2). -/
namespace Examples.ClassReturn

def S : LTS (Fin 3) Unit := ⟨fun _ x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)⟩
def C : Fin 3 → Prop := fun x => x ≠ 1

instance : DecidablePred C := fun x => by unfold C; infer_instance

theorem from_two {u : List Unit} {y : Fin 3} (h : Run S 2 u y) : y = 2 := by
  cases h with
  | nil => rfl
  | cons hs _ => rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem class_return_blocks :
    Permits S C 0 [(), ()] ∧ C 0 ∧ C 2 ∧ (0 : Fin 3) ≠ 2 ∧ ∀ w, ¬ Permits S C 2 w := by
  refine ⟨⟨[()], [()], 1, 2, rfl, Run.cons (Or.inl ⟨rfl, rfl⟩) (Run.nil _), fun h => h rfl,
    Run.cons (Or.inr ⟨rfl, rfl⟩) (Run.nil _), by decide⟩, by decide, by decide, by decide, ?_⟩
  rintro w ⟨u, v, y, z, -, hu, hy, -, -⟩
  exact hy (by rw [from_two hu]; decide)

end Examples.ClassReturn

end Cascade.Dynamics.Courses
