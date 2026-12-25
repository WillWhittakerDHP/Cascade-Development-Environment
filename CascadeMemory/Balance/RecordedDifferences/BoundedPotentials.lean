import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Abel

/-!
# Values between bounds under one-sided constraints

Let `E` be a reflexive and transitive relation on a finite set, and let `f v w` bound the value at `w` by the value at
`v` along `E v w`.  If the maps `f v w` are monotone, carry meets to meets, compose and do not raise values on the
diagonal, then some values in a lattice lie between the bounds `lo` and `hi` and keep all the constraints iff each lower
bound is at most what the upper bounds allow it: `lo w ≤ f v w (hi v)` along `E` (`exists_between_iff`).

In a lattice-ordered commutative group the maps can add a distance `d v w` that is subadditive along `E`
(`exists_between_add_iff`).  So the window condition for recorded differences with capped omissions is necessary and
sufficient in every linearly ordered commutative group, with no division (`window_feasibility_group`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences.BoundedPotentials

section Lattice

variable {V L : Type*} [Fintype V] [Lattice L]

theorem exists_between_iff (E : V → V → Prop) (hr : ∀ v, E v v) (ht : ∀ u v w, E u v → E v w → E u w)
    (f : V → V → L → L) (hinf : ∀ v w x y, f v w x ⊓ f v w y ≤ f v w (x ⊓ y))
    (hmono : ∀ v w, Monotone (f v w)) (hid : ∀ v x, f v v x ≤ x)
    (hcomp : ∀ u v w x, E u v → E v w → f u w x ≤ f v w (f u v x)) (lo hi : V → L) :
    (∃ t : V → L, (∀ v, t v ∈ Set.Icc (lo v) (hi v)) ∧ ∀ v w, E v w → t w ≤ f v w (t v)) ↔
      ∀ v w, E v w → lo w ≤ f v w (hi v) := by
  classical
  constructor
  · rintro ⟨t, h, hs⟩ v w hvw
    exact (h w).1.trans ((hs v w hvw).trans (hmono v w (h v).2))
  · intro H
    let S : V → Finset V := fun w => univ.filter fun v => E v w
    have hS : ∀ w, (S w).Nonempty := fun w => ⟨w, by simp [S, hr]⟩
    let t : V → L := fun w => (S w).inf' (hS w) fun v => f v w (hi v)
    have tle : ∀ v w, E v w → t w ≤ f v w (hi v) := fun v w h =>
      inf'_le (fun v => f v w (hi v)) (by simp [S, h])
    refine ⟨t, fun w => ⟨le_inf' _ _ fun v hv => H v w (by simpa [S] using hv),
      (tle w w (hr w)).trans (hid w _)⟩, fun v w hvw => ?_⟩
    have : ∀ s : Finset V, ∀ hs : s.Nonempty, (∀ u ∈ s, E u v) →
        t w ≤ f v w (s.inf' hs fun u => f u v (hi u)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        intro h
        have ha := h a (mem_singleton_self a)
        simpa using (tle a w (ht _ _ _ ha hvw)).trans (hcomp a v w _ ha hvw)
      | cons a s ha hs ih =>
        intro h
        have h1 := h a (mem_cons_self a s)
        rw [inf'_cons hs]
        refine le_trans (le_inf ?_ (ih fun u hu => h u (mem_cons_of_mem hu))) (hinf _ _ _ _)
        exact (tle a w (ht _ _ _ h1 hvw)).trans (hcomp a v w _ h1 hvw)
    exact this (S v) (hS v) fun u hu => by simpa [S] using hu

end Lattice

theorem exists_between_add_iff {V G : Type*} [Fintype V] [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (E : V → V → Prop) (hr : ∀ v, E v v) (ht : ∀ u v w, E u v → E v w → E u w)
    (d : V → V → G) (hd : ∀ v, d v v ≤ 0) (htri : ∀ u v w, E u v → E v w → d u w ≤ d u v + d v w)
    (lo hi : V → G) :
    (∃ t : V → G, (∀ v, t v ∈ Set.Icc (lo v) (hi v)) ∧ ∀ v w, E v w → t w ≤ t v + d v w) ↔
      ∀ v w, E v w → lo w ≤ hi v + d v w :=
  exists_between_iff E hr ht (fun v w x => x + d v w)
    (fun v w x y => le_of_eq (inf_add x y (d v w)).symm)
    (fun v w x y h => add_le_add h le_rfl)
    (fun v x => add_le_of_nonpos_right (hd v))
    (fun u v w x h h' => by rw [add_assoc]; exact add_le_add le_rfl (htri _ _ _ h h')) lo hi

section Window

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private def R (r : ℕ → G) (a b : ℕ) : G := ∑ i ∈ Ioc a b, r i

private theorem R_add {r : ℕ → G} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : R r a b + R r b c = R r a c :=
  Finset.sum_Ioc_consecutive r hab hbc

private theorem window (m : ℕ) (L U r cap : ℕ → G) (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    (∃ s h : ℕ → G, (∀ i, i ≤ m → L i ≤ s i ∧ s i ≤ U i) ∧
        ∀ i, 1 ≤ i → i ≤ m → 0 ≤ h i ∧ h i ≤ cap i ∧ r i = s i - s (i - 1) + h i) ↔
      (∀ i, i ≤ m → L i ≤ U i) ∧
        ∀ a b, a < b → b ≤ m → L b - U a ≤ R r a b ∧ R r a b ≤ U b - L a + R cap a b := by
  -- cumulative caps and records
  let C : Fin (m + 1) → G := fun v => R cap 0 v
  let S : Fin (m + 1) → G := fun v => R r 0 v
  have Cmono : ∀ v w : Fin (m + 1), v ≤ w → C v ≤ C w := fun v w h => by
    have := R_add (r := cap) (Nat.zero_le v) (Fin.val_fin_le.2 h)
    have h0 : 0 ≤ R cap v w := Finset.sum_nonneg fun i hi => by
      rw [Finset.mem_Ioc] at hi; exact hcap i (by omega) (by omega)
    simp only [C, ← this]; exact le_add_of_nonneg_right h0
  have key := exists_between_add_iff (V := Fin (m + 1)) (G := G) (fun _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun v w => (C v - C w)⁺) (fun _ => by simp)
    (fun u v w _ _ => by
      have h1 : C u - C w = (C u - C v) + (C v - C w) := by abel
      rw [h1]
      exact sup_le (add_le_add le_sup_left le_sup_left)
        (add_nonneg (posPart_nonneg _) (posPart_nonneg _)))
    (fun v => L v - S v) (fun v => U v - S v)
  simp only [forall_const] at key
  -- the general condition is the window condition
  have cond : (∀ v w : Fin (m + 1), L w - S w ≤ U v - S v + (C v - C w)⁺) ↔
      (∀ i, i ≤ m → L i ≤ U i) ∧
        ∀ a b, a < b → b ≤ m → L b - U a ≤ R r a b ∧ R r a b ≤ U b - L a + R cap a b := by
    constructor
    · intro H
      refine ⟨fun i hi => ?_, fun a b hab hb => ⟨?_, ?_⟩⟩
      · simpa using H ⟨i, by omega⟩ ⟨i, by omega⟩
      · have := H ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [posPart_eq_zero.2 (sub_nonpos.2 (Cmono _ _ (Fin.val_fin_le.1 hab.le)))] at this
        have e := R_add (r := r) (Nat.zero_le a) hab.le
        simp only [S, add_zero, ← e] at this
        rw [← sub_nonneg] at this ⊢
        convert this using 1; abel
      · have := H ⟨b, by omega⟩ ⟨a, by omega⟩
        rw [posPart_of_nonneg (sub_nonneg.2 (Cmono _ _ (Fin.val_fin_le.1 hab.le)))] at this
        have e := R_add (r := r) (Nat.zero_le a) hab.le
        have e' := R_add (r := cap) (Nat.zero_le a) hab.le
        simp only [S, C, ← e, ← e'] at this
        rw [← sub_nonneg] at this ⊢
        convert this using 1; abel
    · rintro ⟨h1, h2⟩ v w
      rcases lt_trichotomy (v : ℕ) w with h | h | h
      · rw [posPart_eq_zero.2 (sub_nonpos.2 (Cmono _ _ (Fin.val_fin_le.1 h.le))), add_zero]
        have := (h2 v w h (by omega)).1
        have e := R_add (r := r) (Nat.zero_le v) h.le
        simp only [S, ← e]
        rw [← sub_nonneg] at this ⊢
        convert this using 1; abel
      · obtain rfl := Fin.ext h
        simpa using h1 v (by omega)
      · rw [posPart_of_nonneg (sub_nonneg.2 (Cmono _ _ (Fin.val_fin_le.1 h.le)))]
        have := (h2 w v h (by omega)).2
        have e := R_add (r := r) (Nat.zero_le w) h.le
        have e' := R_add (r := cap) (Nat.zero_le w) h.le
        simp only [S, C, ← e, ← e']
        rw [← sub_nonneg] at this ⊢
        convert this using 1; abel
  rw [← cond, ← key]
  have step : ∀ (f : ℕ → G) k, R f 0 (k + 1) = R f 0 k + f (k + 1) := fun f k =>
    Finset.sum_Ioc_succ_top (Nat.zero_le k) f
  constructor
  · rintro ⟨s, h, band, hs⟩
    refine ⟨fun v => s v - S v, fun v => ⟨sub_le_sub_right (band v (by omega)).1 _,
      sub_le_sub_right (band v (by omega)).2 _⟩, fun v w => ?_⟩
    -- adjacent steps, then telescoping
    have adj : ∀ k, k + 1 ≤ m → s (k+1) - R r 0 (k+1) ≤ s k - R r 0 k ∧
        (s k - R r 0 k) + R cap 0 k ≤ (s (k+1) - R r 0 (k+1)) + R cap 0 (k+1) := by
      intro k hk
      obtain ⟨h0, hc, e⟩ := hs (k + 1) (by omega) hk
      rw [Nat.add_sub_cancel] at e
      rw [step r, step cap]
      constructor
      · rw [← sub_nonneg]; convert h0 using 1; rw [e]; abel
      · rw [← sub_nonneg]; convert sub_nonneg.2 hc using 1; rw [e]; abel
    have anti : ∀ a b, a ≤ b → b ≤ m → s b - R r 0 b ≤ s a - R r 0 a ∧
        (s a - R r 0 a) + R cap 0 a ≤ (s b - R r 0 b) + R cap 0 b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact fun _ => ⟨le_rfl, le_rfl⟩
      | succ n _ ih =>
        intro hn
        exact ⟨(adj n hn).1.trans (ih (by omega)).1, (ih (by omega)).2.trans (adj n hn).2⟩
    dsimp only
    rcases le_total (v : ℕ) w with hvw | hvw
    · exact le_add_of_le_of_nonneg (anti v w hvw (by omega)).1 (posPart_nonneg _)
    · refine le_trans ?_ (add_le_add le_rfl le_sup_left)
      have := (anti w v hvw (by omega)).2
      rw [← sub_nonneg] at this ⊢
      simp only [S, C]; convert this using 1; abel
  · rintro ⟨t, band, hs⟩
    let p : ℕ → G := fun i => if hi : i < m + 1 then t ⟨i, hi⟩ else 0
    refine ⟨fun i => p i + R r 0 i, fun i => p (i - 1) - p i, fun i hi => ?_, fun i h1 hi => ?_⟩
    · have := band ⟨i, by omega⟩
      simp only [p, show i < m + 1 by omega, dite_eq_left]
      exact ⟨sub_le_iff_le_add.1 this.1, le_sub_iff_add_le.1 this.2⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hk : (⟨k, by omega⟩ : Fin (m+1)) ≤ ⟨k+1, by omega⟩ := by simp [Fin.le_def]
      have a1 := hs ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      have a2 := hs ⟨k + 1, by omega⟩ ⟨k, by omega⟩
      rw [posPart_eq_zero.2 (sub_nonpos.2 (Cmono _ _ hk)), add_zero] at a1
      rw [posPart_of_nonneg (sub_nonneg.2 (Cmono _ _ hk))] at a2
      simp only [C, step cap, add_sub_cancel_left] at a2
      simp only [p, Nat.add_sub_cancel, show k < m + 1 by omega, show k + 1 < m + 1 by omega, dite_eq_left]
      refine ⟨sub_nonneg.2 a1, sub_le_iff_le_add'.2 a2, ?_⟩
      rw [step r]; abel

theorem window_feasibility_group (m : ℕ) (L U r cap : ℕ → G) (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    (∃ s h : ℕ → G, (∀ i, i ≤ m → L i ≤ s i ∧ s i ≤ U i) ∧
        ∀ i, 1 ≤ i → i ≤ m → 0 ≤ h i ∧ h i ≤ cap i ∧ r i = s i - s (i - 1) + h i) ↔
      (∀ i, i ≤ m → L i ≤ U i) ∧
        ∀ a b, a < b → b ≤ m → L b - U a ≤ ∑ i ∈ Ioc a b, r i ∧
          ∑ i ∈ Ioc a b, r i ≤ U b - L a + ∑ i ∈ Ioc a b, cap i :=
  window m L U r cap hcap

end Window

end Cascade.Balance.RecordedDifferences.BoundedPotentials
