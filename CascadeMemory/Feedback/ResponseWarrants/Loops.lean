import CascadeMemory.Feedback.ResponseWarrants.Basic
import Mathlib
import CascadeMemory.Feedback.Balance.LoopWellPosedness
import CascadeMemory.Dynamics.Reactions.OrthogonalSteps

open Cascade.Feedback.Balance (DownSlope SlopeAgg iterate_sub_fixed_le loopG residual_slope unified_exists_unique)
open Cascade.Dynamics.Reactions (Consistent)
open Cascade.Dynamics.Reactions.Compose (E2 Q par)

/-!
# Feedback warrants: loop transfer, scalar bracketing, broadcast multiplicity, residual relaxation

1. `LoopTransfer`: the interconnection and its loop have the same set of answers to every question (`image_interB`), so
   existence, `π`-determinacy, settling and necessity agree: a question `π` on interconnected pairs is determined iff
   `x2 ↦ π (g1 u x2, x2)` is determined on the loop set.  Determinacy of the `x1`-question does not give that of the
   `x2`-question (`fst_determined_snd_not`).
2. `Bracket`: a continuous, strictly increasing residual with `r a ≤ 0 ≤ r b` has exactly one zero, and it lies in
   `[a, b]` (`existsUnique_zero_of_signs`).  For the scalar loop under the net-slope hypotheses (`c h < m`) every
   question is settled (`settles_loop`), and the balance lies in `[a, b]` iff the residual has these signs
   (`band_iff_residual_signs`).
3. `Multiplicity`: two components `a / b` and `b / a`, each total, whose broadcast composite has
   exactly two consistent emission sets (`∅` and `{a, b}`) at the empty stimulus (`whole_two`); with `Compose.P` in
   place of `a / b` it has none (`Compose.whole_none`).  As loops on `Bool`, the identity loop has two balances and the
   negation loop none.
4. `Relaxation`: `s ↦ s - κ r s` with lower slope `μ = m - c h > 0`, upper slope `L`, `0 < κ`,
   `κ L ≤ 1` is a `(1 - κ μ)`-contraction; its fixed points are the balances and its iterates converge
   geometrically to the balance.
-/

set_option autoImplicit false

namespace Cascade.Feedback.ResponseWarrants.Loops

open Function Filter Topology ResponseWarrants

/-! ## 1. Transfer across loop reduction -/

section LoopTransfer

variable {U Ans : Type*}

variable {X1 X2 : Type*}

/-- The interconnected behaviour, as a behaviour `U → X1 × X2 → Prop`. -/
def interB (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) : U → X1 × X2 → Prop :=
  fun u p => p ∈ interconnect g1 R2 u

/-- The loop behaviour, as a behaviour `U → X2 → Prop`. -/
def loopB (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) : U → X2 → Prop :=
  fun u x2 => x2 ∈ loopSet g1 R2 u

theorem image_interB (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) (π : X1 × X2 → Ans) :
    π '' B (interB g1 R2) u = (fun x2 => π (g1 u x2, x2)) '' B (loopB g1 R2) u := by
  ext a
  constructor
  · rintro ⟨⟨x, b⟩, ⟨e, h⟩, rfl⟩
    obtain rfl : x = g1 u b := e
    exact ⟨b, h, rfl⟩
  · rintro ⟨b, h, rfl⟩
    exact ⟨(g1 u b, b), ⟨rfl, h⟩, rfl⟩

theorem determines_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) (π : X1 × X2 → Ans) :
    Determines (interB g1 R2) π u ↔ Determines (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) u := by
  rw [determines_iff_image_subsingleton, image_interB, ← determines_iff_image_subsingleton]

theorem existence_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) :
    Existence (interB g1 R2) u ↔ Existence (loopB g1 R2) u := by
  rw [existence_iff_image id, image_interB, ← existence_iff_image]

theorem settles_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) (π : X1 × X2 → Ans) :
    Settles (interB g1 R2) π u ↔ Settles (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) u := by
  rw [settles_iff_image, image_interB, ← settles_iff_image]

theorem necessarily_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) (π : X1 × X2 → Ans)
    (P : Ans → Prop) :
    Necessarily (interB g1 R2) π P u ↔ Necessarily (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) P u := by
  rw [necessarily_iff_image, image_interB, ← necessarily_iff_image]

theorem fst_determined_snd_not :
    Determines (interB (fun (_ : Unit) (_ : Bool) => (0 : ℕ)) (fun _ _ _ => True)) Prod.fst () ∧
      ¬ Determines (interB (fun (_ : Unit) (_ : Bool) => (0 : ℕ)) (fun _ _ _ => True))
        Prod.snd () := by
  constructor
  · intro x hx y hy
    have h1 : x.1 = 0 := hx.1
    have h2 : y.1 = 0 := hy.1
    rw [h1, h2]
  · intro h
    have := h (0, false) ⟨rfl, trivial⟩ (0, true) ⟨rfl, trivial⟩
    exact Bool.false_ne_true this

end LoopTransfer

/-! ## 2. Scalar bracketing -/

section Bracket

theorem existsUnique_zero_Icc {r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn r (Set.Icc a b)) (hm : StrictMonoOn r (Set.Icc a b))
    (ha : r a ≤ 0) (hb : 0 ≤ r b) : ∃! s, s ∈ Set.Icc a b ∧ r s = 0 := by
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
  exact ⟨s, ⟨hs, hrs⟩, fun s' ⟨hs', hrs'⟩ => hm.injOn hs' hs (hrs'.trans hrs.symm)⟩

theorem existsUnique_zero_of_signs {r : ℝ → ℝ} {a b : ℝ} (hc : Continuous r)
    (hm : StrictMono r) (ha : r a ≤ 0) (hb : 0 ≤ r b) :
    (∃! s, r s = 0) ∧ ∀ s, r s = 0 → a ≤ s ∧ s ≤ b := by
  have loc : ∀ s, r s = 0 → a ≤ s ∧ s ≤ b := fun s hs =>
    ⟨hm.le_iff_le.1 (hs ▸ ha), hm.le_iff_le.1 (hs ▸ hb)⟩
  have hab : a ≤ b := hm.le_iff_le.1 (ha.trans hb)
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha, hb⟩
  exact ⟨⟨s, hrs, fun s' hs' => hm.injective (hs'.trans hrs.symm)⟩, loc⟩

open Feedback.Balance

variable {pool tgt : ℝ → ℝ} {m c h u : ℝ}

/-- The scalar loop as a behaviour: drive `u`, response `s`, balance `pool s = tgt (u - h s)`. -/
def loopR (pool tgt : ℝ → ℝ) (h : ℝ) : ℝ → ℝ → Prop := fun u s => pool s = tgt (u - h * s)

theorem loopR_iff (u s : ℝ) : loopR pool tgt h u s ↔ loopG pool tgt h u s = 0 := by
  simp only [loopR, loopG, sub_eq_zero]

theorem loopG_strictMono (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hgain : c * h < m) (u : ℝ) : StrictMono (loopG pool tgt h u) := fun a b hab => by
  have := residual_slope hS hd hh u hab.le
  have : 0 < (m - c * h) * (b - a) := mul_pos (by linarith) (by linarith)
  linarith

theorem settles_loop (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hgain : c * h < m) {Ans : Type*} (π : ℝ → Ans) : Settles (loopR pool tgt h) π u :=
  let ⟨s, hs, hu⟩ := unified_exists_unique hS hc hd hh hgain u
  ⟨⟨s, hs⟩, fun x hx y hy => by rw [hu x hx, hu y hy]⟩

theorem band_iff_residual_signs (hS : SlopeAgg pool m) (hc : Continuous tgt)
    (hd : DownSlope tgt c) (hh : 0 ≤ h) (hgain : c * h < m) (a b : ℝ) :
    Necessarily (loopR pool tgt h) id (fun v => a ≤ v ∧ v ≤ b) u ↔
      loopG pool tgt h u a ≤ 0 ∧ 0 ≤ loopG pool tgt h u b := by
  have hm := loopG_strictMono hS hd hh hgain u
  obtain ⟨s, hs, hu⟩ := unified_exists_unique hS hc hd hh hgain u
  rw [← (loopR_iff u s).1 hs, hm.le_iff_le, hm.le_iff_le]
  exact ⟨fun H => H s hs, fun H x hx => hu x hx ▸ H⟩

end Bracket

/-! ## 3. Multiplicity of a broadcast composite of total components -/

namespace Multiplicity

open Dynamics.Reactions Dynamics.Reactions.Compose

open Classical in
/-- Component `P`: `a / b` (emits `b` when `a` is present). -/
noncomputable def P : Set E2 → Set E2 := fun S => if false ∈ S then {true} else ∅

theorem P_total (E : Set E2) : ∃! G, Consistent Multiplicity.P E G := by
  classical
  by_cases ha : false ∈ E
  · refine ⟨{true}, by simp [Consistent, Multiplicity.P, ha], fun G hG => ?_⟩
    rw [hG]; simp [Multiplicity.P, ha]
  · refine ⟨∅, by simp [Consistent, Multiplicity.P, ha], fun G hG => ?_⟩
    have hg : false ∉ G := by
      intro hg
      have : false ∈ Multiplicity.P (E ∪ G) := hG ▸ hg
      by_cases h : false ∈ E ∪ G <;> simp [Multiplicity.P, h] at this
    rw [hG]; simp [Multiplicity.P, ha, hg]

theorem whole_consistent_iff (G : Set E2) :
    Consistent (par Multiplicity.P Q) ∅ G ↔ G = ∅ ∨ G = Set.univ := by
  classical
  simp only [Consistent, par, Set.empty_union]
  by_cases ha : false ∈ G <;> by_cases hb : true ∈ G
  · have hG : G = Set.univ := by
      ext x; cases x <;> simp [ha, hb]
    subst hG; simp [Multiplicity.P, Q]
  · constructor
    · intro h
      exfalso; apply hb; rw [h]; simp [Multiplicity.P, ha]
    · rintro (h | h)
      · rw [h] at ha; simp at ha
      · rw [h] at hb; simp at hb
  · constructor
    · intro h
      exfalso; apply ha; rw [h]; simp [Q, hb]
    · rintro (h | h)
      · rw [h] at hb; simp at hb
      · rw [h] at ha; simp at ha
  · have hG : G = ∅ := by
      ext x; cases x <;> simp [ha, hb]
    subst hG; simp [Multiplicity.P, Q]

theorem whole_two :
    (∀ E, ∃! G, Consistent Multiplicity.P E G) ∧ (∀ E, ∃! G, Consistent Q E G) ∧
      {G | Consistent (par Multiplicity.P Q) ∅ G} = {∅, Set.univ} ∧ (∅ : Set E2) ≠ Set.univ := by
  refine ⟨Multiplicity.P_total, Dynamics.Reactions.Compose.Q_total, ?_, ?_⟩
  · ext G; simp [whole_consistent_iff]
  · intro h
    have : true ∈ (Set.univ : Set E2) := trivial
    rw [← h] at this; exact this

/-! ### The loopEquiv form on `Bool` -/

theorem id_loop_card :
    Nat.card (interconnect (fun (_ : Unit) (b : Bool) => b)
      (fun _ x1 x2 => x2 = (fun (_ : Unit) (a : Bool) => a) () x1) ()) = 2 := by
  rw [Nat.card_congr (loopEquivFun (fun (_ : Unit) (b : Bool) => b)
      (fun (_ : Unit) (a : Bool) => a) ())]
  have : Function.fixedPoints (fun x2 : Bool => x2) = Set.univ := by
    ext x; simp [Function.fixedPoints, Function.IsFixedPt]
  rw [this, Nat.card_univ]; simp

theorem neg_loop_empty :
    interconnect (fun (_ : Unit) (b : Bool) => b)
      (fun _ x1 x2 => x2 = (fun (_ : Unit) (a : Bool) => !a) () x1) () = ∅ := by
  ext ⟨x1, x2⟩
  simp only [interconnect, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  subst h1
  cases x1 <;> simp at h2

end Multiplicity

/-! ## 4. Discrete residual relaxation -/

section Relaxation

open Feedback.Balance

variable {pool tgt : ℝ → ℝ} {m c h u L κ : ℝ}

/-- One relaxation step `s ↦ s - κ (pool s - tgt (u - h s))`. -/
def relax (pool tgt : ℝ → ℝ) (h u κ : ℝ) (s : ℝ) : ℝ := s - κ * loopG pool tgt h u s

theorem relax_contraction (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) (a b : ℝ) :
    |relax pool tgt h u κ a - relax pool tgt h u κ b| ≤ (1 - κ * (m - c * h)) * |a - b| := by
  have key : ∀ x y, x ≤ y → |relax pool tgt h u κ x - relax pool tgt h u κ y| ≤
      (1 - κ * (m - c * h)) * |x - y| := by
    intro x y hxy
    have lo := residual_slope hS hd hh u hxy
    have up := hUp x y hxy
    set d := loopG pool tgt h u y - loopG pool tgt h u x
    have e : relax pool tgt h u κ y - relax pool tgt h u κ x = (y - x) - κ * d := by
      simp only [relax, d]; ring
    have h1 : κ * ((m - c * h) * (y - x)) ≤ κ * d := mul_le_mul_of_nonneg_left lo hκ.le
    have h2 : κ * d ≤ κ * (L * (y - x)) := mul_le_mul_of_nonneg_left up hκ.le
    have h3 : 0 ≤ (1 - κ * L) * (y - x) := mul_nonneg (by linarith) (by linarith)
    rw [abs_sub_comm, e, abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x),
      abs_of_nonneg (by nlinarith)]
    nlinarith
  rcases le_total a b with hab | hab
  · exact key a b hab
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a hab

theorem relax_fixed_iff (hκ : κ ≠ 0) (s : ℝ) :
    relax pool tgt h u κ s = s ↔ pool s = tgt (u - h * s) := by
  simp only [relax, loopG]
  constructor
  · intro e
    have : κ * (pool s - tgt (u - h * s)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hκ
    · linarith
  · intro e; rw [e]; ring

theorem relax_rate (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) {sstar : ℝ} (hstar : pool sstar = tgt (u - h * sstar))
    (s₀ : ℝ) (n : ℕ) :
    |(relax pool tgt h u κ)^[n] s₀ - sstar| ≤ (1 - κ * (m - c * h)) ^ n * |s₀ - sstar| :=
  iterate_sub_fixed_le (relax_contraction hS hd hh hUp hκ hκL) ((relax_fixed_iff hκ.ne' _).2 hstar) s₀ n

theorem relax_tendsto (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) :
    ∃ sstar, pool sstar = tgt (u - h * sstar) ∧
      ∀ s₀, Tendsto (fun n => (relax pool tgt h u κ)^[n] s₀) atTop (𝓝 sstar) := by
  obtain ⟨sstar, hstar, -⟩ := unified_exists_unique hS hc hd hh hgain u
  refine ⟨sstar, hstar, fun s₀ => ?_⟩
  have hq0 : 0 ≤ 1 - κ * (m - c * h) := by
    have lo := residual_slope hS hd hh u (show (0 : ℝ) ≤ 1 by norm_num)
    have up := hUp 0 1 (by norm_num)
    nlinarith
  have hq1 : 1 - κ * (m - c * h) < 1 := by nlinarith
  have hpow : Tendsto (fun n : ℕ => (1 - κ * (m - c * h)) ^ n * |s₀ - sstar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |s₀ - sstar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hpow
  rw [Real.norm_eq_abs]
  exact relax_rate hS hd hh hUp hκ hκL hstar s₀ n

/-- For `pool s = 2 s`, `tgt y = y`, `h = 1`, `u = 3` the residual is `3 s - 3`, and with `κ = 1/3` one step reaches the
balance `s = 1`. -/
example : relax (fun s => 2 * s) (fun y => y) 1 3 (1 / 3) 7 = 1 := by
  simp only [relax, loopG]; norm_num

end Relaxation

end Cascade.Feedback.ResponseWarrants.Loops
