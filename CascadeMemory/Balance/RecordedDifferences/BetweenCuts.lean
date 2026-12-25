import Mathlib

/-!
# A store between two cuts

Time runs from `0` to `1` between two consecutive cuts, `G t` is the recorded net inflow up to `t`, continuous with
`G 0 = 0`, and `r = G 1`. The store has capacity `C`. Levels `a` and `b` at the cuts with `b ≤ a + r` are consistent
there, the omitted outflow being `a + r - b`. They are joined by a continuous history within capacity, the omitted
outflow being timed freely, iff `G` never falls by more than `C`, `0 ≤ a + G t`, and `b - r + G t ≤ C`
(`exists_outflow_iff`).

If some levels are consistent at the cuts, all that are can be joined exactly when `G` stays between `0` and `r` and
never falls by more than `C` (`forall_exists_outflow_iff`).
-/

set_option autoImplicit false

open Set

namespace Cascade.Balance.RecordedDifferences

variable {C r a b : ℝ} {G : ℝ → ℝ}

/-- `H` is an omitted outflow, cumulated from the first cut, that takes the store continuously from `a` to `b` within
capacity `C`, the recorded net inflow being `G`. -/
structure Joins (C : ℝ) (G : ℝ → ℝ) (a b : ℝ) (H : ℝ → ℝ) : Prop where
  continuous : Continuous H
  mono : MonotoneOn H (Icc 0 1)
  start : H 0 = 0
  stop : a + G 1 - H 1 = b
  mem : ∀ t ∈ Icc (0 : ℝ) 1, a + G t - H t ∈ Icc 0 C

theorem exists_antitone_between {l u : ℝ → ℝ} (hl : Continuous l) (hu : Continuous u)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → l y ≤ u x) :
    ∃ T : ℝ → ℝ, Continuous T ∧ AntitoneOn T (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, l t ≤ T t ∧ T t ≤ u t) ∧
      T 0 = u 0 ∧ T 1 = l 1 := by
  -- the least and the greatest antitone function between `l` and `u`
  set A : ℝ → ℝ := fun t => sSup ((fun v => l (max t v)) '' Icc 0 1)
  set B : ℝ → ℝ := fun t => sInf ((fun v => u (min t v)) '' Icc 0 1)
  have cA : Continuous A := isCompact_Icc.continuous_sSup (by fun_prop)
  have cB : Continuous B := isCompact_Icc.continuous_sInf (by fun_prop)
  have ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  have leA : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, l (max t v) ≤ A t := fun t v hv =>
    le_csSup (isCompact_Icc.bddAbove_image (by fun_prop)) ⟨v, hv, rfl⟩
  have Ble : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, B t ≤ u (min t v) := fun t v hv =>
    csInf_le (isCompact_Icc.bddBelow_image (by fun_prop)) ⟨v, hv, rfl⟩
  have Ale : ∀ t x, (∀ v ∈ Icc (0 : ℝ) 1, l (max t v) ≤ x) → A t ≤ x := fun t x hx =>
    csSup_le (ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hx v hv)
  have leB : ∀ t x, (∀ v ∈ Icc (0 : ℝ) 1, x ≤ u (min t v)) → x ≤ B t := fun t x hx =>
    le_csInf (ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hx v hv)
  have AB : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ B t := fun t ht => Ale t _ fun v hv => leB t _ fun w hw =>
    h _ _ (le_min ht.1 hw.1) ((min_le_left _ _).trans (le_max_left _ _)) (max_le ht.2 hv.2)
  have mA : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → A y ≤ A x := fun x hx y hy hxy =>
    Ale _ _ fun v hv => by
      simpa [hxy.trans (le_max_left y v)] using leA x (max y v) ⟨hy.1.trans (le_max_left _ _), max_le hy.2 hv.2⟩
  have mB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → B y ≤ B x := fun x hx y hy hxy =>
    leB _ _ fun v hv => by
      simpa [(min_le_left x v).trans hxy] using Ble y (min x v) ⟨le_min hx.1 hv.1, (min_le_left _ _).trans hx.2⟩
  refine ⟨fun t => (1 - t) * B t + t * A t, by fun_prop, fun x hx y hy hxy => ?_, fun t ht => ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (mB x hx y hy hxy) (sub_nonneg.2 hy.2)
    have := mul_le_mul_of_nonneg_left (mA x hx y hy hxy) hy.1
    have := mul_le_mul_of_nonneg_left (AB x hx) (sub_nonneg.2 hxy)
    dsimp only
    linarith
  · have h1 : l t ≤ A t := by simpa using leA t t ht
    have h2 : B t ≤ u t := by simpa using Ble t t ht
    have := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (AB t ht))
    have := mul_nonneg ht.1 (sub_nonneg.2 (AB t ht))
    constructor <;> linarith
  · have : B 0 = u 0 := le_antisymm (by simpa using Ble 0 0 (by simp)) (leB _ _ fun v hv => by simp [hv.1])
    simp [this]
  · have : A 1 = l 1 := le_antisymm (Ale _ _ fun v hv => by simp [hv.2]) (by simpa using leA 1 1 (by simp))
    simp [this]

theorem exists_outflow_iff (hG : Continuous G) (h0 : G 0 = 0) (h1 : G 1 = r) (ha : a ∈ Icc 0 C) (hb : b ∈ Icc 0 C)
    (hab : b ≤ a + r) : (∃ H, Joins C G a b H) ↔
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → G x - G y ≤ C) ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a + G t ∧ b - r + G t ≤ C := by
  constructor
  · rintro ⟨H, J⟩
    have e := J.stop
    refine ⟨fun x y hx hxy hy => ?_, fun t ht => ?_⟩
    · have := J.mono ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
      linarith [(J.mem x ⟨hx, hxy.trans hy⟩).2, (J.mem y ⟨hx.trans hxy, hy⟩).1]
    · have := J.mono (by simp) ht ht.1
      have := J.mono ht (by simp) ht.2
      have := J.start
      constructor <;> linarith [(J.mem t ht).1, (J.mem t ht).2]
  · rintro ⟨hd, hr⟩
    obtain ⟨T, cT, mT, bT, T0, T1⟩ := exists_antitone_between (l := fun t => max (b - r) (-G t))
      (u := fun t => min a (C - G t)) (by fun_prop) (by fun_prop) fun x y hx hxy hy =>
        max_le (le_min (by linarith) (by linarith [(hr x ⟨hx, hxy.trans hy⟩).2]))
          (le_min (by linarith [(hr y ⟨hx.trans hxy, hy⟩).1]) (by linarith [hd x y hx hxy hy]))
    have T0' : T 0 = a := by rw [T0, h0, min_eq_left (by linarith [ha.2])]
    have T1' : T 1 = b - r := by rw [T1, h1, max_eq_left (by linarith [hb.1])]
    refine ⟨fun t => a - T t, by fun_prop, fun x hx y hy hxy => by linarith [mT hx hy hxy], by simp [T0'],
      by simp only [T1', h1]; ring, fun t ht => ?_⟩
    have := (le_max_right _ _).trans (bT t ht).1
    have := (bT t ht).2.trans (min_le_right _ _)
    constructor <;> linarith

theorem forall_exists_outflow_iff (hG : Continuous G) (h0 : G 0 = 0) (h1 : G 1 = r)
    (hfeas : ∃ a ∈ Icc 0 C, ∃ b ∈ Icc 0 C, b ≤ a + r) :
    (∀ a ∈ Icc 0 C, ∀ b ∈ Icc 0 C, b ≤ a + r → ∃ H, Joins C G a b H) ↔
      (∀ t ∈ Icc (0 : ℝ) 1, min 0 r ≤ G t ∧ G t ≤ max 0 r) ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → G x - G y ≤ C := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hr⟩ := hfeas
  have hC : 0 ≤ C := ha₀.1.trans ha₀.2
  constructor
  · intro h
    have key := fun a ha b hb hab => (exists_outflow_iff hG h0 h1 ha hb hab).1 (h a ha b hb hab)
    refine ⟨fun t ht => ?_, (key a₀ ha₀ b₀ hb₀ hr).1⟩
    rcases le_total 0 r with h' | h'
    · have k1 := (key 0 ⟨le_rfl, hC⟩ 0 ⟨le_rfl, hC⟩ (by linarith)).2 t ht
      have k2 := (key C ⟨hC, le_rfl⟩ C ⟨hC, le_rfl⟩ (by linarith)).2 t ht
      rw [min_eq_left h', max_eq_right h']
      constructor <;> linarith
    · have k1 := (key (-r) ⟨by linarith, by linarith [ha₀.2, hb₀.1]⟩ 0 ⟨le_rfl, hC⟩ (by linarith)).2 t ht
      have k2 := (key C ⟨hC, le_rfl⟩ (C + r) ⟨by linarith [ha₀.2, hb₀.1], by linarith⟩ le_rfl).2 t ht
      rw [min_eq_right h', max_eq_left h']
      constructor <;> linarith
  · rintro ⟨hb, hd⟩ a ha b hb' hab
    refine (exists_outflow_iff hG h0 h1 ha hb' hab).2 ⟨hd, fun t ht => ?_⟩
    obtain ⟨p, q⟩ := hb t ht
    rcases le_total 0 r with h' | h'
    · rw [min_eq_left h'] at p; rw [max_eq_right h'] at q
      constructor <;> linarith [ha.1, hb'.2]
    · rw [min_eq_right h'] at p; rw [max_eq_left h'] at q
      constructor <;> linarith [ha.2, hb'.1]

end Cascade.Balance.RecordedDifferences
