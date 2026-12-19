import Mathlib

/-!
# Window feasibility for recorded differences with capped omissions (Commission B054)

Self-contained (imports only Mathlib).

Cuts are `0, …, m`; intervals are `1, …, m` (interval `i` runs from cut `i-1` to cut `i`).
Data: bands `L i ≤ s i ≤ U i` at cuts, recorded differences `r i` and caps `cap i` on intervals.
A history is `s, h : ℕ → F` with `L i ≤ s i ≤ U i` (`i ≤ m`), `0 ≤ h i ≤ cap i` and
`r i = s i - s (i-1) + h i` (`1 ≤ i ≤ m`). Values of `s`, `h` outside these ranges are irrelevant.

`R r a b = ∑_{a < i ≤ b} r i`; the cap sum `C a b` is `R cap a b`.

Main results:
* `B054Window.window_feasibility` : a history exists iff `WindowCondition`
  (pointwise `L i ≤ U i` and, for `a < b ≤ m`, `L b - U a ≤ R a b ≤ U b - L a + C a b`),
  assuming `0 ≤ cap i` on intervals.
* `B054Window.least_omitted`, `B054Window.isLeast_omitted` : when a history exists, the least
  total omission `∑ h` is `max 0 (max_{a<b≤m} (R a b + L a - U b))`, and it is attained.
* `B054Window.card_inf_ge`, `B054Window.exists_sharp_intersection` : contributor intersection bound
  and its sharpness.
* Concrete instance in `B054Window.Example`.
-/

namespace B054Window

set_option linter.unusedSectionVars false

open Finset

section Window

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `R r a b = ∑_{a < i ≤ b} r i`. -/
def R (r : ℕ → F) (a b : ℕ) : F := ∑ i ∈ Ioc a b, r i

/-- A history for the data `m, L, U, r, cap`. -/
structure IsHistory (m : ℕ) (L U r cap s h : ℕ → F) : Prop where
  band : ∀ i, i ≤ m → L i ≤ s i ∧ s i ≤ U i
  step : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ h i ∧ h i ≤ cap i ∧ r i = s i - s (i - 1) + h i

/-- The window condition of target (1). -/
def WindowCondition (m : ℕ) (L U r cap : ℕ → F) : Prop :=
  (∀ i, i ≤ m → L i ≤ U i) ∧
  ∀ a b, a < b → b ≤ m → L b - U a ≤ R r a b ∧ R r a b ≤ U b - L a + R cap a b

lemma R_self (r : ℕ → F) (a : ℕ) : R r a a = 0 := by simp [R]

lemma R_add {r : ℕ → F} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    R r a b + R r b c = R r a c := Finset.sum_Ioc_consecutive r hab hbc

lemma R_succ {r : ℕ → F} {a b : ℕ} (hab : a ≤ b) : R r a (b + 1) = R r a b + r (b + 1) :=
  Finset.sum_Ioc_succ_top hab r

lemma R_succ_left {r : ℕ → F} {a b : ℕ} (hab : a < b) : R r a b = r (a + 1) + R r (a + 1) b := by
  rw [← R_add (Nat.le_succ a) hab, R_succ le_rfl, R_self, zero_add]

lemma R_nonneg {r : ℕ → F} {m a b : ℕ} (hr : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ r i) (hb : b ≤ m) :
    0 ≤ R r a b := Finset.sum_nonneg fun i hi => by
  rw [Finset.mem_Ioc] at hi; exact hr i (by omega) (by omega)

lemma R_le {r r' : ℕ → F} {m a b : ℕ} (hr : ∀ i, 1 ≤ i → i ≤ m → r i ≤ r' i) (hb : b ≤ m) :
    R r a b ≤ R r' a b := Finset.sum_le_sum fun i hi => by
  rw [Finset.mem_Ioc] at hi; exact hr i (by omega) (by omega)

lemma telescope (f : ℕ → F) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, (f i - f (i - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ioc_succ_top hn, ih]; simp

variable {m : ℕ} {L U r cap s h : ℕ → F}

lemma IsHistory.diff (H : IsHistory m L U r cap s h) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    s b - s a = R r a b - R h a b := by
  rw [R, R, ← Finset.sum_sub_distrib, ← telescope s hab]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  have := (H.step i (by omega) (by omega)).2.2
  linarith

/-- Necessity in target (1). -/
theorem windowCondition_of_history (H : IsHistory m L U r cap s h) :
    WindowCondition m L U r cap := by
  refine ⟨fun i hi => le_trans (H.band i hi).1 (H.band i hi).2, fun a b hab hb => ?_⟩
  have hd := H.diff hab.le hb
  have h0 : 0 ≤ R h a b := R_nonneg (fun i h1 h2 => (H.step i h1 h2).1) hb
  have hC : R h a b ≤ R cap a b := R_le (fun i h1 h2 => (H.step i h1 h2).2.1) hb
  obtain ⟨ha1, ha2⟩ := H.band a (by omega)
  obtain ⟨hb1, hb2⟩ := H.band b hb
  constructor <;> linarith

/-! ### Sufficiency: backward envelopes and a forward greedy history -/

/-- Lower envelope at cut `j` forced by the future: `max_{j ≤ b ≤ m} (L b - R j b)`. -/
noncomputable def lowEnv (m : ℕ) (L r : ℕ → F) (j : ℕ) : F :=
  if hj : j ≤ m then (Icc j m).sup' ⟨j, Finset.mem_Icc.2 ⟨le_rfl, hj⟩⟩ (fun b => L b - R r j b)
  else 0

/-- Upper envelope at cut `j` forced by the future: `min_{j ≤ b ≤ m} (U b - R j b + C j b)`. -/
noncomputable def upEnv (m : ℕ) (U r cap : ℕ → F) (j : ℕ) : F :=
  if hj : j ≤ m then
    (Icc j m).inf' ⟨j, Finset.mem_Icc.2 ⟨le_rfl, hj⟩⟩ (fun b => U b - R r j b + R cap j b)
  else 0

lemma le_lowEnv {j b : ℕ} (hjb : j ≤ b) (hb : b ≤ m) : L b - R r j b ≤ lowEnv m L r j := by
  rw [lowEnv, dif_pos (hjb.trans hb)]
  exact Finset.le_sup' (fun b => L b - R r j b) (Finset.mem_Icc.2 ⟨hjb, hb⟩)

lemma lowEnv_le {j : ℕ} {x : F} (hj : j ≤ m) (hx : ∀ b, j ≤ b → b ≤ m → L b - R r j b ≤ x) :
    lowEnv m L r j ≤ x := by
  rw [lowEnv, dif_pos hj]
  exact Finset.sup'_le _ _ fun b hb => by rw [Finset.mem_Icc] at hb; exact hx b hb.1 hb.2

lemma upEnv_le {j b : ℕ} (hjb : j ≤ b) (hb : b ≤ m) :
    upEnv m U r cap j ≤ U b - R r j b + R cap j b := by
  rw [upEnv, dif_pos (hjb.trans hb)]
  exact Finset.inf'_le (fun b => U b - R r j b + R cap j b) (Finset.mem_Icc.2 ⟨hjb, hb⟩)

lemma le_upEnv {j : ℕ} {x : F} (hj : j ≤ m)
    (hx : ∀ b, j ≤ b → b ≤ m → x ≤ U b - R r j b + R cap j b) : x ≤ upEnv m U r cap j := by
  rw [upEnv, dif_pos hj]
  exact Finset.le_inf' _ _ fun b hb => by rw [Finset.mem_Icc] at hb; exact hx b hb.1 hb.2

lemma lowEnv_le_upEnv (hW : WindowCondition m L U r cap)
    (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) {j : ℕ} (hj : j ≤ m) :
    lowEnv m L r j ≤ upEnv m U r cap j := by
  apply lowEnv_le hj; intro b hjb hb
  apply le_upEnv hj; intro b' hjb' hb'
  rcases lt_trichotomy b b' with hbb | hbb | hbb
  · have e1 := R_add (r := r) hjb hbb.le
    have e2 := R_add (r := cap) hjb hbb.le
    have c1 := R_nonneg (a := j) (b := b) hcap hb
    have := (hW.2 b b' hbb hb').2
    linarith
  · subst hbb
    have := hW.1 b hb
    have := R_nonneg (a := j) (b := b) hcap hb
    linarith
  · have e1 := R_add (r := r) hjb' hbb.le
    have c1 := R_nonneg (a := j) (b := b') hcap hb'
    have := (hW.2 b' b hbb hb).1
    linarith

/-- Forward greedy positions: start at the lower envelope, then take the least admissible step. -/
noncomputable def fwd (m : ℕ) (L r cap : ℕ → F) : ℕ → F
  | 0 => lowEnv m L r 0
  | i + 1 => max (lowEnv m L r (i + 1)) (fwd m L r cap i + r (i + 1) - cap (i + 1))

lemma fwd_mem (hW : WindowCondition m L U r cap) (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    ∀ i, i ≤ m → lowEnv m L r i ≤ fwd m L r cap i ∧ fwd m L r cap i ≤ upEnv m U r cap i
  | 0, h0 => by
    simp only [fwd]; exact ⟨le_rfl, lowEnv_le_upEnv hW hcap h0⟩
  | i + 1, hi1 => by
    obtain ⟨_, ih2⟩ := fwd_mem hW hcap i (by omega)
    simp only [fwd]
    refine ⟨le_max_left _ _, max_le (lowEnv_le_upEnv hW hcap hi1) ?_⟩
    apply le_upEnv hi1; intro b hb1 hb
    have := upEnv_le (U := U) (r := r) (cap := cap) (show i ≤ b by omega) hb
    have e1 := R_succ_left (r := r) (show i < b by omega)
    have e2 := R_succ_left (r := cap) (show i < b by omega)
    linarith

theorem history_of_windowCondition (hW : WindowCondition m L U r cap)
    (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    IsHistory m L U r cap (fwd m L r cap)
      (fun i => r i - fwd m L r cap i + fwd m L r cap (i - 1)) := by
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := fwd_mem hW hcap i hi
    have a1 := le_lowEnv (L := L) (r := r) (le_refl i) hi
    have a2 := upEnv_le (U := U) (r := r) (cap := cap) (le_refl i) hi
    simp only [R_self] at a1 a2
    constructor <;> linarith
  · intro i h1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, fwd]
    have hlo : lowEnv m L r (k + 1) ≤ fwd m L r cap k + r (k + 1) := by
      apply lowEnv_le (by omega); intro b hb1 hb
      have := le_lowEnv (L := L) (r := r) (show k ≤ b by omega) hb
      have := (fwd_mem hW hcap k (by omega)).1
      have e := R_succ_left (r := r) (show k < b by omega)
      linarith
    have hc := hcap (k + 1) h1 hi
    have hm1 : max (lowEnv m L r (k + 1)) (fwd m L r cap k + r (k + 1) - cap (k + 1)) ≤
        fwd m L r cap k + r (k + 1) := max_le hlo (by linarith)
    have hm2 := le_max_right (lowEnv m L r (k + 1)) (fwd m L r cap k + r (k + 1) - cap (k + 1))
    refine ⟨by linarith, by linarith, by ring⟩

/-- **Target (1): window feasibility.** With nonnegative caps on the intervals, a history exists
iff `L i ≤ U i` at every cut and `L b - U a ≤ R a b ≤ U b - L a + C a b` for all `a < b ≤ m`. -/
theorem window_feasibility (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    (∃ s h : ℕ → F, IsHistory m L U r cap s h) ↔ WindowCondition m L U r cap :=
  ⟨fun ⟨_, _, H⟩ => windowCondition_of_history H,
   fun hW => ⟨_, _, history_of_windowCondition hW hcap⟩⟩

/-! ### Target (2): least total omitted volume -/

/-- Shifted positions `t i = s i - R r 0 i` are nonincreasing along a history. -/
lemma IsHistory.shift_anti (H : IsHistory m L U r cap s h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    s j - R r 0 j ≤ s i - R r 0 i := by
  have hd := H.diff hij hj
  have e := R_add (r := r) (Nat.zero_le i) hij
  have h0 : 0 ≤ R h i j := R_nonneg (fun k h1 h2 => (H.step k h1 h2).1) hj
  linarith

lemma IsHistory.omitted_eq (H : IsHistory m L U r cap s h) :
    R h 0 m = (s 0 - R r 0 0) - (s m - R r 0 m) := by
  have := H.diff (Nat.zero_le m) le_rfl
  rw [R_self]; linarith

lemma IsHistory.pair_le_omitted (H : IsHistory m L U r cap s h) {a b : ℕ} (ha : a ≤ m)
    (hb : b ≤ m) : (L a - R r 0 a) - (U b - R r 0 b) ≤ R h 0 m := by
  rw [H.omitted_eq]
  have h1 := H.shift_anti (Nat.zero_le a) ha
  have h2 := H.shift_anti hb le_rfl
  have h3 := (H.band a ha).1
  have h4 := (H.band b hb).2
  linarith

/-- Lower bounds: every history has `0 ≤ ∑ h` and `R a b + L a - U b ≤ ∑ h` for `a < b ≤ m`. -/
theorem IsHistory.omitted_lower (H : IsHistory m L U r cap s h) :
    0 ≤ R h 0 m ∧ ∀ a b, a < b → b ≤ m → R r a b + L a - U b ≤ R h 0 m := by
  refine ⟨R_nonneg (fun k h1 h2 => (H.step k h1 h2).1) le_rfl, fun a b hab hb => ?_⟩
  have := H.pair_le_omitted (a := a) (b := b) (by omega) hb
  have e := R_add (r := r) (Nat.zero_le a) hab.le
  linarith

lemma clamp_lip {lo hi x y : F} (hxy : x ≤ y) :
    max lo (min hi y) - max lo (min hi x) ≤ y - x := by
  simp only [max_def, min_def]; split_ifs <;> linarith

lemma clamp_mono {lo hi x y : F} (hxy : x ≤ y) : max lo (min hi x) ≤ max lo (min hi y) :=
  max_le_max le_rfl (min_le_min le_rfl hxy)

/-- Global maximum of the shifted lower bands. -/
noncomputable def topLow (m : ℕ) (L r : ℕ → F) : F :=
  (range (m + 1)).sup' ⟨0, by simp⟩ (fun i => L i - R r 0 i)

/-- Global minimum of the shifted upper bands. -/
noncomputable def botUp (m : ℕ) (U r : ℕ → F) : F :=
  (range (m + 1)).inf' ⟨0, by simp⟩ (fun i => U i - R r 0 i)

/-- Attainment: from any history, clamping its shifted positions into `[min M N, M]` gives a
history whose total omission is `M - min M N = max 0 (M - N)`. Caps are only used through the
given history. -/
theorem exists_history_omitted (H : IsHistory m L U r cap s h) :
    ∃ s' h' : ℕ → F, IsHistory m L U r cap s' h' ∧
      R h' 0 m = topLow m L r - min (topLow m L r) (botUp m U r) := by
  set M := topLow m L r with hM
  set N := botUp m U r with hN
  set c : ℕ → F := fun i => max (min M N) (min M (s i - R r 0 i)) with hc
  have hLM : ∀ i, i ≤ m → L i - R r 0 i ≤ M := fun i hi =>
    Finset.le_sup' (fun i => L i - R r 0 i) (by simp; omega)
  have hNU : ∀ i, i ≤ m → N ≤ U i - R r 0 i := fun i hi =>
    Finset.inf'_le (fun i => U i - R r 0 i) (by simp; omega)
  refine ⟨fun i => R r 0 i + c i, fun i => c (i - 1) - c i, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨b1, b2⟩ := H.band i hi
    have k1 : L i - R r 0 i ≤ min M (s i - R r 0 i) := le_min (hLM i hi) (by linarith)
    have k2 : min M (s i - R r 0 i) ≤ c i := le_max_right _ _
    have k3 : c i ≤ U i - R r 0 i :=
      max_le ((min_le_right _ _).trans (hNU i hi)) ((min_le_right _ _).trans (by linarith))
    exact ⟨show L i ≤ R r 0 i + c i by linarith, show R r 0 i + c i ≤ U i by linarith⟩
  · intro i h1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ha := H.shift_anti (Nat.le_succ k) hi
    obtain ⟨g1, g2, g3⟩ := H.step (k + 1) h1 hi
    simp only [Nat.add_sub_cancel] at g3
    have e := R_succ (r := r) (Nat.zero_le k)
    have l1 := clamp_lip (lo := min M N) (hi := M) ha
    have l2 := clamp_mono (lo := min M N) (hi := M) ha
    refine ⟨by simp only [hc]; linarith, by simp only [hc]; linarith, by linarith⟩
  · have tel : R (fun i => c (i - 1) - c i) 0 m =
        ∑ i ∈ Ioc 0 m, ((fun i => -c i) i - (fun i => -c i) (i - 1)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [tel, telescope _ (Nat.zero_le m)]
    have t0 : M ≤ s 0 - R r 0 0 := Finset.sup'_le _ _ fun a ha => by
      simp only [Finset.mem_range] at ha
      have := H.shift_anti (Nat.zero_le a) (by omega)
      have := (H.band a (by omega)).1
      linarith
    have tm : s m - R r 0 m ≤ N := Finset.le_inf' _ _ fun b hb => by
      simp only [Finset.mem_range] at hb
      have := H.shift_anti (show b ≤ m by omega) le_rfl
      have := (H.band b (by omega)).2
      linarith
    have c0 : c 0 = M := by
      simp only [hc, min_eq_left t0]; exact max_eq_right (min_le_left _ _)
    have cm : c m = min M N := by
      simp only [hc]; exact max_eq_left (min_le_min le_rfl tm)
    simp only [c0, cm]; ring

/-- **Target (2): least total omitted volume, attained.** If some history exists, then every
history has `0 ≤ ∑ h` and `R a b + L a - U b ≤ ∑ h` for all `a < b ≤ m`, and some history attains
one of these lower bounds with equality. The caps play no role in the value. -/
theorem least_omitted (hfeas : ∃ s h : ℕ → F, IsHistory m L U r cap s h) :
    (∀ s h : ℕ → F, IsHistory m L U r cap s h →
        0 ≤ R h 0 m ∧ ∀ a b, a < b → b ≤ m → R r a b + L a - U b ≤ R h 0 m) ∧
      ∃ s h : ℕ → F, IsHistory m L U r cap s h ∧
        (R h 0 m = 0 ∨ ∃ a b, a < b ∧ b ≤ m ∧ R h 0 m = R r a b + L a - U b) := by
  refine ⟨fun s h H => H.omitted_lower, ?_⟩
  obtain ⟨s, h, H⟩ := hfeas
  obtain ⟨s', h', H', hv⟩ := exists_history_omitted H
  refine ⟨s', h', H', ?_⟩
  rcases le_or_gt (topLow m L r) (botUp m U r) with hMN | hMN
  · left; rw [hv, min_eq_left hMN, sub_self]
  · right
    obtain ⟨a, ha, hMa⟩ := Finset.exists_mem_eq_sup' (s := range (m + 1)) ⟨0, by simp⟩
      (fun i => L i - R r 0 i)
    obtain ⟨b, hb, hNb⟩ := Finset.exists_mem_eq_inf' (s := range (m + 1)) ⟨0, by simp⟩
      (fun i => U i - R r 0 i)
    simp only [Finset.mem_range] at ha hb
    change topLow m L r = _ at hMa
    change botUp m U r = _ at hNb
    have hab : a < b := by
      rcases lt_or_ge a b with hab | hba
      · exact hab
      exfalso
      have := H.shift_anti hba (by omega)
      have := (H.band a (by omega)).1
      have := (H.band b (by omega)).2
      linarith
    refine ⟨a, b, hab, by omega, ?_⟩
    rw [hv, min_eq_right hMN.le, hMa, hNb]
    have e := R_add (r := r) (Nat.zero_le a) hab.le
    linarith

/-- Index pairs `a < b ≤ m`. -/
def pairSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m + 1)) ×ˢ (range (m + 1))).filter (fun p => p.1 < p.2)

/-- The window bound `max(0, max_{a<b≤m} (R a b + L a - U b))`. It does not involve the caps. -/
noncomputable def omittedBound (m : ℕ) (L U r : ℕ → F) : F :=
  (insert 0 ((pairSet m).image fun p => R r p.1 p.2 + L p.1 - U p.2)).max'
    (Finset.insert_nonempty _ _)

/-- **Target (2), `IsLeast` form.** When feasible, `omittedBound` is the least total omission. -/
theorem isLeast_omitted (hfeas : ∃ s h : ℕ → F, IsHistory m L U r cap s h) :
    IsLeast {x | ∃ s h : ℕ → F, IsHistory m L U r cap s h ∧ x = R h 0 m}
      (omittedBound m L U r) := by
  have lower : ∀ s h : ℕ → F, IsHistory m L U r cap s h → omittedBound m L U r ≤ R h 0 m := by
    intro s h H
    obtain ⟨h0, hp⟩ := H.omitted_lower
    apply Finset.max'_le
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨⟨a, b⟩, hp', rfl⟩
    · exact h0
    · simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      exact hp a b hp'.2 (by omega)
  obtain ⟨-, s, h, H, hv⟩ := least_omitted hfeas
  refine ⟨⟨s, h, H, le_antisymm (lower s h H) ?_⟩, fun x ⟨s, h, H, hx⟩ => hx ▸ lower s h H⟩
  unfold omittedBound
  rcases hv with hv | ⟨a, b, hab, hb, hv⟩
  · rw [hv]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · rw [hv]
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_image]
    exact ⟨(a, b), by simp only [pairSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]; omega, rfl⟩

end Window

/-! ### Boundary cases for target (1) -/

section Boundary

/-- Without `L i ≤ U i` at single cuts the pair condition alone does not suffice:
`m = 1, L0 = 2, U0 = 1, L1 = 0, U1 = 10, r1 = 1, K1 = 10`. -/
theorem pointwise_band_needed :
    let L : ℕ → ℚ := fun i => if i = 0 then 2 else 0
    let U : ℕ → ℚ := fun i => if i = 0 then 1 else 10
    let r : ℕ → ℚ := fun _ => 1
    let cap : ℕ → ℚ := fun _ => 10
    (∀ a b, a < b → b ≤ 1 → L b - U a ≤ R r a b ∧ R r a b ≤ U b - L a + R cap a b) ∧
      ¬ ∃ s h : ℕ → ℚ, IsHistory 1 L U r cap s h := by
  intro L U r cap
  refine ⟨fun a b hab hb => ?_, fun ⟨s, h, H⟩ => ?_⟩
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    simp [L, U, r, cap, R]; norm_num
  · have := H.band 0 (by norm_num)
    simp [L, U] at this
    linarith

/-- Nonnegative caps are needed for sufficiency: `m = 2`, bands `[0,10]`, `r = 0`,
`cap 1 = -1`, `cap 2 = 5` satisfy `WindowCondition` but admit no history. -/
theorem cap_nonneg_needed :
    let L : ℕ → ℚ := fun _ => 0
    let U : ℕ → ℚ := fun _ => 10
    let r : ℕ → ℚ := fun _ => 0
    let cap : ℕ → ℚ := fun i => if i = 1 then -1 else 5
    WindowCondition 2 L U r cap ∧ ¬ ∃ s h : ℕ → ℚ, IsHistory 2 L U r cap s h := by
  intro L U r cap
  refine ⟨⟨fun i _ => by simp [L, U], fun a b hab hb => ?_⟩, fun ⟨s, h, H⟩ => ?_⟩
  · have hC : ∑ i ∈ Ioc a b, (-1 : ℚ) ≤ R cap a b :=
      Finset.sum_le_sum fun i _ => by simp only [cap]; split_ifs <;> norm_num
    rw [Finset.sum_const, nsmul_eq_mul] at hC
    have hcard : ((Ioc a b).card : ℚ) ≤ 2 := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : b - a ≤ 2)
    have hr : R r a b = 0 := by simp [R, r]
    rw [hr]
    simp only [L, U]
    constructor <;> linarith
  · have := H.step 1 le_rfl (by norm_num)
    simp [cap] at this
    linarith [this.1, this.2.1]

end Boundary

/-! ### Target (3): contributor intersection bound -/

section Intersection

/-- For any finite family of subsets of `Fin k` indexed by `s`,
`|⋂_{i∈s} A i| ≥ ∑_{i∈s} |A i| - (|s| - 1) k` (in `ℤ`; for `s = ∅` this reads `k ≤ k`). -/
theorem card_inf_ge {ι : Type*} {k : ℕ} (s : Finset ι) (A : ι → Finset (Fin k)) :
    (∑ i ∈ s, ((A i).card : ℤ)) - ((s.card : ℤ) - 1) * k ≤ (s.inf A).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Finset.inf_insert]
    have h1 := Finset.card_union_add_card_inter (A j) (s.inf A)
    have h2 : (A j ∪ s.inf A).card ≤ k := by
      simpa using Finset.card_le_univ (A j ∪ s.inf A)
    have h1' : ((A j ∪ s.inf A).card : ℤ) + (A j ∩ s.inf A).card =
        (A j).card + (s.inf A).card := by exact_mod_cast h1
    have h2' : ((A j ∪ s.inf A).card : ℤ) ≤ k := by exact_mod_cast h2
    change _ ≤ ((A j ∩ s.inf A).card : ℤ)
    push_cast
    linarith

/-- **Target (3), bound.** `m` sets `A i ⊆ Fin k` with `|A i| ≥ q i` have
`|⋂ A i| ≥ ∑ q i - (m - 1) k`. -/
theorem card_iInter_ge {m k : ℕ} (A : Fin m → Finset (Fin k)) (q : Fin m → ℕ)
    (hq : ∀ i, q i ≤ (A i).card) :
    (∑ i, (q i : ℤ)) - ((m : ℤ) - 1) * k ≤ (Finset.univ.inf A).card := by
  have := card_inf_ge Finset.univ A
  have hs : ∑ i, (q i : ℤ) ≤ ∑ i, ((A i).card : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast hq i
  simp only [Finset.card_univ, Fintype.card_fin] at this
  linarith

/-- One step of sharpness: given `X ⊆ Fin k` and `q ≤ k`, some `A` with `|A| = q` meets `X` in
exactly `max 0 (|X| + q - k)` points. -/
lemma exists_card_inter (k q : ℕ) (hq : q ≤ k) (X : Finset (Fin k)) :
    ∃ A : Finset (Fin k), A.card = q ∧
      ((A ∩ X).card : ℤ) = max 0 ((X.card : ℤ) + q - k) := by
  classical
  have hXc : Xᶜ.card = k - X.card := by simp [Finset.card_compl]
  have hXk : X.card ≤ k := by simpa using X.card_le_univ
  rcases le_or_gt q Xᶜ.card with hle | hle
  · obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨A, hcard, ?_⟩
    have : A ∩ X = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxX
      exact (Finset.mem_compl.1 (hA hx)) hxX
    rw [this, Finset.card_empty, max_eq_left (by omega)]
    simp
  · obtain ⟨Y, hY, hcard⟩ :=
      Finset.exists_subset_card_eq (show q - Xᶜ.card ≤ X.card by omega)
    have hdisj : Disjoint Xᶜ Y :=
      Finset.disjoint_left.2 fun x hx hy => Finset.mem_compl.1 hx (hY hy)
    refine ⟨Xᶜ ∪ Y, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj]; omega
    · have : (Xᶜ ∪ Y) ∩ X = Y := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact absurd hx h
          · exact h
        · intro h; exact ⟨Or.inr h, hY h⟩
      rw [this, hcard, max_eq_right (by omega)]
      omega

/-- **Target (3), sharpness (ℕ-indexed form).** For `q i ≤ k` (`i < m`) there are sets
`A 0, …, A (m-1) ⊆ Fin k` with `|A i| = q i` and `|⋂ A i| = max 0 (∑ q i - (m-1) k)`. -/
theorem exists_sharp_range (k : ℕ) (q : ℕ → ℕ) : ∀ m : ℕ, (∀ i < m, q i ≤ k) →
    ∃ A : ℕ → Finset (Fin k), (∀ i < m, (A i).card = q i) ∧
      (((range m).inf A).card : ℤ) =
        max 0 ((∑ i ∈ range m, (q i : ℤ)) - ((m : ℤ) - 1) * k)
  | 0, _ => ⟨fun _ => ∅, by simp, by simp⟩
  | m + 1, hq => by
    classical
    obtain ⟨A, hA, hcard⟩ := exists_sharp_range k q m (fun i hi => hq i (by omega))
    obtain ⟨B, hB, hBc⟩ := exists_card_inter k (q m) (hq m (by omega)) ((range m).inf A)
    refine ⟨Function.update A m B, ?_, ?_⟩
    · intro i hi
      rcases (show i < m ∨ i = m by omega) with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hA i h
      · rw [Function.update_self]; exact hB
    · rw [Finset.range_add_one, Finset.inf_insert]
      have e : (range m).inf (Function.update A m B) = (range m).inf A :=
        Finset.inf_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi; rw [Function.update_of_ne hi.ne]
      rw [e, Function.update_self]
      change ((B ∩ (range m).inf A).card : ℤ) = _
      rw [hBc, hcard, Finset.sum_insert Finset.notMem_range_self]
      have hqk : (q m : ℤ) ≤ k := by exact_mod_cast hq m (by omega)
      have e : ((m + 1 : ℕ) : ℤ) - 1 = m := by push_cast; ring
      have e2 : ∀ S : ℤ, S - ((m : ℤ) - 1) * k = S - m * k + k := fun S => by ring
      rw [e, e2]
      generalize (∑ i ∈ range m, (q i : ℤ)) = S
      generalize ((m : ℤ) * k) = P
      rcases le_total 0 (S - P + k) with h | h
      · rw [max_eq_right h]; congr 1; ring
      · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]

lemma univ_inf_fin {α : Type*} [Lattice α] [OrderTop α] (m : ℕ) (f : ℕ → α) :
    (Finset.univ : Finset (Fin m)).inf (fun i => f i) = (range m).inf f := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.inf_map]
  rfl

/-- **Target (3), sharpness (`Fin m`-indexed form).** -/
theorem exists_sharp_intersection {m k : ℕ} (q : Fin m → ℕ) (hq : ∀ i, q i ≤ k) :
    ∃ A : Fin m → Finset (Fin k), (∀ i, (A i).card = q i) ∧
      ((Finset.univ.inf A).card : ℤ) = max 0 ((∑ i, (q i : ℤ)) - ((m : ℤ) - 1) * k) := by
  classical
  let q' : ℕ → ℕ := fun i => if h : i < m then q ⟨i, h⟩ else 0
  obtain ⟨A, hA, hcard⟩ := exists_sharp_range k q' m fun i hi => by
    simp only [q', dif_pos hi]; exact hq _
  refine ⟨fun i => A i, fun i => by rw [hA i i.2]; simp [q'], ?_⟩
  rw [univ_inf_fin m A, hcard]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i => (q' i : ℤ)) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [q']

end Intersection

/-! ### Target (4): the concrete instance -/

namespace Example

/-- `r = (-1, 2, 2, -3)` on intervals 1..4. -/
def r : ℕ → ℚ := fun i =>
  if i = 1 then -1 else if i = 2 then 2 else if i = 3 then 2 else if i = 4 then -3 else 0

/-- Caps `K i = 10`. -/
def cap : ℕ → ℚ := fun _ => 10

/-- Variant (a): `s 0 = 1` fixed (`L 0 = U 0 = 1`), bands `[0,3]` at cuts 1..4. -/
def La : ℕ → ℚ := fun i => if i = 0 then 1 else 0
def Ua : ℕ → ℚ := fun i => if i = 0 then 1 else 3

/-- Variant (b): bands `[0,3]` at every cut 0..4. -/
def Lb : ℕ → ℚ := fun _ => 0
def Ub : ℕ → ℚ := fun _ => 3

lemma R_h_04 (h : ℕ → ℚ) : R h 0 4 = h 1 + h 2 + h 3 + h 4 := by
  simp only [R, Finset.sum_Ioc_succ_top (show 0 ≤ 3 by norm_num),
    Finset.sum_Ioc_succ_top (show 0 ≤ 2 by norm_num),
    Finset.sum_Ioc_succ_top (show 0 ≤ 1 by norm_num),
    Finset.sum_Ioc_succ_top (show 0 ≤ 0 by norm_num), Finset.Ioc_self, Finset.sum_empty]
  ring

/-- **Target (4a).** With `s 0 = 1`: every history has total omission `1` and `s 4 = 0`. -/
theorem fixed_start {s h : ℕ → ℚ} (H : IsHistory 4 La Ua r cap s h) :
    R h 0 4 = 1 ∧ s 4 = 0 := by
  have b0 := H.band 0 (by norm_num)
  have b1 := H.band 1 (by norm_num)
  have b3 := H.band 3 (by norm_num)
  have b4 := H.band 4 (by norm_num)
  have t1 := H.step 1 (by norm_num) (by norm_num)
  have t2 := H.step 2 (by norm_num) (by norm_num)
  have t3 := H.step 3 (by norm_num) (by norm_num)
  have t4 := H.step 4 (by norm_num) (by norm_num)
  simp only [La, Ua, r, cap] at b0 b1 b3 b4 t1 t2 t3 t4
  norm_num at b0 b1 b3 b4 t1 t2 t3 t4
  rw [R_h_04]
  obtain ⟨b00, b01⟩ := b0
  obtain ⟨b10, b11⟩ := b1
  obtain ⟨b30, b31⟩ := b3
  obtain ⟨b40, b41⟩ := b4
  obtain ⟨t10, t11, t12⟩ := t1
  obtain ⟨t20, t21, t22⟩ := t2
  obtain ⟨t30, t31, t32⟩ := t3
  obtain ⟨t40, t41, t42⟩ := t4
  constructor <;> linarith

/-- **Target (4b).** With `s 0` free in `[0,3]`: every history has `s 3 = 3`, `s 4 = 0`,
`h 4 = 0`. -/
theorem free_start {s h : ℕ → ℚ} (H : IsHistory 4 Lb Ub r cap s h) :
    s 3 = 3 ∧ s 4 = 0 ∧ h 4 = 0 := by
  have b0 := H.band 0 (by norm_num)
  have b1 := H.band 1 (by norm_num)
  have b3 := H.band 3 (by norm_num)
  have b4 := H.band 4 (by norm_num)
  have t1 := H.step 1 (by norm_num) (by norm_num)
  have t2 := H.step 2 (by norm_num) (by norm_num)
  have t3 := H.step 3 (by norm_num) (by norm_num)
  have t4 := H.step 4 (by norm_num) (by norm_num)
  simp only [Lb, Ub, r, cap] at b0 b1 b3 b4 t1 t2 t3 t4
  norm_num at b0 b1 b3 b4 t1 t2 t3 t4
  obtain ⟨b00, b01⟩ := b0
  obtain ⟨b10, b11⟩ := b1
  obtain ⟨b30, b31⟩ := b3
  obtain ⟨b40, b41⟩ := b4
  obtain ⟨t10, t11, t12⟩ := t1
  obtain ⟨t20, t21, t22⟩ := t2
  obtain ⟨t30, t31, t32⟩ := t3
  obtain ⟨t40, t41, t42⟩ := t4
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The witness history `s = (1,0,2,3,0)`, `h = (·,0,0,1,0)`. -/
def sw : ℕ → ℚ := fun i => if i = 0 then 1 else if i = 2 then 2 else if i = 3 then 3 else 0
def hw : ℕ → ℚ := fun i => if i = 3 then 1 else 0

/-- Both variants are feasible (the theorems above are not vacuous). -/
theorem witness_a : IsHistory 4 La Ua r cap sw hw := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [La, Ua, sw]
  · intro i h1 hi
    interval_cases i <;> norm_num [r, cap, sw, hw]

theorem witness_b : IsHistory 4 Lb Ub r cap sw hw := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [Lb, Ub, sw]
  · intro i h1 hi
    interval_cases i <;> norm_num [r, cap, sw, hw]

/-- Cross-check with target (2): in variant (a) the window bound is attained at value 1. -/
theorem omittedBound_a : omittedBound 4 La Ua r = 1 := by
  have hL := (isLeast_omitted (⟨sw, hw, witness_a⟩ :
    ∃ s h : ℕ → ℚ, IsHistory 4 La Ua r cap s h))
  obtain ⟨s, h, H, hx⟩ := hL.1
  rw [hx]; exact (fixed_start H).1

end Example

end B054Window
