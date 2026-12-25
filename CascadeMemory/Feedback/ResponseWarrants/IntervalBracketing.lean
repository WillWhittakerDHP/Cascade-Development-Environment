import CascadeMemory.Feedback.ResponseWarrants.Loops

/-!
# Bracketing balances on an invariant interval

A map that is monotone on an interval `[a, b]` and sends it into itself has a least and a greatest fixed point there
(`exists_extreme_fixedPoints_Icc`).  If the map is also continuous on `[a, b]`, its iterates from `a` and `b` tend to
the two extremes (`tendsto_iterate_least`, `tendsto_iterate_greatest`).  For an antitone map the extremes of its square
bracket its fixed points (`antitone_square_extremes`).

For the scalar loop `s ↦ p⁻¹ (t (u - h s))`, with `p` an increasing bijection of `ℝ` and `h > 0`, the map is
monotone exactly when `t` is antitone, and antitone exactly when `t` is monotone.  Three examples with `p = id`,
`h = 1`, `u = 0`:

* `bracketed_not_certified`: the map is monotone, keeps `[0, 1]` and has one balance, although no slope bounds `m` of
  `p` and `c` of `t` satisfy the net-slope certificate `c h < m`.
* `certified_square_extremes_differ`: for the monotone `t y = 1 + y` the certificate holds with `c = 0`, and the
  extremes of the square on `[0, 1]` are `0` and `1`.
* `residual_signs_not_band`: for `t y = min 1 (max (-1) (-3 y))` the map is monotone and keeps `[-1, 1]`, and the
  residual vanishes at `0`, yet the balances `-1`, `0`, `1` do not all lie in `[0, 0]`.

On `EReal` the map `s ↦ s + 1` has the fixed points `⊥` and `⊤` only (`fixedPoints_add_one_ereal`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.ResponseWarrants

open Function Filter Topology Set Feedback.Balance

section Lattice

variable {α : Type*} {Φ : α → α} {a b lo hi : α}

theorem exists_extreme_fixedPoints_Icc [ConditionallyCompleteLattice α] (hab : a ≤ b)
    (hΦ : MonotoneOn Φ (Icc a b)) (hm : MapsTo Φ (Icc a b) (Icc a b)) :
    ∃ lo hi, IsLeast (Icc a b ∩ fixedPoints Φ) lo ∧ IsGreatest (Icc a b ∩ fixedPoints Φ) hi := by
  have : Fact (a ≤ b) := ⟨hab⟩
  let Ψ : Icc a b →o Icc a b := ⟨hm.restrict, fun x y h => hΦ x.2 y.2 h⟩
  exact ⟨Ψ.lfp, Ψ.gfp,
    ⟨⟨Ψ.lfp.2, congrArg Subtype.val Ψ.map_lfp⟩, fun x hx =>
      Ψ.lfp_le_fixed (a := ⟨x, hx.1⟩) (Subtype.ext hx.2)⟩,
    ⟨⟨Ψ.gfp.2, congrArg Subtype.val Ψ.map_gfp⟩, fun x hx =>
      Ψ.le_gfp (a := ⟨x, hx.1⟩) (le_of_eq (Subtype.ext hx.2.symm))⟩⟩

theorem tendsto_iterate_least [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    (hΦ : MonotoneOn Φ (Icc a b)) (hm : MapsTo Φ (Icc a b) (Icc a b)) (hc : ContinuousOn Φ (Icc a b))
    (hlo : IsLeast (Icc a b ∩ fixedPoints Φ) lo) :
    Monotone (fun n => Φ^[n] a) ∧ (∀ n, Φ^[n] a ≤ lo) ∧ Tendsto (fun n => Φ^[n] a) atTop (𝓝 lo) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hlo.1.1.1.trans hlo.1.1.2⟩
  have hmem n : Φ^[n] a ∈ Icc a b := hm.iterate n ha
  have hmono : Monotone fun n => Φ^[n] a := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact (hm ha).1
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply' Φ (n + 1)]; exact hΦ (hmem _) (hmem _) ih
  have hle n : Φ^[n] a ≤ lo := by
    induction n with
    | zero => exact hlo.1.1.1
    | succ n ih => rw [iterate_succ_apply', ← hlo.1.2.eq]; exact hΦ (hmem n) hlo.1.1 ih
  have hl := tendsto_atTop_ciSup hmono ⟨lo, forall_mem_range.2 hle⟩
  have hx : (⨆ n, Φ^[n] a) ∈ Icc a b := isClosed_Icc.mem_of_tendsto hl (.of_forall hmem)
  have hfix : Φ (⨆ n, Φ^[n] a) = ⨆ n, Φ^[n] a := by
    refine tendsto_nhds_unique ?_ (hl.comp (tendsto_add_atTop_nat 1))
    simpa only [comp_def, iterate_succ_apply'] using
      (hc _ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall hmem⟩)
  exact ⟨hmono, hle, (hlo.2 ⟨hx, hfix⟩).antisymm (le_of_tendsto' hl hle) ▸ hl⟩

theorem tendsto_iterate_greatest [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (hΦ : MonotoneOn Φ (Icc a b)) (hm : MapsTo Φ (Icc a b) (Icc a b))
    (hc : ContinuousOn Φ (Icc a b)) (hhi : IsGreatest (Icc a b ∩ fixedPoints Φ) hi) :
    Antitone (fun n => Φ^[n] b) ∧ (∀ n, hi ≤ Φ^[n] b) ∧ Tendsto (fun n => Φ^[n] b) atTop (𝓝 hi) := by
  have e : Icc (OrderDual.toDual b) (OrderDual.toDual a) = Icc a b := Icc_toDual
  exact tendsto_iterate_least (α := αᵒᵈ) (Φ := Φ) (a := b) (b := a) (lo := hi)
    (e ▸ fun x hx y hy h => hΦ hy hx h) (e ▸ hm) (e ▸ hc) (e ▸ hhi)

theorem antitone_square_extremes [PartialOrder α] {S : Set α} (hΦ : AntitoneOn Φ S) (hm : MapsTo Φ S S)
    (hlo : IsLeast (S ∩ fixedPoints (Φ ∘ Φ)) lo) (hhi : IsGreatest (S ∩ fixedPoints (Φ ∘ Φ)) hi) :
    S ∩ fixedPoints Φ ⊆ Icc lo hi ∧ Φ lo = hi ∧ Φ hi = lo := by
  have mem {x} (hx : x ∈ S ∩ fixedPoints (Φ ∘ Φ)) : Φ x ∈ S ∩ fixedPoints (Φ ∘ Φ) :=
    ⟨hm hx.1, congrArg Φ hx.2⟩
  have key : Φ lo = hi := le_antisymm (hhi.2 (mem hlo.1))
    ((hhi.1.2 : Φ (Φ hi) = hi) ▸ hΦ hlo.1.1 (hm hhi.1.1) (hlo.2 (mem hhi.1)))
  refine ⟨fun x hx => ?_, key, key ▸ hlo.1.2⟩
  have hx' : x ∈ S ∩ fixedPoints (Φ ∘ Φ) := ⟨hx.1, (congrArg Φ hx.2).trans hx.2⟩
  exact ⟨hlo.2 hx', hhi.2 hx'⟩

end Lattice

section Loop

variable {t : ℝ → ℝ} {h : ℝ}

theorem monotone_loopMap_iff (p : ℝ ≃o ℝ) (hh : 0 < h) (u : ℝ) :
    Monotone (fun s => p.symm (t (u - h * s))) ↔ Antitone t := by
  refine ⟨fun H x y hxy => ?_, fun H x y hxy => p.symm.monotone (H (by gcongr))⟩
  have := H (show (u - y) / h ≤ (u - x) / h by gcongr)
  simpa [mul_div_cancel₀ _ hh.ne'] using this

theorem antitone_loopMap_iff (p : ℝ ≃o ℝ) (hh : 0 < h) (u : ℝ) :
    Antitone (fun s => p.symm (t (u - h * s))) ↔ Monotone t := by
  refine ⟨fun H x y hxy => ?_, fun H x y hxy => p.symm.monotone (H (by gcongr))⟩
  have := H (show (u - y) / h ≤ (u - x) / h by gcongr)
  simpa [mul_div_cancel₀ _ hh.ne'] using this

theorem certified_square_extremes_differ :
    let Φ : ℝ → ℝ := fun s => 1 + (0 - 1 * s)
    DownSlope (fun y => 1 + y) 0 ∧ (∃! s, s = Φ s) ∧ ¬ Monotone Φ ∧
      IsLeast (Icc 0 1 ∩ fixedPoints (Φ ∘ Φ)) 0 ∧ IsGreatest (Icc 0 1 ∩ fixedPoints (Φ ∘ Φ)) 1 := by
  intro Φ
  have hfix s : s ∈ fixedPoints (Φ ∘ Φ) := by simp [Φ, mem_fixedPoints, IsFixedPt]
  refine ⟨downSlope_of_monotone fun _ _ h => by simpa, ⟨1 / 2, by norm_num [Φ], fun s hs => ?_⟩,
    fun H => ?_, ⟨⟨by simp, hfix 0⟩, fun x hx => hx.1.1⟩, ⟨⟨by simp, hfix 1⟩, fun x hx => hx.1.2⟩⟩
  · simp only [Φ] at hs; linarith
  · have := H (zero_le_one (α := ℝ)); norm_num [Φ] at this

theorem bracketed_not_certified :
    ∃ t : ℝ → ℝ, Continuous t ∧ Monotone (fun s => t (0 - 1 * s)) ∧
      MapsTo (fun s => t (0 - 1 * s)) (Icc 0 1) (Icc 0 1) ∧ (∃! s, s = t (0 - 1 * s)) ∧
      ∀ m c, SlopeAgg id m → DownSlope t c → ¬ c * 1 < m := by
  refine ⟨fun y => min (1 / 2) (max 0 (-2 * y - 1)), by fun_prop, fun x y hxy => ?_, fun s _ => ?_,
    ⟨0, by norm_num, fun s hs => ?_⟩, fun m c hm hc => ?_⟩
  · dsimp only; gcongr min _ (max _ ?_); linarith
  · exact ⟨le_min (by norm_num) (le_max_left _ _), (min_le_left _ _).trans (by norm_num)⟩
  · dsimp only at hs
    rcases min_cases (1 / 2 : ℝ) (max 0 (-2 * (0 - 1 * s) - 1)) with h | h <;>
      rcases max_cases (0 : ℝ) (-2 * (0 - 1 * s) - 1) with h' | h' <;> linarith
  · have h1 := hm.slope 0 1 zero_le_one
    have h2 := hc (-1 / 2) (-3 / 4) (by norm_num)
    norm_num at h1 h2
    linarith

theorem residual_signs_not_band :
    let t : ℝ → ℝ := fun y => min 1 (max (-1) (-3 * y))
    let Φ : ℝ → ℝ := fun s => t (0 - 1 * s)
    Monotone Φ ∧ MapsTo Φ (Icc (-1) 1) (Icc (-1) 1) ∧ fixedPoints Φ = {-1, 0, 1} ∧
      loopG id t 1 0 0 = 0 ∧ ¬ Necessarily (Loops.loopR id t 1) id (fun v => 0 ≤ v ∧ v ≤ 0) 0 := by
  intro t Φ
  refine ⟨fun x y hxy => ?_, fun s _ => ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩, ?_,
    by norm_num [loopG, t], fun H => ?_⟩
  · dsimp only [Φ, t]; gcongr min _ (max _ ?_); linarith
  · ext s
    simp only [mem_fixedPoints, IsFixedPt, mem_insert_iff, mem_singleton_iff, Φ, t]
    refine ⟨fun hs => ?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
    rcases min_cases (1 : ℝ) (max (-1) (-3 * (0 - 1 * s))) with h | h <;>
      rcases max_cases (-1 : ℝ) (-3 * (0 - 1 * s)) with h' | h'
    · exact .inr (.inr (by linarith))
    · exact .inr (.inr (by linarith))
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
  · have := (H 1 ((Loops.loopR_iff 0 1).2 (by norm_num [loopG, t]))).2
    norm_num at this

end Loop

theorem fixedPoints_add_one_ereal : fixedPoints (fun s : EReal => s + 1) = {⊥, ⊤} := by
  ext s
  induction s with
  | bot => simp [IsFixedPt]
  | top => simp [IsFixedPt, EReal.top_add_coe 1, ← EReal.coe_one]
  | coe x =>
    have h : (x : EReal) + 1 ≠ x := fun h => by
      have : x + 1 = x := by exact_mod_cast h
      linarith
    simp [IsFixedPt, h]

end Cascade.Feedback.ResponseWarrants
