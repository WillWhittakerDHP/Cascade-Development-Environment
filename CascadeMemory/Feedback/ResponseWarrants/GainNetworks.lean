import CascadeMemory.Feedback.ResponseWarrants.Basic

/-!
# Networks of members with bounded gains

Finitely many real-valued members each read the outputs of the others, member `i` moving by at most `G i j`
per unit change of output `j` (`0` where there is no interface); a whole response is a joint fixed point.
For a nonnegative gain matrix `G`, every such network has a response exactly when some positive `v` satisfies
`G v < v` in each coordinate, and then the response is unique and updating all members together converges to
it from every start (`forall_gainBounded_exists_iff`, `GainBounded.exists_tendsto`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.ResponseWarrants

open Function Filter Topology

variable {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}

/-- Output `i` of the members `f` moves by at most `∑ j, G i j * |x j - y j|`. -/
def GainBounded (G : Matrix ι ι ℝ) (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ x y i, |f x i - f y i| ≤ ∑ j, G i j * |x j - y j|

theorem GainBounded.exists_tendsto (hf : GainBounded G f) (hG : ∀ i j, 0 ≤ G i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hGv : ∀ i, G.mulVec v i < v i) :
    ∃ xs, fixedPoints f = {xs} ∧ ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 xs) := by
  have h0 i : 0 ≤ G.mulVec v i / v i :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hG i j) (hv j).le) (hv i).le
  -- in the coordinates `x / v` the network is a contraction for the supremum norm
  let g : (ι → ℝ) → ι → ℝ := fun z => f (v * z) / v
  let c : NNReal := Finset.univ.sup fun i => ⟨_, h0 i⟩
  have hc : c < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => (div_lt_one (hv i)).2 (hGv i)
  have hg : ContractingWith c g := ⟨hc, .of_dist_le_mul fun z w =>
    (dist_pi_le_iff (by positivity)).2 fun i => by
      have h1 : ∑ j, G i j * |(v * z) j - (v * w) j| ≤ G.mulVec v i * dist z w := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Pi.mul_apply, Pi.mul_apply, ← mul_sub, abs_mul, abs_of_pos (hv j), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist z w j) (mul_nonneg (hG i j) (hv j).le)
      have h2 : G.mulVec v i / v i ≤ c := Finset.le_sup (f := fun i => (⟨_, h0 i⟩ : NNReal)) (Finset.mem_univ i)
      calc dist (g z i) (g w i) = |f (v * z) i - f (v * w) i| / v i := by
            simp [g, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hv i)]
        _ ≤ G.mulVec v i * dist z w / v i := by gcongr; exacts [(hv i).le, (hf _ _ i).trans h1]
        _ = G.mulVec v i / v i * dist z w := by ring
        _ ≤ c * dist z w := by gcongr⟩
  have hsc : Semiconj (v * ·) g f := fun z => by ext i; simp [g, mul_div_cancel₀ _ (hv i).ne']
  have lim x : Tendsto (fun n => f^[n] x) atTop (𝓝 (v * hg.fixedPoint g)) := by
    have hx : v * (x / v) = x := by ext i; simp [mul_div_cancel₀ _ (hv i).ne']
    refine ((hg.tendsto_iterate_fixedPoint (x / v)).const_mul v).congr fun n => ?_
    rw [← hx]; simpa [hx] using hsc.iterate_right n (x / v)
  refine ⟨_, Set.ext fun x => ⟨fun hx => ?_, ?_⟩, lim⟩
  · exact tendsto_nhds_unique (by simp [iterate_fixed hx]) (lim x)
  · rintro rfl; exact (hsc _).symm.trans (congrArg (v * ·) hg.fixedPoint_isFixedPt)

theorem forall_gainBounded_exists_iff (hG : ∀ i j, 0 ≤ G i j) :
    (∀ f, GainBounded G f → ∃ x, f x = x) ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, G.mulVec v i < v i := by
  refine ⟨fun H => ?_, fun ⟨v, hv, hGv⟩ f hf => ?_⟩
  · obtain ⟨x, hx⟩ := H (fun x => G.mulVec |x| + 1) fun x y i => by
      simp only [Pi.add_apply, Pi.one_apply, add_sub_add_right_eq_sub, Matrix.mulVec, dotProduct,
        ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hG i j)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (hG i j)
    have hx1 i : G.mulVec |x| i + 1 = x i := congrFun hx i
    have hpos i : 0 < x i := by
      have : 0 ≤ G.mulVec |x| i := Finset.sum_nonneg fun j _ => mul_nonneg (hG i j) (abs_nonneg _)
      linarith [hx1 i]
    rw [show |x| = x from funext fun i => abs_of_pos (hpos i)] at hx1
    exact ⟨x, hpos, fun i => by linarith [hx1 i]⟩
  · obtain ⟨xs, h, -⟩ := hf.exists_tendsto hG hv hGv
    exact ⟨xs, h.ge rfl⟩

end Cascade.Feedback.ResponseWarrants
