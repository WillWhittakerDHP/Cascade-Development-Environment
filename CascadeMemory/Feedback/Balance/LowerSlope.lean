import Mathlib
import CascadeMemory.Feedback.Balance.LoopWellPosedness
import CascadeMemory.Inquiry.Wanted

/-!
# Lower slope in a real inner product space

The lower slope of a residual is strong monotonicity.  The scalar certificate `c h < m` carries over to vector-valued
pools (`LowerSlopeOn.loop`), and members coupled by any bounded operator `H` have the certificate `Λ ‖H‖ < m`
(`LowerSlopeOn.coupled`).  On a nonempty complete convex domain a Lipschitz residual of positive lower slope has exactly
one contact balance (`existsUnique_contactBalance`), which is a balance wherever the residual points back into the
domain (`ContactBalance.eq_zero`).  A discontinuous residual of positive lower slope can have no zero
(`lowerSlopeOn_no_zero`).  `ContactBalance.rate` bounds the distance between contact balances of two residuals on the
same domain; for coupled members this makes the balance Lipschitz in the input, with constant `Λ / (m - Λ ‖H‖)`
(`ContactBalance.coupled_rate`).  Relaxation along the residual approaches the balance at the rate of the lower slope
(`ContactBalance.relaxation_rate`).
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Cascade.Feedback.Balance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {K : Set E} {G : E → E} {μ : ℝ}

/-- `G` has lower slope `μ` on `K`; for `μ > 0` this is strong monotonicity.  On the line it bounds difference
quotients below (`lowerSlopeOn_real`), so `SlopeAgg p m` includes lower slope `m`, and `DownSlope t c` is lower
slope `-c`. -/
def LowerSlopeOn (K : Set E) (μ : ℝ) (G : E → E) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, μ * ‖a - b‖ ^ 2 ≤ ⟪G a - G b, a - b⟫

theorem lowerSlopeOn_real {K : Set ℝ} {G : ℝ → ℝ} :
    LowerSlopeOn K μ G ↔ ∀ a ∈ K, ∀ b ∈ K, a ≤ b → μ * (b - a) ≤ G b - G a := by
  simp only [LowerSlopeOn, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  constructor
  · intro H a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · simp
    · have := H b hb a ha
      nlinarith [sub_pos.2 hab]
  · intro H a ha b hb
    rcases le_total a b with hab | hab
    · nlinarith [H a ha b hb hab, sub_nonneg.2 hab]
    · nlinarith [H b hb a ha hab, sub_nonneg.2 hab]

theorem lowerSlopeOn_no_zero : ∃ G : ℝ → ℝ, LowerSlopeOn univ 1 G ∧ ∀ s, G s ≠ 0 := by
  refine ⟨fun s => if s ≤ 0 then s - 1 else s + 1, lowerSlopeOn_real.2 fun a _ b _ hab => ?_, fun s => ?_⟩
  · split_ifs <;> linarith
  · dsimp only
    split_ifs <;> intro h <;> linarith

theorem LowerSlopeOn.loop {p t : E → E} {D : Set E} {m c h : ℝ} {u : E} (hp : LowerSlopeOn K m p)
    (ht : LowerSlopeOn D (-c) t) (hh : 0 ≤ h) (hD : ∀ s ∈ K, u - h • s ∈ D) :
    LowerSlopeOn K (m - c * h) fun s => p s - t (u - h • s) := by
  intro a ha b hb
  have h1 := hp a ha b hb
  have h2 := ht _ (hD a ha) _ (hD b hb)
  have e : u - h • a - (u - h • b) = -(h • (a - b)) := by module
  rw [e, norm_neg, norm_smul, inner_neg_right, inner_smul_right, Real.norm_of_nonneg hh] at h2
  rw [sub_sub_sub_comm, inner_sub_left]
  rcases hh.eq_or_lt with rfl | hh
  · simpa using h1
  · have : -(c * h * ‖a - b‖ ^ 2) ≤ -⟪t (u - h • a) - t (u - h • b), a - b⟫ :=
      le_of_mul_le_mul_left (by linarith) hh
    linarith

theorem LowerSlopeOn.coupled {p : E → E} {t : F → E} {D : Set F} {m : ℝ} {Λ : NNReal} {u : F}
    (hp : LowerSlopeOn K m p) (ht : LipschitzOnWith Λ t D) (H : E →L[ℝ] F) (hD : ∀ s ∈ K, u - H s ∈ D) :
    LowerSlopeOn K (m - Λ * ‖H‖) fun s => p s - t (u - H s) := by
  intro a ha b hb
  have h1 := hp a ha b hb
  have h2 := ht.norm_sub_le (hD a ha) (hD b hb)
  rw [sub_sub_sub_cancel_left, ← map_sub, norm_sub_rev, ← norm_neg] at h2
  have h3 : ‖H (b - a)‖ ≤ ‖H‖ * ‖a - b‖ := norm_sub_rev a b ▸ H.le_opNorm _
  have h4 := real_inner_le_norm (t (u - H a) - t (u - H b)) (a - b)
  rw [norm_neg, norm_sub_rev] at h2
  have h5 := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 Λ.2)) (norm_nonneg (a - b))
  rw [sub_sub_sub_comm, inner_sub_left]
  nlinarith

/-- A balance of the residual `G` kept to the domain `K`: at a point of `K` where `G` does not vanish, the residual
is held by the boundary.  On the whole space these are the zeros of `G`. -/
def ContactBalance (K : Set E) (G : E → E) (s : E) : Prop := s ∈ K ∧ ∀ w ∈ K, 0 ≤ ⟪G s, w - s⟫

theorem ContactBalance.eq_zero {s : E} (hs : ContactBalance K G s) {κ : ℝ} (hκ : 0 < κ)
    (hK : s - κ • G s ∈ K) : G s = 0 := by
  have := hs.2 _ hK
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
  by_contra h
  nlinarith [mul_pos hκ (pow_pos (norm_pos_iff.2 h) 2)]

theorem ContactBalance.rate {G' : E → E} (hG : LowerSlopeOn K μ G) {s s' : E} (hs : ContactBalance K G s)
    (hs' : ContactBalance K G' s') : μ * ‖s - s'‖ ≤ ‖G' s' - G s'‖ := by
  rcases eq_or_ne s s' with rfl | hne
  · simp
  have h1 := hG s hs.1 s' hs'.1
  have h2 := hs.2 s' hs'.1
  have h3 := hs'.2 s hs.1
  have h4 := real_inner_le_norm (G' s' - G s') (s - s')
  rw [← neg_sub, inner_neg_right] at h2
  rw [inner_sub_left] at h1 h4
  exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.2 (sub_ne_zero.2 hne))

theorem existsUnique_contactBalance {L : NNReal} (hK : IsComplete K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (hμ : 0 < μ) (hG : LowerSlopeOn K μ G) (hL : LipschitzOnWith L G K) : ∃! s, ContactBalance K G s := by
  have proj (x : E) : ∃ v ∈ K, ∀ w ∈ K, ⟪x - v, w - v⟫ ≤ 0 := by
    obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hK hc x
    exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 h⟩
  choose π hπ hπ' using proj
  have hπL (x y : E) : ‖π x - π y‖ ≤ ‖x - y‖ := by
    have h1 := hπ' x _ (hπ y)
    have h2 := hπ' y _ (hπ x)
    have h3 := real_inner_le_norm (x - y) (π x - π y)
    have e : ⟪x - y, π x - π y⟫ - ‖π x - π y‖ ^ 2 =
        -⟪x - π x, π y - π x⟫ - ⟪y - π y, π x - π y⟫ := by
      rw [← real_inner_self_eq_norm_sq]; simp only [inner_sub_left, inner_sub_right]; ring
    by_contra! h
    nlinarith [norm_nonneg (x - y)]
  set M : ℝ := max L μ
  have hM : 0 < M := hμ.trans_le (le_max_right _ _)
  set κ : ℝ := μ / M ^ 2
  have hκ : 0 < κ := by positivity
  set q : ℝ := 1 - (μ / M) ^ 2
  have hq : 0 ≤ q := by
    have : μ / M ≤ 1 := (div_le_one hM).2 (le_max_right _ _)
    simp only [q]; nlinarith [div_pos hμ hM]
  have hφ (a) (ha : a ∈ K) (b) (hb : b ∈ K) :
      ‖π (a - κ • G a) - π (b - κ • G b)‖ ≤ √q * ‖a - b‖ := by
    refine (hπL _ _).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg (a - b)), ← Real.sqrt_mul hq]
    refine Real.le_sqrt_of_sq_le ?_
    · have h1 := mul_le_mul_of_nonneg_left (hG a ha b hb) hκ.le
      have h2 : ‖G a - G b‖ ^ 2 ≤ M ^ 2 * ‖a - b‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hL.norm_sub_le ha hb).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
      rw [show a - κ • G a - (b - κ • G b) = (a - b) - κ • (G a - G b) by module, norm_sub_sq_real,
        inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg hκ.le, real_inner_comm]
      have e1 : κ ^ 2 * M ^ 2 = (μ / M) ^ 2 := by simp only [κ]; field_simp
      have e2 : κ * μ = (μ / M) ^ 2 := by simp only [κ]; field_simp
      rw [← mul_assoc, e1] at h3
      rw [← mul_assoc, e2] at h1
      simp only [q]; linarith
  have := hK.completeSpace_coe
  have := hne.to_subtype
  let φ (a : K) : K := ⟨π (a - κ • G a), hπ _⟩
  have hc' : ContractingWith (√q).toNNReal φ := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [Real.toNNReal_lt_one, Real.sqrt_lt' one_pos]
      simp only [q]; nlinarith [pow_pos (div_pos hμ hM) 2]
    · rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hφ a a.2 b b.2
  obtain ⟨s, hs⟩ : ∃ s : K, φ s = s := ⟨_, hc'.fixedPoint_isFixedPt⟩
  have hs' : π (s - κ • G s) = s := congrArg Subtype.val hs
  have h : ContactBalance K G s := ⟨s.2, fun w hw => by
    have := hπ' (s - κ • G s) w hw
    rw [hs', sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hκ⟩
  refine ⟨s, h, fun s' h' => ?_⟩
  have := h'.rate hG h
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hμ))

theorem ContactBalance.coupled_rate {p : E → E} {t : F → E} {Λ' : NNReal} (H : E →L[ℝ] F)
    (hp : LowerSlopeOn K μ p) (ht : LipschitzWith Λ' t) {u u' : F} {s s' : E}
    (hs : ContactBalance K (fun x => p x - t (u - H x)) s)
    (hs' : ContactBalance K (fun x => p x - t (u' - H x)) s') :
    (μ - Λ' * ‖H‖) * ‖s - s'‖ ≤ Λ' * ‖u - u'‖ := by
  refine (ContactBalance.rate (hp.coupled (D := univ) ht.lipschitzOnWith H fun _ _ => mem_univ _) hs hs').trans ?_
  rw [sub_sub_sub_cancel_left]
  have := ht.norm_sub_le (u - H s') (u' - H s')
  rwa [sub_sub_sub_cancel_right] at this

def exists_contactBalance_of_continuousOn : Cascade.Wanted :=
  ⟨∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (G : E → E) (μ : ℝ),
    IsClosed K → Convex ℝ K → K.Nonempty → 0 < μ → LowerSlopeOn K μ G → ContinuousOn G K →
      ∃ s, ContactBalance K G s⟩

theorem ContactBalance.relaxation_rate (hG : LowerSlopeOn K μ G) {r : E} (hr : ContactBalance K G r) {s : ℝ → E}
    (hK : ∀ τ, 0 ≤ τ → s τ ∈ K) (hs : ∀ τ, 0 ≤ τ → HasDerivWithinAt s (-G (s τ)) (Ici 0) τ) {τ : ℝ}
    (hτ : 0 ≤ τ) : ‖s τ - r‖ ≤ Real.exp (-μ * τ) * ‖s 0 - r‖ := by
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt (fun x => Real.exp (2 * μ * x) * ‖s x - r‖ ^ 2)
      (Real.exp (2 * μ * x) * (2 * μ) * ‖s x - r‖ ^ 2 + Real.exp (2 * μ * x) * (2 * ⟪s x - r, -G (s x)⟫))
      (Ici 0) x := by
    have h1 : HasDerivAt (fun x => Real.exp (2 * μ * x)) (Real.exp (2 * μ * x) * (2 * μ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * μ)).exp
    exact h1.hasDerivWithinAt.mul ((hs x hx).sub_const r).norm_sq
  have ha : AntitoneOn (fun x => Real.exp (2 * μ * x) * ‖s x - r‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset) fun x hx => ?_
    have hx := interior_subset hx
    have h1 := hG _ (hK x hx) r hr.1
    have h2 := hr.2 _ (hK x hx)
    rw [inner_sub_left] at h1
    rw [inner_neg_right, real_inner_comm]
    nlinarith [Real.exp_pos (2 * μ * x)]
  have h := ha self_mem_Ici hτ hτ
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : Real.exp (-μ * τ) ^ 2 * Real.exp (2 * μ * τ) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  calc ‖s τ - r‖ ^ 2 = Real.exp (-μ * τ) ^ 2 * (Real.exp (2 * μ * τ) * ‖s τ - r‖ ^ 2) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem loop_relaxation_rate {pool tgt : ℝ → ℝ} {m c h u r : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hr : pool r = tgt (u - h * r)) {s : ℝ → ℝ}
    (hs : ∀ τ, 0 ≤ τ → HasDerivWithinAt s (-(pool (s τ) - tgt (u - h * s τ))) (Ici 0) τ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |s τ - r| ≤ Real.exp (-(m - c * h) * τ) * |s 0 - r| :=
  ContactBalance.relaxation_rate (K := univ) (G := loopG pool tgt h u)
    (lowerSlopeOn_real.2 fun _ _ _ _ => residual_slope hS hd hh u)
    ⟨mem_univ r, fun w _ => by simp [loopG, hr]⟩ (fun _ _ => mem_univ _) hs hτ

end Cascade.Feedback.Balance
