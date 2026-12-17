import Mathlib
import Research.Organized.ResponseWarrants

/-!
# The scalar feedback fibre theorem as an instance of the drive-separating parametrization

Critic review (B031, critic-1) of `B031.ResponseWarrants`.

* In balance coordinates `s` the scalar laws are *not* drive-separating: a balance need not
  determine its drive (`balance_not_driveSeparating`, `t` constant).
* They are drive-separating on the *whole state* `(e, s)` constrained by the drive-free
  constitutive law `p s = t e`, with drive reading `W (e, s) = e + h s`. On that state space
  `existsUnique_all_iff_bijective` applies with `hW` by `linarith`, and the scalar theorems
  `RR18.FeedbackBalance.Fibre.{exists_iff_surjective, existsUnique_iff_bijective}` follow,
  after two coordinate changes (state ≃ ℝ via `e`, which turns `W` into `U`; state fibre ≃
  balances via `s`). The coordinate changes carry the scalar content.
* `determines_all_iff_fibres` is Mathlib's `Function.FactorsThrough π W`.
* Under drive uncertainty, constancy on `DriveB` is *necessary and sufficient* for a common
  answer across the epistemically possible responses; `Settles` at the actual drive needs
  neither.
* Given a realized response that the model admits, `Determines` alone settles.

Scalar definitions `k`, `U`, `Balance` are verbatim copies of `RR18.FeedbackBalance.Fibre.*`
(Research/Organized/FeedbackBalance.lean at exp:3b4f40628651b0b8d5038f1ba2b40792215af987).
-/

namespace B031.ResponseWarrantsScalarInstance

open B031.ResponseWarrants Function

noncomputable section

variable (p : ℝ ≃ ℝ) (t : ℝ → ℝ) (h : ℝ)

/-- Copy of `RR18.FeedbackBalance.Fibre.k`. -/
def k (e : ℝ) : ℝ := p.symm (t e)

/-- Copy of `RR18.FeedbackBalance.Fibre.U`. -/
def U (e : ℝ) : ℝ := e + h * k p t e

/-- Copy of `RR18.FeedbackBalance.Fibre.Balance`. -/
def Balance (u s : ℝ) : Prop := p s = t (u - h * s)

/-! ## 1. Balance coordinates are not drive-separating -/

/-- With `p = id`, `t ≡ 0`, `h = 1`, the balance `s = 0` is admitted at every drive, so no
`W : ℝ → ℝ` has `Balance u s ↔ W s = u`. -/
theorem balance_not_driveSeparating :
    ¬ ∃ W : ℝ → ℝ, ∀ u s, Balance (Equiv.refl ℝ) (fun _ => 0) 1 u s ↔ W s = u := by
  rintro ⟨W, hW⟩
  have h0 : W 0 = 0 := (hW 0 0).1 (by simp [Balance])
  have h1 : W 0 = 1 := (hW 1 0).1 (by simp [Balance])
  rw [h0] at h1; exact zero_ne_one h1

/-! ## 2. The whole-state instance -/

/-- Whole response: error `e` and balance variable `s`, obeying the drive-free law `p s = t e`. -/
def State : Type := {x : ℝ × ℝ // p x.2 = t x.1}

/-- Drive reading of a state. -/
def W (x : State p t) : ℝ := x.1.1 + h * x.1.2

/-- Laws at drive `u`: the loop equation `e = u - h s` (the constitutive law is in `State`). -/
def R (u : ℝ) (x : State p t) : Prop := x.1.1 = u - h * x.1.2

theorem hW : ∀ u (x : State p t), R p t h u x ↔ W p t h x = u := by
  intro u x; simp only [R, W]; constructor <;> intro h1 <;> linarith

/-- The state space is the graph of `k`, parametrized by the error coordinate. -/
def stateEquiv : State p t ≃ ℝ where
  toFun x := x.1.1
  invFun e := ⟨(e, k p t e), by simp [k]⟩
  left_inv x := by
    obtain ⟨⟨e, s⟩, hx⟩ := x
    have hx' : p s = t e := hx
    apply Subtype.ext
    simp only [k, ← hx', Equiv.symm_apply_apply]
  right_inv e := rfl

theorem W_eq : W p t h = U p t h ∘ stateEquiv p t := by
  funext x
  obtain ⟨⟨e, s⟩, hx⟩ := x
  have hx' : p s = t e := hx
  show e + h * s = e + h * p.symm (t e)
  rw [← hx', Equiv.symm_apply_apply]

theorem stateExists_iff (u : ℝ) :
    (∃ x : State p t, R p t h u x) ↔ ∃ s, Balance p t h u s := by
  constructor
  · rintro ⟨⟨⟨e, s⟩, hx⟩, hr⟩
    have hx' : p s = t e := hx
    have hr' : e = u - h * s := hr
    exact ⟨s, by simp only [Balance, hx', hr']⟩
  · rintro ⟨s, hs⟩
    exact ⟨⟨(u - h * s, s), hs⟩, rfl⟩

theorem stateExistsUnique_iff (u : ℝ) :
    (∃! x : State p t, R p t h u x) ↔ ∃! s, Balance p t h u s := by
  constructor
  · rintro ⟨⟨⟨e, s⟩, hx⟩, hr, huniq⟩
    have hx' : p s = t e := hx
    have hr' : e = u - h * s := hr
    refine ⟨s, by simp only [Balance, hx', hr'], fun s' hs' => ?_⟩
    have := huniq ⟨(u - h * s', s'), hs'⟩ rfl
    exact congrArg (fun x : State p t => x.1.2) this
  · rintro ⟨s, hs, huniq⟩
    refine ⟨⟨(u - h * s, s), hs⟩, rfl, ?_⟩
    rintro ⟨⟨e', s'⟩, hx⟩ hr
    have hx' : p s' = t e' := hx
    have hr' : e' = u - h * s' := hr
    have hb : Balance p t h u s' := by simp only [Balance, hx', hr']
    have := huniq s' hb
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    exact ⟨by rw [hr', this], this⟩

/-- `RR18.FeedbackBalance.Fibre.exists_iff_surjective`, derived from the general
`existence_all_iff_surjective`. -/
theorem scalar_exists_iff_surjective :
    (∀ u, ∃ s, Balance p t h u s) ↔ Surjective (U p t h) := by
  have hgen := existence_all_iff_surjective (R := R p t h) (W := W p t h) (hW p t h)
  rw [W_eq, Equiv.surjective_comp] at hgen
  rw [← hgen]
  exact forall_congr' fun u => (stateExists_iff p t h u).symm

/-- `RR18.FeedbackBalance.Fibre.existsUnique_iff_bijective`, derived from the general
`existsUnique_all_iff_bijective`. -/
theorem scalar_existsUnique_iff_bijective :
    (∀ u, ∃! s, Balance p t h u s) ↔ Bijective (U p t h) := by
  have hgen := existsUnique_all_iff_bijective (R := R p t h) (W := W p t h) (hW p t h)
  rw [W_eq, Equiv.bijective_comp] at hgen
  rw [← hgen]
  exact forall_congr' fun u => (stateExistsUnique_iff p t h u).symm

end

/-! ## 3. Rival: `determines_all_iff_fibres` is `Function.FactorsThrough` -/

theorem determines_all_iff_factorsThrough {U' A Ans : Type*} {R : U' → A → Prop} {W : A → U'}
    (hW : ∀ u x, R u x ↔ W x = u) (π : A → Ans) :
    (∀ u, Determines R π u) ↔ FactorsThrough π W :=
  determines_all_iff_fibres hW π

/-! ## 4. Drive uncertainty: what is necessary and sufficient -/

/-- An inquirer who knows only `u0 ∈ D` and that some response occurs can name the answer iff
`π` is constant on `DriveB R D`: the condition is exact, not merely sufficient. -/
theorem commonAnswer_iff_robustDetermines {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans}
    {D : Set U'} (hne : (DriveB R D).Nonempty) :
    (∃ c, ∀ x ∈ DriveB R D, π x = c) ↔ RobustDetermines R π D := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy; rw [hc x hx, hc y hy]
  · intro hd
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨π x0, fun x hx => hd x hx x0 hx0⟩

/-- Failure of robust determinacy exhibits two epistemically possible responses (under drives
in `D`) with different answers. -/
theorem not_robust_witness {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {D : Set U'}
    (h : ¬ RobustDetermines R π D) :
    ∃ u1 ∈ D, ∃ u2 ∈ D, ∃ x1 ∈ B R u1, ∃ x2 ∈ B R u2, π x1 ≠ π x2 := by
  simp only [RobustDetermines, mem_DriveB, not_forall] at h
  obtain ⟨x1, ⟨u1, hu1, hx1⟩, x2, ⟨u2, hu2, hx2⟩, hne⟩ := h
  exact ⟨u1, hu1, u2, hu2, x1, hx1, x2, hx2, hne⟩

/-! ## 5. Realized versus admitted response -/

/-- If the realized response `x0` is admitted by the model (soundness), determinacy alone
settles the question and fixes its value; model existence adds nothing. -/
theorem settles_of_realized {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {u : U'}
    {x0 : A} (hsound : x0 ∈ B R u) (hd : Determines R π u) :
    Settles R π u ∧ ∀ x ∈ B R u, π x = π x0 :=
  ⟨⟨⟨x0, hsound⟩, hd⟩, fun x hx => hd x hx x0 hsound⟩

/-- Determinacy passes to any sub-family (the realized responses, if the model over-admits);
existence does not: the model may admit responses the system never shows. -/
theorem determines_mono {U' A Ans : Type*} {R R' : U' → A → Prop} {π : A → Ans} {u : U'}
    (hsub : B R' u ⊆ B R u) (hd : Determines R π u) : Determines R' π u :=
  fun x hx y hy => hd x (hsub hx) y (hsub hy)

end B031.ResponseWarrantsScalarInstance
