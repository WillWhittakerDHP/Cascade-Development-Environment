import Mathlib

/-!
# Offset / delay gauge

B's clock reads A-time plus `δ`.  Messages A→B take `τ`, messages B→A take `τ'`.
An A→B observation is `(a, b)` with `b = a + τ + δ` (a = A-send time on A's clock,
b = B-receive time on B's clock); a B→A observation is `(b, a)` with `a = b - δ + τ'`.
An experiment fixes the A-send times `EA` and the B-send times `EB`; its observations are
the two sets of pairs produced.
-/

namespace JointIdentification.Gauge

variable {G : Type*} [AddCommGroup G]

structure Params (G : Type*) where
  δ : G
  τ : G
  τ' : G

/-- A→B observations for A-send times `EA`. -/
def fwd (θ : Params G) (EA : Set G) : Set (G × G) := (fun a => (a, a + θ.τ + θ.δ)) '' EA

/-- B→A observations for B-send times `EB`. -/
def bwd (θ : Params G) (EB : Set G) : Set (G × G) := (fun b => (b, b - θ.δ + θ.τ')) '' EB

/-- Observation set of an experiment `(EA, EB)` under parameters `θ`. -/
def obs (θ : Params G) (EA EB : Set G) : Set (G × G) × Set (G × G) := (fwd θ EA, bwd θ EB)

/-- The gauge transformation `(δ, τ, τ') ↦ (δ + c, τ - c, τ' + c)`. -/
def gauge (c : G) (θ : Params G) : Params G := ⟨θ.δ + c, θ.τ - c, θ.τ' + c⟩

theorem obs_gauge (c : G) (θ : Params G) (EA EB : Set G) :
    obs (gauge c θ) EA EB = obs θ EA EB := by
  simp only [obs, fwd, bwd, gauge, Prod.mk.injEq]
  constructor
  · congr 1; funext a; congr 1; abel
  · congr 1; funext b; congr 1; abel

theorem fwd_eq_iff {θ θ' : Params G} {EA : Set G} (hA : EA.Nonempty) :
    fwd θ EA = fwd θ' EA ↔ θ.δ + θ.τ = θ'.δ + θ'.τ := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hA
    have : (a, a + θ.τ + θ.δ) ∈ fwd θ' EA := h ▸ ⟨a, ha, rfl⟩
    obtain ⟨a', -, he⟩ := this
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    calc θ.δ + θ.τ = (a' + θ.τ + θ.δ) - a' := by abel
      _ = (a' + θ'.τ + θ'.δ) - a' := by rw [he]
      _ = θ'.δ + θ'.τ := by abel
  · intro h
    unfold fwd; congr 1; funext a
    rw [add_assoc, add_assoc, add_comm θ.τ, h, add_comm θ'.δ]

theorem bwd_eq_iff {θ θ' : Params G} {EB : Set G} (hB : EB.Nonempty) :
    bwd θ EB = bwd θ' EB ↔ θ.τ' - θ.δ = θ'.τ' - θ'.δ := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := hB
    have : (b, b - θ.δ + θ.τ') ∈ bwd θ' EB := h ▸ ⟨b, hb, rfl⟩
    obtain ⟨b', -, he⟩ := this
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    calc θ.τ' - θ.δ = (b' - θ.δ + θ.τ') - b' := by abel
      _ = (b' - θ'.δ + θ'.τ') - b' := by rw [he]
      _ = θ'.τ' - θ'.δ := by abel
  · intro h
    unfold bwd; congr 1; funext b
    have h1 : b - θ.δ + θ.τ' = b + (θ.τ' - θ.δ) := by abel
    have h2 : b - θ'.δ + θ'.τ' = b + (θ'.τ' - θ'.δ) := by abel
    rw [h1, h2, h]

/-- With both directions exercised, the observations determine exactly `δ + τ` and `τ' - δ`. -/
theorem obs_eq_iff {θ θ' : Params G} {EA EB : Set G} (hA : EA.Nonempty) (hB : EB.Nonempty) :
    obs θ EA EB = obs θ' EA EB ↔
      θ.δ + θ.τ = θ'.δ + θ'.τ ∧ θ.τ' - θ.δ = θ'.τ' - θ'.δ := by
  simp only [obs, Prod.mk.injEq, fwd_eq_iff hA, bwd_eq_iff hB]

/-- Equal invariants means related by a gauge transformation. -/
theorem invariants_eq_iff_gauge {θ θ' : Params G} :
    (θ.δ + θ.τ = θ'.δ + θ'.τ ∧ θ.τ' - θ.δ = θ'.τ' - θ'.δ) ↔ ∃ c, θ' = gauge c θ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨θ'.δ - θ.δ, ?_⟩
    obtain ⟨δ', τ₁, τ₂⟩ := θ'
    simp only [gauge] at h1 h2 ⊢
    congr 1
    · abel
    · calc τ₁ = (δ' + τ₁) - δ' := by abel
        _ = (θ.δ + θ.τ) - δ' := by rw [h1]
        _ = θ.τ - (δ' - θ.δ) := by abel
    · calc τ₂ = (τ₂ - δ') + δ' := by abel
        _ = (θ.τ' - θ.δ) + δ' := by rw [h2]
        _ = θ.τ' + (δ' - θ.δ) := by abel
  · rintro ⟨c, rfl⟩
    simp only [gauge]
    constructor <;> abel

/-- Two-way experiments determine `(δ, τ, τ')` exactly up to the gauge, and no further. -/
theorem obs_eq_iff_gauge {θ θ' : Params G} {EA EB : Set G} (hA : EA.Nonempty)
    (hB : EB.Nonempty) : obs θ EA EB = obs θ' EA EB ↔ ∃ c, θ' = gauge c θ := by
  rw [obs_eq_iff hA hB, invariants_eq_iff_gauge]

/-- Symmetry convention `τ = τ'` (on both parameter sets): `δ` is determined.
Stated over `ℝ` (needs halving / no 2-torsion). -/
theorem delta_determined_of_symmetric {θ θ' : Params ℝ} {EA EB : Set ℝ} (hA : EA.Nonempty)
    (hB : EB.Nonempty) (hs : θ.τ = θ.τ') (hs' : θ'.τ = θ'.τ')
    (h : obs θ EA EB = obs θ' EA EB) : θ.δ = θ'.δ := by
  obtain ⟨h1, h2⟩ := (obs_eq_iff hA hB).1 h
  rw [← hs, ← hs'] at h2
  linarith

/-- Delay `τ` known (the same on both parameter sets): `δ` is determined, even from
A→B observations alone. -/
theorem delta_determined_of_tau_known {θ θ' : Params G} {EA : Set G} (hA : EA.Nonempty)
    (hτ : θ.τ = θ'.τ) (h : fwd θ EA = fwd θ' EA) : θ.δ = θ'.δ := by
  rw [fwd_eq_iff hA, hτ] at h
  exact add_right_cancel h

/-- One-way (A→B only) experiments determine `δ + τ` and nothing else: for any `θ` and any
prescribed `δ'`, `τ'` there is a parameter set with those values producing the same
observations. -/
theorem oneWay_obs_eq_iff {θ θ' : Params G} {EA : Set G} (hA : EA.Nonempty) :
    obs θ EA ∅ = obs θ' EA ∅ ↔ θ.δ + θ.τ = θ'.δ + θ'.τ := by
  simp only [obs, bwd, Set.image_empty, Prod.mk.injEq, and_true, fwd_eq_iff hA]

theorem oneWay_nothing_else (θ : Params G) (EA : Set G) (δ' τ₂ : G) :
    ∃ θ' : Params G, θ'.δ = δ' ∧ θ'.τ' = τ₂ ∧ obs θ EA ∅ = obs θ' EA ∅ := by
  refine ⟨⟨δ', θ.δ + θ.τ - δ', τ₂⟩, rfl, rfl, ?_⟩
  simp only [obs, bwd, fwd, Set.image_empty, Prod.mk.injEq, and_true]
  congr 1; funext a; congr 1; abel

end JointIdentification.Gauge
