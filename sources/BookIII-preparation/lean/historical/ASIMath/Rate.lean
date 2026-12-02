import ASIMath.Interval

/-!
# ASIMath.Rate — rate bounds, duration accumulation and maintenance over an ordered field

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.  Stated over the core classes `Lean.Grind.Field`, `Lean.Grind.OrderedRing`,
`Std.IsLinearOrder`, `Std.LawfulOrderLT` (those of the V2 reference; in Cascade 3.0.0 the core-field
form of the series divider is `Cascade.SeriesDivider.interfaceValueGeneral`); the instance used for
computation is core `Rat`.  **No completeness of the
time domain is used** (no suprema, no intermediate value theorem), so the statements hold in every
ordered field of these classes; nothing here constructs Mathlib's `ℝ`.

## The analytical hypothesis

`RBoundLaw ch ρ` is the *rate-bound* (Lipschitz-envelope) law (meaningful for `0 ≤ ρ`; no such hypothesis is imposed, and for `ρ < 0` only degenerate intervals are admissible) for the scalar channel `ch : V → K`:
over `[a,b]`, `|ch (p t) − ch (p s)| ≤ ρ · (t − s)` for `s ≤ t`, written without absolute value as two
inequalities.  It is an `ILaw` (it restricts, depends only on the interval, and glues): the glue step
is the triangle inequality.  It is a regularity hypothesis on a *scalar readout of a joint present*;
it does not by itself make arbitrary joint presents realizable (a scalar Lipschitz extension does not
construct a coupled trace).

## Duration consequences

* `RBoundLaw.maintain`: a channel that starts at least `ρ·(t − a)` above the threshold `θ` is still
  at least `θ` at `t` (maintenance for a stated duration).
* `RBoundLaw.exit_lower_bound`: if the channel is below the threshold at `t` then the elapsed time
  satisfies `ch(p a) − θ < ρ·(t − a)` (a lower bound on the time to exit, division-free).
* `dur_add`: durations accumulate additively along a split.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v

section Rate

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

variable {V : Type v}

/-- The rate-bound law of a scalar channel readout `ch` with bound `ρ`. -/
def RBoundLaw (ch : V → K) (ρ : K) : ILaw K V where
  Adm a b p := ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    ch (p t) - ch (p s) ≤ ρ * (t - s) ∧ ch (p s) - ch (p t) ≤ ρ * (t - s)
  ext := by
    intro a b p q h hp s t hs hst ht
    have e₁ := h s hs (tle_trans hst ht)
    have e₂ := h t (tle_trans hs hst) ht
    rw [← e₁, ← e₂]
    exact hp s t hs hst ht
  glue := by
    intro a b c p hab hbc h₁ h₂ s t hs hst ht
    by_cases htb : t ≤ b
    · exact h₁ s t hs hst htb
    · have hbt : b ≤ t := tle_of_not htb
      by_cases hbs : b ≤ s
      · exact h₂ s t hbs hst ht
      · have hsb : s ≤ b := tle_of_not hbs
        have x₁ := h₁ s b hs hsb (tle_refl b)
        have x₂ := h₂ b t (tle_refl b) hbt ht
        have e : ρ * (t - b) + ρ * (b - s) = ρ * (t - s) := by grind
        constructor <;> grind
  mono := by
    intro a b a' b' p h1 h2 h3 hp s t hs hst ht
    exact hp s t (tle_trans h1 hs) hst (tle_trans ht h3)

/-- **Maintenance for a stated duration.**  Under the rate bound, a channel that starts at least
`ρ·(t − a)` above the threshold `θ` is at least `θ` at every `t` of the interval for which that
margin was taken. -/
theorem RBoundLaw.maintain {ch : V → K} {ρ θ : K} {a b t : K} {p : K → V}
    (h : (RBoundLaw ch ρ).Adm a b p) (hat : a ≤ t) (htb : t ≤ b)
    (hθ : θ ≤ ch (p a) - ρ * (t - a)) : θ ≤ ch (p t) := by
  have := (h a t (tle_refl a) hat htb).2
  grind

/-- **Lower bound on the time to exit.**  If the channel is strictly below `θ` at `t`, the elapsed
time satisfies `ch (p a) − θ < ρ·(t − a)`: the channel cannot have left the safe side sooner. -/
theorem RBoundLaw.exit_lower_bound {ch : V → K} {ρ θ : K} {a b t : K} {p : K → V}
    (h : (RBoundLaw ch ρ).Adm a b p) (hat : a ≤ t) (htb : t ≤ b)
    (hlt : ch (p t) < θ) : ch (p a) - θ < ρ * (t - a) := by
  have := (h a t (tle_refl a) hat htb).2
  grind

/-- A rate bound for a larger `ρ` is weaker. -/
theorem RBoundLaw.weaken {ch : V → K} {ρ ρ' : K} (hρ : ρ ≤ ρ') {a b : K} {p : K → V}
    (h : (RBoundLaw ch ρ).Adm a b p) : (RBoundLaw ch ρ').Adm a b p := by
  intro s t hs hst ht
  have := h s t hs hst ht
  have hd : 0 ≤ t - s := by grind
  have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hρ hd
  constructor <;> grind

/-- Upper side: `ch (p t) ≤ ch (p a) + ρ·(t − a)`. -/
theorem RBoundLaw.cap {ch : V → K} {ρ : K} {a b t : K} {p : K → V}
    (h : (RBoundLaw ch ρ).Adm a b p) (hat : a ≤ t) (htb : t ≤ b) :
    ch (p t) ≤ ch (p a) + ρ * (t - a) := by
  have := (h a t (tle_refl a) hat htb).1
  grind

/-- **Lower bound on the time to reach a threshold.**  If the channel is strictly above `θ` at `t`,
then `θ − ch (p a) < ρ·(t − a)`: it cannot have got there sooner. -/
theorem RBoundLaw.enter_lower_bound {ch : V → K} {ρ θ : K} {a b t : K} {p : K → V}
    (h : (RBoundLaw ch ρ).Adm a b p) (hat : a ≤ t) (htb : t ≤ b)
    (hlt : θ < ch (p t)) : θ - ch (p a) < ρ * (t - a) := by
  have := (h a t (tle_refl a) hat htb).1
  grind

/-- Constant behaviours satisfy every rate bound on a zero-length interval. -/
theorem rbound_unit (ch : V → K) (ρ : K) (a : K) (x : V) :
    (RBoundLaw ch ρ).Adm a a (fun _ => x) := by
  intro s t hs hst ht
  have e : t = s := tle_antisymm (tle_trans ht hs) hst
  subst e
  constructor <;> grind

/-- Durations accumulate along a split: `(c − a) = (b − a) + (c − b)`. -/
theorem dur_add (a b c : K) : c - a = (b - a) + (c - b) := by grind

end Rate

end ASIMath
