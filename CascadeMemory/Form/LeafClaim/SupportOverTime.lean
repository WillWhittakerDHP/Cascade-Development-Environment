import CascadeMemory.Form.LeafClaim.ExistentialAttribution
import CascadeMemory.Histories.Time.IntervalLaws
import Mathlib.Tactic.IntervalCases

/-!
# Support by some portion at each instant, and by one portion throughout

A claim about some portion of `x`, read along a history of completions, asks at each instant for a portion of which it
holds (`someSupports`); the portion may change. Asking for one portion throughout (`OneSupports`) needs an identity of
portions between instants as well, which the leaf numbers of separate completions do not give. The first is a law on
intervals, and they differ already at two instants (`someSupports_not_one`). The second passes to subintervals
(`OneSupports.mono`) but need not glue where two portions support the claim at the shared instant
(`oneSupports_not_glue`). It glues where at most one identified portion does (`OneSupports.glue`). Under a law of change
by which each identified portion that supports the claim at the start goes on supporting it, one such portion at the
start is enough (`oneSupports_iff_of_kept`). Under a presentation in which the only holder in `x` is a single point, the
two questions are one, once a portion is identified with that point throughout (`oneSupports_iff_of_point`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.SupportOverTime
open _root_.Form _root_.Form.LeafClaim
open Histories.Time (IntervalLaw)

universe u
variable {T : Type u} {ι : Type*}

/-- A completion at one instant, with the leaf that carries each identified portion then, if any does.  The
identification is supplied; a leaf may be the portion of no index. -/
structure Present (ι : Type*) where
  comp : Comp
  leaf : ι → Option Nat

variable (P : Pres) (ρ : Env) (i x : Nat) (φ : Claim)

/-- The portion `k` is a leaf of `x` in the present, and `φ` holds with the variable `i` bound to it. -/
def Supports (k : ι) (v : Present ι) : Prop :=
  ∃ l, v.leaf k = some l ∧ leafOf P v.comp some x l ∧ Claim.holds P v.comp (Function.update ρ i (some l)) φ

section Order
variable [LinearOrder T]

/-- At every instant of the interval some leaf of `x` supports `φ`, whether or not it is identified. -/
def someSupports : IntervalLaw T (Present ι) := IntervalLaw.always fun v => Claim.holds P v.comp ρ (.ex i x φ)

/-- One identified portion of `x` supports `φ` at every instant of the interval. -/
def OneSupports (a b : T) (h : T → Present ι) : Prop :=
  ∃ k, (IntervalLaw.always (Supports P ρ i x φ k)).Adm a b h

variable {P ρ i x φ} {a b c : T} {h : T → Present ι}

theorem OneSupports.some (H : OneSupports P ρ i x φ a b h) : (someSupports P ρ i x φ).Adm a b h :=
  fun t ha hb => let ⟨_, H⟩ := H; let ⟨l, _, hl⟩ := H t ha hb; ⟨l, hl⟩

theorem OneSupports.mono {a' b' : T} (h₁ : a ≤ a') (h₂ : a' ≤ b') (h₃ : b' ≤ b)
    (H : OneSupports P ρ i x φ a b h) : OneSupports P ρ i x φ a' b' h :=
  H.imp fun _ => (IntervalLaw.always _).mono h₁ h₂ h₃

theorem OneSupports.glue (hab : a ≤ b) (hbc : b ≤ c)
    (one : ∀ k k', Supports P ρ i x φ k (h b) → Supports P ρ i x φ k' (h b) → k = k')
    (H : OneSupports P ρ i x φ a b h) (H' : OneSupports P ρ i x φ b c h) : OneSupports P ρ i x φ a c h := by
  obtain ⟨⟨k, H⟩, k', H'⟩ := H, H'
  obtain rfl := one k k' (H b hab le_rfl) (H' b le_rfl hbc)
  exact ⟨k, (IntervalLaw.always _).glue hab hbc H H'⟩

theorem oneSupports_iff_of_kept (hab : a ≤ b)
    (kept : ∀ k t, a ≤ t → t ≤ b → Supports P ρ i x φ k (h a) → Supports P ρ i x φ k (h t)) :
    OneSupports P ρ i x φ a b h ↔ ∃ k, Supports P ρ i x φ k (h a) :=
  ⟨fun ⟨k, H⟩ => ⟨k, H a le_rfl hab⟩, fun ⟨k, H⟩ => ⟨k, fun t h₁ h₂ => kept k t h₁ h₂ H⟩⟩

theorem oneSupports_iff_of_point {p : Nat} {k : ι}
    (only : ∀ o, P.isHolder o = true → x ∈ P.ups o → o = p ∧ P.isPoint o = true)
    (hP : ∀ t, a ≤ t → t ≤ b → P.Completes (h t).comp) (hk : ∀ t, a ≤ t → t ≤ b → (h t).leaf k = some p) :
    OneSupports P ρ i x φ a b h ↔ (someSupports P ρ i x φ).Adm a b h := by
  refine ⟨OneSupports.some, fun H => ⟨k, fun t h₁ h₂ => ?_⟩⟩
  obtain ⟨l, hl, hφ⟩ := H t h₁ h₂
  obtain ⟨hm, y, hy, o, ho, hx⟩ := id hl
  cases hy
  have own := (hP t h₁ h₂).own l hm o ho
  obtain ⟨rfl, hp⟩ := only o own.1 hx
  obtain rfl := own.2 hp
  exact ⟨l, hk t h₁ h₂, hl, hφ⟩

end Order

/-- The run whose leaves `40` and `41` lie in the cells `m` and `n`; portion `0` is `40` and portion `1` is `41`. -/
private def pair (m n : Nat) : Present (Fin 2) :=
  ⟨⟨[40, 41, 6], fun a => if a = 40 then some m else if a = 41 then some n else if a = 6 then some 6 else none, []⟩,
    fun k => some (40 + k)⟩

private theorem supports_pair (k : Fin 2) (m n : Nat) : Supports ExistentialAttribution.P Env.empty 0 1
    (ExistentialAttribution.leaks 0) k (pair m n) ↔ Claim.eval ExistentialAttribution.P (pair m n).comp
      (Function.update Env.empty 0 (some (40 + k))) (.and (.within 0 1) (ExistentialAttribution.leaks 0)) = true := by
  rw [Claim.eval_iff _ _ (by simp [pair])]
  simp [Supports, pair, Claim.holds, PF.holds]

theorem someSupports_not_one : ∃ (P : Pres) (x : Nat) (φ : Claim) (h : Nat → Present (Fin 2)),
    (∀ t, P.Completes (h t).comp) ∧ (someSupports P Env.empty 0 x φ).Adm 0 1 h ∧
      ¬ OneSupports P Env.empty 0 x φ 0 1 h := by
  let h : Nat → Present (Fin 2) := fun t => if t = 0 then pair 2 5 else pair 5 2
  refine ⟨ExistentialAttribution.P, 1, ExistentialAttribution.leaks 0, h, fun t => ?_, fun t _ ht => ?_, ?_⟩
  · simp only [h]
    split <;> exact (Pres.completesB_iff _ _).1 (by decide)
  · interval_cases t
    · obtain ⟨l, -, hl⟩ := (supports_pair 0 2 5).2 (by decide)
      exact ⟨l, hl⟩
    · obtain ⟨l, -, hl⟩ := (supports_pair 1 5 2).2 (by decide)
      exact ⟨l, hl⟩
  · rintro ⟨k, H⟩
    match k, H with
    | 0, H => exact absurd ((supports_pair 0 5 2).1 (H 1 (by decide) le_rfl)) (by decide)
    | 1, H => exact absurd ((supports_pair 1 2 5).1 (H 0 le_rfl (by decide))) (by decide)

theorem oneSupports_not_glue : ∃ (P : Pres) (x : Nat) (φ : Claim) (h : Nat → Present (Fin 2)),
    (∀ t, P.Completes (h t).comp) ∧ OneSupports P Env.empty 0 x φ 0 1 h ∧ OneSupports P Env.empty 0 x φ 1 2 h ∧
      (someSupports P Env.empty 0 x φ).Adm 0 2 h ∧ ¬ OneSupports P Env.empty 0 x φ 0 2 h := by
  let h : Nat → Present (Fin 2) := fun t => if t = 0 then pair 2 5 else if t = 1 then pair 2 2 else pair 5 2
  have H₁ : OneSupports ExistentialAttribution.P Env.empty 0 1 (ExistentialAttribution.leaks 0) 0 1 h :=
    ⟨0, fun t _ ht => by
      interval_cases t
      · exact (supports_pair 0 2 5).2 (by decide)
      · exact (supports_pair 0 2 2).2 (by decide)⟩
  have H₂ : OneSupports ExistentialAttribution.P Env.empty 0 1 (ExistentialAttribution.leaks 0) 1 2 h :=
    ⟨1, fun t h1 ht => by
      interval_cases t
      · exact (supports_pair 1 2 2).2 (by decide)
      · exact (supports_pair 1 5 2).2 (by decide)⟩
  refine ⟨ExistentialAttribution.P, 1, ExistentialAttribution.leaks 0, h, fun t => ?_, H₁, H₂,
    (someSupports ..).glue zero_le_one one_le_two H₁.some H₂.some, ?_⟩
  · simp only [h]
    split
    · exact (Pres.completesB_iff _ _).1 (by decide)
    split <;> exact (Pres.completesB_iff _ _).1 (by decide)
  · rintro ⟨k, H⟩
    match k, H with
    | 0, H => exact absurd ((supports_pair 0 5 2).1 (H 2 (by decide) le_rfl)) (by decide)
    | 1, H => exact absurd ((supports_pair 1 2 5).1 (H 0 le_rfl (by decide))) (by decide)

end Cascade.Form.LeafClaim.SupportOverTime
