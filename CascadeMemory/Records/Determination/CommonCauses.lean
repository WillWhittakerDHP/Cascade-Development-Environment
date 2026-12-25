import CascadeMemory.Records.Determination.Reliability
import CascadeMemory.Records.Determination.LinearReadings

/-!
# Forced failure, common causes and what a part has to expose about them

If a part fails with nonzero probability, the reliability with the part forced to fail is the conditional reliability
given its failure exactly when the two events are uncorrelated (`forced_eq_conditional_iff`).  For a part that works
with probability `k c` given a cause `c`, independently of its surroundings, a coarser description `τ` of the cause
suffices for every question and every surrounding iff `k` is a function of `τ` (`exposure_suffices_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset

section Forced

open Reliability (P setPart setPart_self)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem forced_eq_conditional_iff (w : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) (i : ι)
    (hF : P w (fun ω => !ω i) ≠ 0) :
    P w (fun ω => Q (setPart i false ω)) = P w (fun ω => Q ω && !ω i) / P w (fun ω => !ω i) ↔
      P w (fun ω => Q (setPart i false ω) && !ω i) =
        P w (fun ω => Q (setPart i false ω)) * P w (fun ω => !ω i) := by
  have e : (fun ω : ι → Bool => Q ω && !ω i) = fun ω => Q (setPart i false ω) && !ω i := by
    funext ω
    cases h : ω i
    · rw [setPart_self h]
    · simp
  rw [e, eq_div_iff hF, eq_comm]

theorem forced_eq_conditional_of_independent (w : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) (i : ι)
    (hF : P w (fun ω => !ω i) ≠ 0)
    (hi : ∀ E : (ι → Bool) → Bool, (∀ ω b, E (setPart i b ω) = E ω) →
      P w (fun ω => E ω && !ω i) = P w E * P w (fun ω => !ω i)) :
    P w (fun ω => Q (setPart i false ω)) = P w (fun ω => Q ω && !ω i) / P w (fun ω => !ω i) :=
  (forced_eq_conditional_iff w Q i hF).2 (hi _ fun ω b => by simp [setPart])

end Forced

section Exposure

open Reliability (mass)

variable {C Y T : Type*} [Fintype C] [Fintype Y]

/-- The law of a part working with probability `k c` given the cause `c`, independently of the surroundings,
whose joint law with the cause is `m`. -/
def withPart (k : C → ℚ) (m : C × Y → ℚ) (x : Bool) (c : C) (y : Y) : ℚ :=
  m (c, y) * if x then k c else 1 - k c

theorem exposure_suffices_iff [DecidableEq T] [Nonempty Y] (k : C → ℚ) (τ : C → T) :
    (∀ (Q : Bool → Y → Bool) (m m' : C × Y → ℚ), (∀ p, 0 ≤ m p) → (∀ p, 0 ≤ m' p) →
        (∀ t y, ∑ c with τ c = t, m (c, y) = ∑ c with τ c = t, m' (c, y)) →
        mass (fun x _ y => Q x y) (withPart k m) = mass (fun x _ y => Q x y) (withPart k m')) ↔
      ∀ c c', τ c = τ c' → k c = k c' := by
  classical
  let ρ : C × Y → T × Y := fun p => (τ p.1, p.2)
  let q : (Bool → Y → Bool) → C × Y → ℚ := fun Q p =>
    (if Q true p.2 then k p.1 else 0) + if Q false p.2 then 1 - k p.1 else 0
  have hq : ∀ Q m, mass (fun x _ y => Q x y) (withPart k m) = m ⬝ᵥ q Q := by
    intro Q m
    simp only [mass, withPart, Fintype.sum_bool, dotProduct, Fintype.sum_prod_type, q,
      ← sum_add_distrib]
    refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp_all; ring
  have hρ : ∀ m m' : C × Y → ℚ, recordLaw ρ m = recordLaw ρ m' ↔
      ∀ t y, ∑ c with τ c = t, m (c, y) = ∑ c with τ c = t, m' (c, y) := by
    intro m m'
    have : ∀ (m : C × Y → ℚ) t y, recordLaw ρ m (t, y) = ∑ c with τ c = t, m (c, y) := by
      intro m t y
      rw [recordLaw_apply, Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : τ c = t <;> simp [ρ, h]
    simp only [funext_iff, Prod.forall, this]
  constructor
  · intro h c c' e
    obtain ⟨y⟩ := ‹Nonempty Y›
    have h := h fun x _ => x
    have := (recordLaw_determines_iff Set.univ ρ (q fun x _ => x)).1
      (fun m m' hm hm' _ _ hL => by
        have := h m m' hm hm' ((hρ m m').1 hL)
        rwa [hq, hq] at this)
      (c, y) trivial (c', y) trivial (by simp [ρ, e])
    simpa [q] using this
  · intro h Q m m' hm hm' hL
    rw [hq, hq]
    refine (recordLaw_determines_iff Set.univ ρ (q Q)).2 ?_ m m' hm hm' (by simp) (by simp)
      ((hρ m m').2 hL)
    rintro ⟨c, y⟩ _ ⟨c', y'⟩ _ e
    obtain ⟨e1, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    simp only [q, h c c' e1]

end Exposure

end Cascade.Records.Determination
