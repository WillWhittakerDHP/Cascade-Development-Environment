import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Views
import COMMISSIONS.«B3-A13».state.Bridge
import Mathlib.Data.Set.Card

/-!
# RR-15 critic-1: review probe for the B3-A13 cards

Copied verbatim (declarations) by RR-17 critic-3 from lab/critic-rr15-state-change c658d5e
(COMMISSIONS/B3-A13/state/ReviewProbeRR15.lean, sha256 addb3bc8...) to re-elaborate the cited
Views declarations on the current build.  Only the Views section is kept.
-/

set_option autoImplicit false

namespace B3A13.Views

theorem intended_not_injective {W : Type} [DecidableEq W] (a b c : W) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : W) : ¬ Function.Injective (fun w : W => decide (w = k)) := by
  intro hk
  by_cases ha : a = k
  · subst ha
    exact hbc (hk (by simp [Ne.symm hab, Ne.symm hac]))
  · by_cases hb : b = k
    · subst hb
      exact hac (hk (by simp [hab, Ne.symm hbc]))
    · exact hab (hk (by simp [ha, hb]))

/-- A Boolean view isolates at most one point of a set with at least three points. -/
theorem bool_isolates_unique {W ι : Type} (S : Set W) (v : ι → W → Bool) (h3 : 2 < S.ncard)
    (i : ι) (x y : W) (hx : x ∈ S) (hy : y ∈ S)
    (hix : ∀ w' ∈ S, v i w' = v i x → w' = x) (hiy : ∀ w' ∈ S, v i w' = v i y → w' = y) :
    x = y := by
  by_contra hxy
  have hvxy : v i x ≠ v i y := fun e => hxy (hiy x hx e)
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {x, y} := fun z hz => by
      by_cases e : z = x
      · exact Or.inl e
      · exact Or.inr (hno z hz e)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({x, y} : Set W).ncard ≤ 2 := by
      have := Set.ncard_insert_le x ({y} : Set W)
      rw [Set.ncard_singleton] at this
      exact this
    omega
  rcases Bool.eq_false_or_eq_true (v i z) with hz1 | hz1 <;>
  rcases Bool.eq_false_or_eq_true (v i x) with hx1 | hx1 <;>
  rcases Bool.eq_false_or_eq_true (v i y) with hy1 | hy1 <;>
  first
  | exact hvxy (hx1.trans hy1.symm)
  | exact hzx (hix z hz (hz1.trans hx1.symm))
  | exact hzy (hiy z hz (hz1.trans hy1.symm))

/-- **Boolean separation costs `|S|` readings once `|S| ≥ 3`.** -/
theorem bool_separates_card {W ι : Type} [Finite ι] (S : Set W) (v : ι → W → Bool)
    (h3 : 2 < S.ncard) (h : Separates S (L := fun _ => Bool) v) : S.ncard ≤ Nat.card ι := by
  have hiso := (separates_iff_isolating (L := fun _ => Bool) S v).mp h
  choose c hc using hiso
  have hinj : Function.Injective (fun w : S => c w.1 w.2) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    simp only at e
    have hy' := hc y hy
    rw [← e] at hy'
    exact Subtype.ext (bool_isolates_unique S v h3 (c x hx) x y hx hy (hc x hx) hy')
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

end B3A13.Views

#print axioms B3A13.Views.intended_not_injective
#print axioms B3A13.Views.bool_separates_card
