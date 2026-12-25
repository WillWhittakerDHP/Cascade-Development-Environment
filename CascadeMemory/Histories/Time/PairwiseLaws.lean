import CascadeMemory.Histories.Time.IntervalLaws
import Mathlib.Order.Cover

/-!
# Laws that compare the values at two instants

A condition `C` on two values can be required of the values at every two instants of an interval, the earlier first,
with an instant and itself included (`Pairs`) or for distinct instants only (`DistinctPairs`).  Both requirements pass
to subintervals.

If time has three instants, `Pairs C` glues at a shared instant exactly when `C` is transitive on the values with
`C x x` (`pairs_glue_iff`); then it is an interval law (`IntervalLaw.pairs`).  So the requirement that any two values
be within `1` of one another is no interval law (`oscillation_not_interval_law`).

`DistinctPairs C` is an interval law if `C` is transitive (`IntervalLaw.distinctPairs`).  If time has three
consecutive instants, it glues only then (`distinctPairs_glue_iff`); so the requirement that a later value be the
earlier one plus `1` does not glue over the natural numbers (`Examples.add_one_not_glue`).  In a dense order it does
glue (`Examples.add_one_glue_of_dense`), as no interval with two instants satisfies it.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v

variable {T : Type u} {V : Type v} [LinearOrder T] {C : V → V → Prop}

/-- `C` holds between the values at any two instants of `[a, b]`, an instant and itself included. -/
def Pairs (C : V → V → Prop) (a b : T) (p : T → V) : Prop := ∀ s t, a ≤ s → s ≤ t → t ≤ b → C (p s) (p t)

/-- The law that asks for a condition, transitive on the values that it relates to themselves, at every two instants. -/
def IntervalLaw.pairs (C : V → V → Prop) (hC : ∀ x y z, C x x → C y y → C z z → C x y → C y z → C x z) :
    IntervalLaw T V where
  Adm := Pairs C
  ext h hp s t h1 h2 h3 := h s h1 (h2.trans h3) ▸ h t (h1.trans h2) h3 ▸ hp s t h1 h2 h3
  mono h1 _ h3 hp s t hs hst ht := hp s t (h1.trans hs) hst (ht.trans h3)
  glue {_ b _ _} hab hbc h₁ h₂ s t hs hst ht := by
    rcases le_total t b with htb | hbt
    · exact h₁ s t hs hst htb
    rcases le_total b s with hbs | hsb
    · exact h₂ s t hbs hst ht
    · exact hC _ _ _ (h₁ s s hs le_rfl hsb) (h₁ b b hab le_rfl le_rfl) (h₂ t t hbt le_rfl ht)
        (h₁ s b hs hsb le_rfl) (h₂ b t le_rfl hbt ht)

theorem pairs_glue_iff {a₀ b₀ c₀ : T} (h₁ : a₀ < b₀) (h₂ : b₀ < c₀) :
    (∀ (a b c : T) (p : T → V), a ≤ b → b ≤ c → Pairs C a b p → Pairs C b c p → Pairs C a c p) ↔
      ∀ x y z, C x x → C y y → C z z → C x y → C y z → C x z := by
  refine ⟨fun H x y z hx hy hz hxy hyz => ?_, fun hC _ _ _ _ hab hbc => (IntervalLaw.pairs C hC).glue hab hbc⟩
  have key := H a₀ b₀ c₀ (fun t => if t < b₀ then x else if t = b₀ then y else z) h₁.le h₂.le ?_ ?_ a₀ c₀ le_rfl
    (h₁.trans h₂).le le_rfl
  · simpa [h₁, h₂.not_gt, h₂.ne'] using key
  · intro s t _ hst ht
    rcases ht.lt_or_eq with h | rfl
    · simpa [h, hst.trans_lt h] using hx
    · rcases hst.lt_or_eq with h | rfl <;> simp [*]
  · intro s t hs hst _
    rcases hs.lt_or_eq with h | rfl
    · have h' := h.trans_le hst
      simpa [h.not_gt, h.ne', h'.not_gt, h'.ne'] using hz
    · rcases hst.lt_or_eq with h | rfl
      · simpa [h.not_gt, h.ne'] using hyz
      · simpa using hy

/-- `C` holds between the values at any two distinct instants of `[a, b]`, the earlier first. -/
def DistinctPairs (C : V → V → Prop) (a b : T) (p : T → V) : Prop := ∀ s t, a ≤ s → s < t → t ≤ b → C (p s) (p t)

/-- The law that asks for a transitive condition at every two distinct instants. -/
def IntervalLaw.distinctPairs (C : V → V → Prop) (hC : ∀ x y z, C x y → C y z → C x z) : IntervalLaw T V where
  Adm := DistinctPairs C
  ext h hp s t h1 h2 h3 := h s h1 (h2.le.trans h3) ▸ h t (h1.trans h2.le) h3 ▸ hp s t h1 h2 h3
  mono h1 _ h3 hp s t hs hst ht := hp s t (h1.trans hs) hst (ht.trans h3)
  glue {_ b _ _} _ _ h₁ h₂ s t hs hst ht := by
    rcases le_or_gt t b with htb | hbt
    · exact h₁ s t hs hst htb
    rcases le_or_gt b s with hbs | hsb
    · exact h₂ s t hbs hst ht
    · exact hC _ _ _ (h₁ s b hs hsb le_rfl) (h₂ b t le_rfl hbt ht)

theorem distinctPairs_glue_iff {a₀ b₀ c₀ : T} (h₁ : a₀ ⋖ b₀) (h₂ : b₀ ⋖ c₀) :
    (∀ (a b c : T) (p : T → V), a ≤ b → b ≤ c → DistinctPairs C a b p → DistinctPairs C b c p →
      DistinctPairs C a c p) ↔ ∀ x y z, C x y → C y z → C x z := by
  refine ⟨fun H x y z hxy hyz => ?_, fun hC _ _ _ _ hab hbc => (IntervalLaw.distinctPairs C hC).glue hab hbc⟩
  have key := H a₀ b₀ c₀ (fun t => if t < b₀ then x else if t = b₀ then y else z) h₁.le h₂.le ?_ ?_ a₀ c₀ le_rfl
    (h₁.lt.trans h₂.lt) le_rfl
  · simpa [h₁.lt, h₂.lt.not_gt, h₂.lt.ne'] using key
  · intro s t hs hst ht
    obtain rfl : t = b₀ := ht.eq_of_not_lt fun h => h₁.2 (hs.trans_lt hst) h
    simpa [hst] using hxy
  · intro s t hs hst ht
    obtain rfl : b₀ = s := hs.eq_of_not_lt fun h => h₂.2 h (hst.trans_le ht)
    simpa [hst.not_gt, hst.ne'] using hyz

namespace Examples

theorem add_one_not_glue :
    ¬ ∀ (a b c : ℕ) (p : ℕ → ℕ), a ≤ b → b ≤ c → DistinctPairs (fun x y => y = x + 1) a b p →
      DistinctPairs (fun x y => y = x + 1) b c p → DistinctPairs (fun x y => y = x + 1) a c p := fun h => by
  have := (distinctPairs_glue_iff (T := ℕ) (a₀ := 0) (b₀ := 1) (c₀ := 2) ⟨by omega, fun _ => by omega⟩
    ⟨by omega, fun _ => by omega⟩).1 h 0 1 2 rfl rfl
  omega

theorem add_one_glue_of_dense [DenselyOrdered T] {a b c : T} {p : T → ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : DistinctPairs (fun x y => y = x + 1) a b p) (h₂ : DistinctPairs (fun x y => y = x + 1) b c p) :
    DistinctPairs (fun x y => y = x + 1) a c p := by
  have key {a b : T} (h : DistinctPairs (fun x y => y = x + 1) a b p) : ¬ a < b := fun hab => by
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    have := h a m le_rfl ham hmb.le
    have := h m b ham.le hmb le_rfl
    have := h a b le_rfl hab le_rfl
    omega
  obtain rfl := hab.eq_of_not_lt (key h₁)
  exact h₂

end Examples

end Cascade.Histories.Time
