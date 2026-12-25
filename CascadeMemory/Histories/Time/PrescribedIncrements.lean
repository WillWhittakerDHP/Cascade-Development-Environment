import CascadeMemory.Histories.Time.CoupledHistories
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Parts whose change is prescribed, bound to one another

A behaviour follows `g` if it changes over every span as `g` does (`IntervalLaw.along`): it is `g` up to a constant
(`along_adm_iff`).  So its start fixes it, and an uneventful history has the prescribed change
(`exists_hist_along_iff`).

Let `a ≤ c`.  Two such parts, bound by a condition `C` on their values, have a joint uneventful history over `[a, c]`
from given values exactly when `C` holds at every instant of the two prescribed courses
(`exists_hist_couple_along_iff`).  If the parts are bound to be equal, this says that they start at one value and that
`g₁` and `g₂` differ by a constant on `[a, c]` (`exists_hist_equal_along_iff`).

For continuous `g₁` and `g₂`, let the prescribed courses from a common value agree at the instants of a set `E` that
contains `a`.  This always gives a joint history of equal parts exactly when `[a, c]` lies in the closure of `E`
(`agreement_on_suffices_iff_dense`).  So for `a < c` agreement at finitely many instants, the two ends included, is not
enough (`agreement_on_finite_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

section Along
variable {T E F O : Type*} [LinearOrder T] [AddCommGroup E] [AddCommGroup F]

/-- The behaviour changes from the start of the interval to each of its instants as `g` does. -/
def IntervalLaw.along (g : T → E) : IntervalLaw T E where
  Adm a b p := ∀ t, a ≤ t → t ≤ b → p t = p a + (g t - g a)
  ext h hp t h1 h2 := by rw [← h t h1 h2, ← h _ le_rfl (h1.trans h2), hp t h1 h2]
  glue hab _ h₁ h₂ t h1 h2 := (le_total t _).elim (h₁ t h1) fun h => by rw [h₂ t h h2, h₁ _ hab le_rfl]; abel
  mono h1 h2 h3 hp t ht1 ht2 := by rw [hp t (h1.trans ht1) (ht2.trans h3), hp _ h1 (h2.trans h3)]; abel

theorem IntervalLaw.along_adm_iff {g : T → E} {a b : T} {p : T → E} :
    (along g).Adm a b p ↔ ∃ v, ∀ t, a ≤ t → t ≤ b → p t = v + g t := by
  constructor
  · exact fun h => ⟨p a - g a, fun t h1 h2 => by rw [h t h1 h2]; abel⟩
  · rintro ⟨v, h⟩ t h1 h2
    rw [h t h1 h2, h a le_rfl (h1.trans h2)]; abel

/-- Every value is formed, and the segments follow `g`. -/
def SegmentLaw.along (g : T → E) : SegmentLaw T E where
  L := .along g
  Φ _ := True
  formed _ _ _ _ := trivial
  unit a _ _ t h1 h2 := by rw [h2.antisymm h1]; simp

theorem exists_hist_along_iff {g : T → E} {Ev : O → E → E → Prop} {a c : T} {x y : E} :
    (∃ h : Hist (.along g) Ev a c x y, h.ops = []) ↔ a ≤ c ∧ y = x + (g c - g a) := by
  rw [exists_hist_nil_iff]
  refine and_congr_right fun hac => ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact hp c hac le_rfl
  · rintro rfl
    exact ⟨fun t => x + (g t - g a), fun t _ _ => by simp, by simp, rfl⟩

theorem exists_hist_couple_along_iff {g₁ : T → E} {g₂ : T → F} {C : E → F → Prop} {Ev : O → E × F → E × F → Prop}
    {a c : T} {x y : E × F} :
    (∃ h : Hist (.couple (.along g₁) (.along g₂) C) Ev a c x y, h.ops = []) ↔
      a ≤ c ∧ (∀ t ∈ Icc a c, C (x.1 + (g₁ t - g₁ a)) (x.2 + (g₂ t - g₂ a))) ∧
        y = (x.1 + (g₁ c - g₁ a), x.2 + (g₂ c - g₂ a)) := by
  rw [exists_hist_nil_iff]
  refine and_congr_right fun hac => ⟨?_, ?_⟩
  · rintro ⟨p, ⟨⟨h₁, h₂⟩, hC⟩, rfl, rfl⟩
    refine ⟨fun t ht => ?_, Prod.ext (h₁ c hac le_rfl) (h₂ c hac le_rfl)⟩
    have e₁ : (p t).1 = _ := h₁ t ht.1 ht.2
    have e₂ : (p t).2 = _ := h₂ t ht.1 ht.2
    exact e₁ ▸ e₂ ▸ hC t ht.1 ht.2
  · rintro ⟨hC, rfl⟩
    exact ⟨fun t => (x.1 + (g₁ t - g₁ a), x.2 + (g₂ t - g₂ a)),
      ⟨⟨fun t _ _ => by simp, fun t _ _ => by simp⟩, fun t h1 h2 => hC t ⟨h1, h2⟩⟩, by simp, rfl⟩

theorem exists_hist_equal_along_iff {g₁ g₂ : T → E} {Ev : O → E × E → E × E → Prop} {a c : T} {x : E × E} :
    (∃ y, ∃ h : Hist (.couple (.along g₁) (.along g₂) (· = ·)) Ev a c x y, h.ops = []) ↔
      a ≤ c ∧ x.1 = x.2 ∧ ∀ t ∈ Icc a c, g₁ t - g₂ t = g₁ a - g₂ a := by
  simp only [exists_hist_couple_along_iff, exists_and_left, exists_eq, and_true]
  refine and_congr_right fun hac => ⟨fun h => ?_, ?_⟩
  · have hx : x.1 = x.2 := by simpa using h a ⟨le_rfl, hac⟩
    refine ⟨hx, fun t ht => ?_⟩
    have := h t ht
    rw [hx, add_right_inj] at this
    exact sub_eq_sub_iff_sub_eq_sub.2 this
  · rintro ⟨hx, h⟩ t ht
    rw [hx, sub_eq_sub_iff_sub_eq_sub.1 (h t ht)]

end Along

section Instants
variable {O : Type*} {Ev : O → ℝ × ℝ → ℝ × ℝ → Prop} {a c : ℝ} {E : Set ℝ}

theorem agreement_on_suffices_iff_dense (hac : a ≤ c) (ha : a ∈ E) :
    (∀ g₁ g₂ : ℝ → ℝ, Continuous g₁ → Continuous g₂ → ∀ x : ℝ,
        (∀ t ∈ E, x + (g₁ t - g₁ a) = x + (g₂ t - g₂ a)) →
          ∃ y, ∃ h : Hist (.couple (.along g₁) (.along g₂) (· = ·)) Ev a c (x, x) y, h.ops = []) ↔
      Icc a c ⊆ closure E := by
  simp only [exists_hist_equal_along_iff, hac, true_and, add_right_inj]
  constructor
  · intro H t ht
    have := H (fun s => Metric.infDist s E) (fun _ => 0) (Metric.continuous_infDist_pt E) continuous_const 0
      (fun s hs => by simp [Metric.infDist_zero_of_mem hs, Metric.infDist_zero_of_mem ha]) t ht
    rw [Metric.mem_closure_iff_infDist_zero ⟨a, ha⟩]
    simpa [Metric.infDist_zero_of_mem ha] using this
  · intro H g₁ g₂ h₁ h₂ _ h t ht
    exact closure_minimal (t := {t | g₁ t - g₂ t = g₁ a - g₂ a})
      (fun s hs => sub_eq_sub_iff_sub_eq_sub.2 (h s hs)) (isClosed_eq (h₁.sub h₂) continuous_const) (H ht)

theorem agreement_on_finite_not_enough (hac : a < c) (hE : E.Finite) :
    ∃ g₁ g₂ : ℝ → ℝ, Continuous g₁ ∧ Continuous g₂ ∧ (∀ t ∈ E, g₁ t - g₁ a = g₂ t - g₂ a) ∧
      ∀ x y, ¬ ∃ h : Hist (.couple (.along g₁) (.along g₂) (· = ·)) Ev a c x y, h.ops = [] := by
  have hE' := hE.insert a
  have hn : ¬ Icc a c ⊆ closure (insert a E) := by
    rw [hE'.isClosed.closure_eq]
    exact fun h => Icc_infinite hac (hE'.subset h)
  rw [← agreement_on_suffices_iff_dense (Ev := Ev) hac.le (mem_insert a E)] at hn
  push Not at hn
  obtain ⟨g₁, g₂, h₁, h₂, x, h, hno⟩ := hn
  refine ⟨g₁, g₂, h₁, h₂, fun t ht => add_left_cancel (h t (mem_insert_of_mem a ht)), fun x' y' H => ?_⟩
  obtain ⟨-, -, hc⟩ := exists_hist_equal_along_iff.1 ⟨y', H⟩
  obtain ⟨y, k, hk⟩ := (exists_hist_equal_along_iff (Ev := Ev) (x := (x, x))).2 ⟨hac.le, rfl, hc⟩
  exact hno y k hk

end Instants

end Cascade.Histories.Time
