import CascadeMemory.Histories.Edits.EvaluationData

/-!
# Correcting a dated rule

Rules are dated entries, and the rule in force at a date is the latest one entered for that date or an earlier one
(`InForce`).  Correcting the entry for `t₀` replaces the rule in force at the dates which that entry governs and at no
other date (`inForce_correct`).  The answer as of `t` is what the rule in force at `t` gives at `t` (`AsOf`); the
correction changes it exactly when the entry governs `t` and the old and the new rule give different answers there
(`asOf_correct_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.DatedRules

variable {T R O : Type} [LinearOrder T]

/-- The entry for `t₀` is the latest one for a date up to `t`. -/
def Governs (e : T → Option R) (t₀ t : T) : Prop := t₀ ≤ t ∧ ∀ s ∈ Set.Ioc t₀ t, e s = none

/-- `r` is in force at `t` under the dated entries `e`. -/
def InForce (e : T → Option R) (t : T) (r : R) : Prop := ∃ t₀, e t₀ = some r ∧ Governs e t₀ t

theorem inForce_iff {e : T → Option R} {t₀ t : T} {r : R} (h : e t₀ = some r) (hg : Governs e t₀ t) (x : R) :
    InForce e t x ↔ x = r := by
  constructor
  · rintro ⟨s, hs, hst, hg'⟩
    rcases lt_trichotomy s t₀ with hlt | rfl | hlt
    · rw [hg' t₀ ⟨hlt, hg.1⟩] at h; cases h
    · exact Option.some.inj (hs.symm.trans h)
    · rw [hg.2 s ⟨hlt, hst⟩] at hs; cases hs
  · rintro rfl; exact ⟨t₀, h, hg⟩

theorem inForce_correct (e : T → Option R) {t₀ t : T} {r : R} (r' : R) (h : e t₀ = some r) (x : R) :
    InForce (Function.update e t₀ (some r')) t x ↔
      (Governs e t₀ t ∧ x = r') ∨ (¬ Governs e t₀ t ∧ InForce e t x) := by
  have hnone (s : T) : Function.update e t₀ (some r') s = none ↔ e s = none := by
    by_cases hs : s = t₀
    · subst hs; simp [h]
    · rw [Function.update_of_ne hs]
  have hG (s : T) : Governs (Function.update e t₀ (some r')) s t ↔ Governs e s t := by simp only [Governs, hnone]
  by_cases hg : Governs e t₀ t
  · simpa [hg] using inForce_iff (Function.update_self t₀ (some r') e) ((hG t₀).2 hg) x
  · simp only [hg, false_and, not_false_eq_true, true_and, false_or, InForce, hG]
    refine exists_congr fun s => and_congr_left fun hs => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hg hs)]

/-- `o` is the answer as of `t`: what the rule in force at `t` gives at `t`. -/
def AsOf (ans : R → T → O) (e : T → Option R) (t : T) (o : O) : Prop := ∃ r, InForce e t r ∧ ans r t = o

theorem asOf_correct_iff (ans : R → T → O) (e : T → Option R) {t₀ : T} {r : R} (r' : R) (h : e t₀ = some r) (t : T) :
    AsOf ans (Function.update e t₀ (some r')) t ≠ AsOf ans e t ↔ Governs e t₀ t ∧ ans r t ≠ ans r' t := by
  by_cases hg : Governs e t₀ t
  · have h1 : AsOf ans (Function.update e t₀ (some r')) t = (ans r' t = ·) := by
      funext o; simp [AsOf, inForce_correct e r' h, hg]
    have h2 : AsOf ans e t = (ans r t = ·) := by funext o; simp [AsOf, inForce_iff h hg]
    rw [h1, h2]
    simp only [hg, true_and, ne_eq, not_iff_not]
    exact ⟨fun h => (congrFun h (ans r' t)).mp rfl, fun h => by rw [h]⟩
  · have : AsOf ans (Function.update e t₀ (some r')) t = AsOf ans e t := by
      funext o; simp [AsOf, inForce_correct e r' h, hg]
    simp [this, hg]

end Cascade.Inquiry.Revision.DatedRules
