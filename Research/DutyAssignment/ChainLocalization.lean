import Mathlib.Tactic.Common
import Mathlib.Order.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Duty assignment IV: localizing a failure along a chain (B056, item 4)

A chain of stages `P 0, P 1, …, P n` (propositions about one history); link `i` (for `i < n`) is
`P i → P (i+1)`.  Some links are *assigned* (a component carries the duty that the link hold).

* `thermostat`, `compose3` : the four-stage instance (demand, signal, relay, heat) done by hand.
* `chain_holds` : all links holding carries `P 0` to `P n`.
* `exists_failing_link` : `P 0 ∧ ¬ P n` gives a failing link.
* `localize` : if every assigned link holds, some unassigned link fails.
* `all_assigned_breach` : if every link is assigned, a failure is a breach of some assigned duty.
* `thermostat_of_localize` : the thermostat as a corollary of `localize`.
* `subdivide_sound` : two sub-duties through an intermediate stage imply the composite duty.
* `Subdivision.*` : a finite witness that, once a link is subdivided and only one sub-link is
  assigned, a failure of the composite need breach no assigned duty, although the undivided
  assigned link would have been breached.
* `localize_hist` : the same localization for predicates on histories, pointwise.
-/

set_option autoImplicit false

namespace Duty.Chain

/-- Thermostat: demand `D` should produce signal `S`; relay `R` should produce heat `Hh`.  If both
assigned links hold, demand is present and no heat follows, the signal was sent and the relay did
not act: the unassigned link `S → R` failed. -/
theorem thermostat {D S R Hh : Prop} (hDS : D → S) (hRH : R → Hh) (hD : D) (hH : ¬ Hh) :
    S ∧ ¬ R :=
  ⟨hDS hD, fun hR => hH (hRH hR)⟩

/-- Composition of the three thermostat links. -/
theorem compose3 {D S R Hh : Prop} : (D → S) ∧ (S → R) ∧ (R → Hh) → (D → Hh) :=
  fun ⟨h1, h2, h3⟩ hD => h3 (h2 (h1 hD))

/-- All links holding carries the first stage to the last. -/
theorem chain_holds (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hl : ∀ i < n, P i → P (i + 1)) : P n := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    exact hl k (Nat.lt_succ_self k) (ih fun i hi => hl i (Nat.lt_succ_of_lt hi))

/-- If the first stage holds and the last fails, some link fails. -/
theorem exists_failing_link (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  by_contra hc
  push Not at hc
  exact hn (chain_holds P n h0 hc)

/-- **Localization.** If the first stage holds, the last fails and every assigned link holds, then
some unassigned link fails. -/
theorem localize (P : ℕ → Prop) (assigned : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n)
    (hasg : ∀ i < n, assigned i → P i → P (i + 1)) :
    ∃ i < n, ¬ assigned i ∧ P i ∧ ¬ P (i + 1) := by
  obtain ⟨i, hi, hPi, hPi1⟩ := exists_failing_link P n h0 hn
  exact ⟨i, hi, fun ha => hPi1 (hasg i hi ha hPi), hPi, hPi1⟩

/-- **Every link assigned.** A failure of the whole is a breach of some assigned duty. -/
theorem all_assigned_breach (P : ℕ → Prop) (assigned : ℕ → Prop) (n : ℕ)
    (hall : ∀ i < n, assigned i) (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, assigned i ∧ P i ∧ ¬ P (i + 1) := by
  obtain ⟨i, hi, hPi, hPi1⟩ := exists_failing_link P n h0 hn
  exact ⟨i, hi, hall i hi, hPi, hPi1⟩

/-- Localization for predicates on histories: at a history `h` where the chain starts and does not
finish and every assigned link holds, some unassigned link fails at `h`. -/
theorem localize_hist {H : Type*} (P : ℕ → Set H) (assigned : ℕ → Prop) (n : ℕ) (h : H)
    (h0 : h ∈ P 0) (hn : h ∉ P n) (hasg : ∀ i < n, assigned i → h ∈ P i → h ∈ P (i + 1)) :
    ∃ i < n, ¬ assigned i ∧ h ∈ P i ∧ h ∉ P (i + 1) :=
  localize (fun k => h ∈ P k) assigned n h0 hn hasg

/-- The thermostat chain `D, S, R, Hh`. -/
def thermoChain (D S R Hh : Prop) : ℕ → Prop
  | 0 => D
  | 1 => S
  | 2 => R
  | _ => Hh

/-- The thermostat as a corollary of `localize`, with links `0` and `2` assigned. -/
theorem thermostat_of_localize {D S R Hh : Prop} (hDS : D → S) (hRH : R → Hh) (hD : D)
    (hH : ¬ Hh) : S ∧ ¬ R := by
  obtain ⟨i, hi, hna, hPi, hPi1⟩ := localize (thermoChain D S R Hh) (fun i => i ≠ 1) 3 hD hH
    (by
      intro i hi ha
      interval_cases i
      · exact hDS
      · exact absurd rfl ha
      · exact hRH)
  interval_cases i
  · exact absurd (by decide) hna
  · exact ⟨hPi, hPi1⟩
  · exact absurd (by decide) hna

/-- Subdividing a link: the two sub-duties imply the composite duty. -/
theorem subdivide_sound {A Q B : Prop} (h1 : A → Q) (h2 : Q → B) : A → B :=
  fun hA => h2 (h1 hA)

namespace Subdivision

/-- The coarse chain: one link, `True → False`. -/
def coarse : ℕ → Prop := fun k => k = 0

/-- The refined chain: `True → False → False`; the original link is split at stage `1`. -/
def fine : ℕ → Prop := fun k => k = 0

/-- The refined chain has the same endpoints as the coarse one (stage `2` of the fine chain is
stage `1` of the coarse). -/
theorem endpoints : (fine 0 ↔ coarse 0) ∧ (fine 2 ↔ coarse 1) := by
  simp [fine, coarse]

/-- In the coarse chain with its single link assigned, the failure is a breach of that duty. -/
theorem coarse_breach : ∃ i < 1, (fun _ => True) i ∧ coarse i ∧ ¬ coarse (i + 1) :=
  all_assigned_breach coarse (fun _ => True) 1 (fun _ _ => trivial) rfl (by simp [coarse])

/-- In the refined chain only the second sub-link (`1 → 2`) is assigned, and it holds. -/
theorem fine_assigned_hold : ∀ i < 2, i = 1 → fine i → fine (i + 1) := by
  rintro i - rfl h; simp [fine] at h

/-- The composite still fails: start holds, end fails. -/
theorem fine_fails : fine 0 ∧ ¬ fine 2 := by simp [fine]

/-- No assigned duty of the refined chain is breached. -/
theorem fine_no_breach : ¬ ∃ i < 2, i = 1 ∧ fine i ∧ ¬ fine (i + 1) := by
  rintro ⟨i, -, rfl, h, -⟩; simp [fine] at h

/-- The failure is located at the unassigned first sub-link. -/
theorem fine_unassigned_fails : ∃ i < 2, ¬ i = 1 ∧ fine i ∧ ¬ fine (i + 1) :=
  localize fine (· = 1) 2 fine_fails.1 fine_fails.2 fine_assigned_hold

end Subdivision

end Duty.Chain
