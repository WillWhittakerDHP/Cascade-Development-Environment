import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import CascadeMemory.Settling.Remedies.ReportSufficiency
import Mathlib

/-!
# How much of the first reading a command needs

One command is chosen from a signal `σ b` of the first reading `b`; everything else arrives later.  The signal suffices
exactly when after each of its values one command separates for all readings with that value (`signalSuffices_iff`), and
some signal with values in `K` suffices exactly when there are commands indexed by `K` of which every reading has one
that separates (`exists_signalSuffices_iff`).  For Holds/Follows a signal suffices exactly when it is not constant on
the menu (`HoldsFollows.signalSuffices_iff_nontrivial`), and the threshold rule works on inexact readings with errors
below `ε` exactly when `ε ≤ 1 / 2` (`HoldsFollows.threshold_tolerates_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y K : Type} {S : Set ℝ}

/-- The signal `σ` of the first reading is enough to choose a command from `S` that precludes `P`.  This is
`Cascade.Settling.Remedies.ReportSuffices` with no further test allowed: see `signalSuffices_iff_reportSuffices`. -/
def SignalSuffices (S : Set ℝ) (P : Hist Y 1 → Prop) (σ : Y → K) : Prop :=
  ∃ f : K → S, ∀ r, Follows (S := S) 1 ((), fun b => f (σ b)) r → ¬ P r

theorem signalSuffices_iff {P : Hist Y 1 → Prop} {σ : Y → K} :
    SignalSuffices S P σ ↔ ∀ k, ∃ u ∈ S, ∀ b, σ b = k → ∀ y, ¬ P (b, u, y) := by
  constructor
  · rintro ⟨f, hf⟩ k
    exact ⟨f k, (f k).2, fun b hb y => hf (b, _, y) ⟨trivial, by subst hb; rfl⟩⟩
  · intro h
    choose f hS hf using h
    refine ⟨fun k => ⟨f k, hS k⟩, ?_⟩
    rintro ⟨b, u, y⟩ ⟨-, rfl⟩
    exact hf _ b rfl y

theorem signalSuffices_iff_reportSuffices {ι O : Type} {P : Hist Y 1 → Prop} {σ : Y → K} (t : ι → Y → O)
    (A : Set ι) :
    SignalSuffices S P σ ↔
      Settling.Remedies.ReportSuffices (fun b (u : S) => ∀ y, ¬ P (b, u.1, y)) t A 0 Set.univ σ := by
  rw [signalSuffices_iff]
  refine forall_congr' fun k => ⟨?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨.done ⟨u, hu⟩, trivial, fun b hb => h b hb.2⟩
  · rintro ⟨s, hw, hs⟩
    cases s with
    | done u => exact ⟨u.1, u.2, fun b hb => hs b ⟨trivial, hb⟩⟩
    | ask i k => exact hw.elim

theorem exists_signalSuffices_iff {P : Hist Y 1 → Prop} :
    (∃ σ : Y → K, SignalSuffices S P σ) ↔ ∃ c : K → S, ∀ b, ∃ k, ∀ y, ¬ P (b, (c k).1, y) := by
  constructor
  · rintro ⟨σ, f, hf⟩
    exact ⟨f, fun b => ⟨σ b, fun y => hf (b, _, y) ⟨trivial, rfl⟩⟩⟩
  · rintro ⟨c, hc⟩
    choose σ hσ using hc
    refine ⟨σ, c, ?_⟩
    rintro ⟨b, u, y⟩ ⟨-, rfl⟩
    exact hσ b y

namespace HoldsFollows

theorem signalSuffices_iff_nontrivial {σ : ℝ → K} :
    SignalSuffices S E σ ↔ (σ '' S).Nontrivial := by
  have good (u b : ℝ) : (∀ y, ¬ E (b, u, y)) ↔ b ≠ u :=
    ⟨fun h e => h b ⟨rfl, e⟩, fun h y hy => h (hy.1.symm.trans hy.2)⟩
  rw [signalSuffices_iff]
  constructor
  · intro h
    obtain ⟨v, hv, -⟩ := h (σ 0)
    obtain ⟨u, hu, H⟩ := h (σ v)
    exact ⟨σ u, ⟨u, hu, rfl⟩, σ v, ⟨v, hv, rfl⟩, fun e => (good u u).1 (H u e) rfl⟩
  · intro h k
    obtain ⟨_, ⟨u, hu, rfl⟩, hk⟩ := h.exists_ne k
    exact ⟨u, hu, fun b hb => (good u b).2 fun e => hk (e ▸ hb)⟩

theorem threshold_tolerates_iff {ε : ℝ} :
    (∀ b b' y : ℝ, |b' - b| < ε → ¬ E (b, (threshold.2 b').1, y)) ↔ ε ≤ 1 / 2 := by
  have val (b' : ℝ) : (threshold.2 b').1 = if b' ≤ 1 / 2 then 1 else 0 := rfl
  constructor
  · intro h
    by_contra hε
    refine h 1 (1 / 2) 1 (by norm_num [abs_lt]; linarith) ?_
    rw [val, if_pos le_rfl]
    exact ⟨rfl, rfl⟩
  · rintro hε b b' y hb ⟨h, h'⟩
    change y = b at h
    change y = (threshold.2 b').1 at h'
    rw [abs_lt] at hb
    rw [val] at h'
    split_ifs at h' <;> linarith

end HoldsFollows

end Cascade.Inquiry.CommonExperiment.Affine
