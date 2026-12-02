import Cascade.Family
import ASIDyn.Dynamics16.Math.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cascade.Port.G54G55 — an exposed history against its hidden witnesses (first-draft gap G 16a)

DRAFT for the Book III continuation.  No `sorry`, no new axiom.  Standalone: checked with
`cd current/lean && lake env lean PortG54G55.lean`.

Imports.  `Cascade.Family` (answer fields, `restrict`), Mathlib tactics, and ONE historical module that the Book III
project already carries byte for byte, `ASIDyn.Dynamics16.Math.Duration` (`Dur`, `dur`, `AtLeast`), because the
readout under test in G54 is a duration in exactly that sense (`Hist.TimeIn`).  `BookIII/Time/Threshold.lean` imports
the same module.  Section 1 uses `Cascade.Family` only.

## What is restated

Generalization54 and Generalization55 each prove an answer on an EXPOSED witness (a word whose piece profiles are
written out) of a statement whose own witness is hidden behind `∃`, and each records that the exposed witness is
"not shown to be" the hidden one.  The question of gap G 16a is when the answer may nevertheless be attributed to
the hidden witness.

* §1 (general).  `Over Γ expose x` is the family of hidden witnesses over one exposed value.  A readout `q` is
  *determined on the exposed data* (`DeterminedOnExposed`: on every inhabited fibre the answer field is one value,
  `Field.Determined`) iff it is *constant across the hidden witnesses over each exposed value* (`ConstOver`):
  `determinedOnExposed_iff_constOver`.  Equivalently `q` is a function of the exposed data
  (`readsFromExposed_iff_constOver`), and it fails exactly when some fibre is `Field.Underdetermined`
  (`not_constOver_iff`).  Exposing more keeps a determined readout determined (`ConstOver.of_refines`); the answer of
  one known witness may be attributed to every hidden one iff its fibre is determined (`attribute_iff`).

* §2 (G54, thermal, the numbers of G41 `ThermalJointLimit` / G54 `ThermalStagedHist`).  Hidden witness: the hot
  reference after the cut, fixed at the cut (`14`) and at the end (`16`), between them only inside the corridor
  `[1/2, 2]` (`SuffixDrive`).  Exposed: the prefix `preJ`, the labels, the stamps `1, 2, 3`, the cut and end
  presents — one exposed value for the whole family.  Readout "time with response `≥ 5/2` and hot reference
  `≤ 31/2` on `[0,4]`":
  - `3/2` on the source's exposed route `vJ` (`12 + t`; G41 `joint_duration`, G54 `handoff_query`);
  - `5/3` on the source's varied witness `vV` (G41 `sufV`, `g34_duration_not_fixed`);
  - NEW here: `1` on `vLo` and `7/4` on `vHi`, and these are the extremes: for EVERY lawful hidden drive the
    time is at least `1` and at most `7/4` (`atLeast_one`, `atLeast_le`).
  So "the duration is at least `τ`" is constant across the hidden witnesses iff `τ ≤ 1` or `7/4 < τ`
  (`atLeast_constOver_iff`); the exact duration is not (`jointDur_underdetermined`,
  `jointDur_not_from_exposed`).  The post-cut side reading `(14, 8/3)` is constant (`cut_side_determined`).

* §3 (G55, bearing, the numbers of G55 `BearingApproach` / G50 `BearingActivation`).  Hidden witness: the drive
  on the approach `[0,2]`, fixed at `0` (`1/2`) and at the junction (`9/2`), corridor `[1,3]` (`ApproachDrive`).
  - Adverse: the settlement (= the reading, with `sep` disclosed correctly) at `t = 3/2` is `7/8` on the bound
    approach `xD` and `1` on `xAlt` (G55 `prefix_profile_not_fixed`): `reading_underdetermined`.
  - Constant: the verdict of the conditioned two-reading decoder at `t = 5/4, 3/2` — and at any two times of
    the approach segment `[1,2]` (`verdict_const`) — is `nw (1,0)` on EVERY lawful hidden approach
    (`verdict_determined`; G50 `seg_recovery`, G55 `reading_cert`), hence so is the first guard
    (`guard_determined`).
  - The constancy is relative to a supplied premise, not to the hidden profile: with the falsely precise
    disclosure `sep (1,0)` the same decoder abstains at the early pair and returns the wrong `nw (1,1)` at the
    late pair `(15/8, 2)` (`wrong_disclosure`; G55 `wrong_identity_bound`).

Not restated: the member-edit machinery (`Handoff`, `StagedElig`, `LReal`, `Hist`).  The families here are the
profile data those objects leave free; that every member is realized as a typed history of the source model is
the content of G41 `sufV_real` / `varied_outer_lawful` and G55 `psAlt_real` and is NOT re-proved here.
-/

set_option autoImplicit false

namespace Cascade.Port.G54G55

open Cascade.Answer Cascade.Family

/-! ## 1. Hidden witnesses over an exposed value -/

section General

variable {H X A : Type}

/-- **The hidden witnesses over one exposed value**: the members of the family whose exposed data is `x`. -/
def Over (Γ : Set H) (expose : H → X) (x : X) : Set H := restrict Γ (fun h => expose h = x)

theorem mem_over {Γ : Set H} {expose : H → X} {x : X} {h : H} : h ∈ Over Γ expose x ↔ h ∈ Γ ∧ expose h = x :=
  Iff.rfl

/-- **Constant across hidden witnesses**: two witnesses with the same exposed data give the same readout. -/
def ConstOver (Γ : Set H) (expose : H → X) (q : H → A) : Prop :=
  ∀ h₁ ∈ Γ, ∀ h₂ ∈ Γ, expose h₁ = expose h₂ → q h₁ = q h₂

/-- **Determined on the exposed data**: over every exposed value that has a witness, the answer field is one
answer. -/
def DeterminedOnExposed (Γ : Set H) (expose : H → X) (q : H → A) : Prop :=
  ∀ x, (Over Γ expose x).Nonempty → ∃ a, Field.Determined (Over Γ expose x) q a

/-- **Read from the exposed data**: the readout is a function of what is exposed. -/
def ReadsFromExposed (Γ : Set H) (expose : H → X) (q : H → A) : Prop :=
  ∃ f : X → A, ∀ h ∈ Γ, q h = f (expose h)

variable {Γ : Set H} {expose : H → X} {q : H → A}

/-- **A readout is determined on the exposed data iff it is constant across the hidden witnesses over each
exposed value.** -/
theorem determinedOnExposed_iff_constOver : DeterminedOnExposed Γ expose q ↔ ConstOver Γ expose q := by
  constructor
  · intro h h₁ hh₁ h₂ hh₂ he
    obtain ⟨a, -, ha⟩ := h (expose h₂) ⟨h₂, mem_over.2 ⟨hh₂, rfl⟩⟩
    exact (ha h₁ (mem_over.2 ⟨hh₁, he⟩)).trans (ha h₂ (mem_over.2 ⟨hh₂, rfl⟩)).symm
  · rintro h x ⟨h₀, hh₀⟩
    obtain ⟨hΓ, rfl⟩ := mem_over.1 hh₀
    exact ⟨q h₀, ⟨h₀, hh₀⟩, fun h' hh' => h h' (mem_over.1 hh').1 h₀ hΓ (mem_over.1 hh').2⟩

/-- The same, as factoring through the exposure. -/
theorem readsFromExposed_iff_constOver [Nonempty A] : ReadsFromExposed Γ expose q ↔ ConstOver Γ expose q := by
  classical
  constructor
  · rintro ⟨f, hf⟩ h₁ hh₁ h₂ hh₂ he
    rw [hf h₁ hh₁, hf h₂ hh₂, he]
  · intro hc
    refine ⟨fun x => if hx : ∃ h, h ∈ Γ ∧ expose h = x then q hx.choose else Classical.arbitrary A,
      fun h hh => ?_⟩
    have hx : ∃ h', h' ∈ Γ ∧ expose h' = expose h := ⟨h, hh, rfl⟩
    show q h = dite _ _ _
    rw [dif_pos hx]
    exact hc h hh _ hx.choose_spec.1 hx.choose_spec.2.symm

/-- **The failure is a realized one**: the readout is not constant iff over some exposed value two hidden
witnesses give different answers. -/
theorem not_constOver_iff : ¬ ConstOver Γ expose q ↔ ∃ x, Field.Underdetermined (Over Γ expose x) q := by
  constructor
  · intro h
    by_contra hno
    refine h fun h₁ hh₁ h₂ hh₂ he => ?_
    by_contra hne
    exact hno ⟨expose h₂, h₁, mem_over.2 ⟨hh₁, he⟩, h₂, mem_over.2 ⟨hh₂, rfl⟩, hne⟩
  · rintro ⟨x, h₁, hh₁, h₂, hh₂, hne⟩ hc
    exact hne (hc h₁ (mem_over.1 hh₁).1 h₂ (mem_over.1 hh₂).1
      ((mem_over.1 hh₁).2.trans (mem_over.1 hh₂).2.symm))

/-- **Exposing more keeps a determined readout determined.**  (The converse fails: §2, where the profile-exposing
route of G54 determines a duration that the statement alone does not.) -/
theorem ConstOver.of_refines {X' : Type} {expose' : H → X'} (g : X' → X)
    (hg : ∀ h ∈ Γ, expose h = g (expose' h)) (hc : ConstOver Γ expose q) : ConstOver Γ expose' q :=
  fun h₁ hh₁ h₂ hh₂ he => hc h₁ hh₁ h₂ hh₂ (by rw [hg h₁ hh₁, hg h₂ hh₂, he])

/-- Exposing the witness itself determines every readout. -/
theorem constOver_id : ConstOver Γ (fun h : H => h) q := fun _ _ _ _ he => congrArg q he

/-- **Attribution.**  The answer read on one known witness `h₀` holds for every hidden witness with the same
exposed data iff the fibre of `h₀` is determined, with that answer. -/
theorem attribute_iff {h₀ : H} (hh₀ : h₀ ∈ Γ) :
    (∀ h ∈ Γ, expose h = expose h₀ → q h = q h₀) ↔ Field.Determined (Over Γ expose (expose h₀)) q (q h₀) :=
  ⟨fun h => ⟨⟨h₀, mem_over.2 ⟨hh₀, rfl⟩⟩, fun h' hh' => h h' (mem_over.1 hh').1 (mem_over.1 hh').2⟩,
    fun h h' hh' he => h.2 h' (mem_over.2 ⟨hh', he⟩)⟩

/-- When the exposure is one value on the whole family (an existential statement with no exposed parameter), the
fibre is the family. -/
theorem over_eq_of_const {x₀ : X} (hx : ∀ h ∈ Γ, expose h = x₀) : Over Γ expose x₀ = Γ := by
  ext h
  exact ⟨fun hh => (mem_over.1 hh).1, fun hh => mem_over.2 ⟨hh, hx h hh⟩⟩

end General

/-! ## 2. Generalization54 (thermal): one exposed handoff, many hidden suffix profiles -/

namespace G54

open ASIMath.Duration

/-- **The hidden witnesses**: hot-reference profiles after the cut.  The presents `zD` (drive `u 2 = 14`) and `yD`
(drive `u 4 = 16`) fix the two ends; between them the thermal context `CT = tctx hot … (1/2) 2` asks only for
the corridor.  (G41 `ThermalJointLimit`: "between them it is constrained only by the context's corridor
`[1/2, 2]`".) -/
def SuffixDrive : Set (ℝ → ℝ) :=
  {v | v 2 = 14 ∧ v 4 = 16 ∧
    ∀ t τ, 2 ≤ t → t ≤ τ → τ ≤ 4 → 1 / 2 * (τ - t) ≤ v τ - v t ∧ v τ - v t ≤ 2 * (τ - t)}

/-- **What is exposed**: the drive at the cut and at the end.  (Prefix `preJ`, labels `[r1, eAlt, r3]` and stamps
`1, 2, 3` are the same for every member and are built into `Reads`.) -/
def expose (v : ℝ → ℝ) : ℝ × ℝ := (v 2, v 4)

theorem expose_const {v : ℝ → ℝ} (hv : v ∈ SuffixDrive) : expose v = (14, 16) :=
  Prod.ext hv.1 hv.2.1

/-- **The readings of the joined word at time `t`** (hot reference `x`, response `σ`): G41's `preJ` on `[0,1]`
and `[1,2]` (`u t = 12 + t`, `s1 t = (12+t)/6`, `s2 t = (14+t)/7`), then the suffix driven by `v`, whose
responses solve the node laws after `eAlt` (`smAlt = (1,6,2)`: `σ = (x+2)/6`) and after `r3`
(`smEnd = (1,7,6)`: `σ = (x+6)/7`).  Both sides of each stamp are read. -/
def Reads (v : ℝ → ℝ) (t x σ : ℝ) : Prop :=
  (0 ≤ t ∧ t ≤ 1 ∧ x = 12 + t ∧ σ = (12 + t) / 6) ∨
  (1 ≤ t ∧ t ≤ 2 ∧ x = 12 + t ∧ σ = (14 + t) / 7) ∨
  (2 ≤ t ∧ t ≤ 3 ∧ x = v t ∧ σ = (v t + 2) / 6) ∨
  (3 ≤ t ∧ t ≤ 4 ∧ x = v t ∧ σ = (v t + 6) / 7)

/-- **G41's joint query `QJ`**: response at least `5/2` while the hot reference is at most `31/2`. -/
def jointTimes (v : ℝ → ℝ) : Set ℝ := {t | ∃ x σ, Reads v t x σ ∧ 5 / 2 ≤ σ ∧ x ≤ 31 / 2}

/-- **The duration readout** on `[0,4]` (the unique value of a Dynamics16 certificate). -/
noncomputable def jointDur (v : ℝ → ℝ) : ℝ := dur (jointTimes v) 0 4

/-- Before the cut the response is below `5/2` on every member (the prefix is exposed). -/
theorem not_joint_before {v : ℝ → ℝ} {t : ℝ} (_h0 : 0 < t) (h2 : t < 2) : t ∉ jointTimes v := by
  rintro ⟨x, σ, hr, hσ, -⟩
  rcases hr with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-! ### The four concrete witnesses -/

/-- The source's exposed route: `A`'s own drive `12 + t` (G41 `sufJ`, G54 `handoff_query`). -/
def vJ (t : ℝ) : ℝ := 12 + t

/-- The source's varied witness (G41 `sufV`): `14 → 29/2 → 16`, slopes `1/2` then `3/2`. -/
noncomputable def vV (t : ℝ) : ℝ := if t ≤ 3 then 14 + (t - 2) / 2 else 29 / 2 + 3 * (t - 3) / 2

/-- New: the shortest joint time.  `14 → 31/2 → 16`, slopes `3/2` then `1/2`. -/
noncomputable def vLo (t : ℝ) : ℝ := if t ≤ 3 then 14 + 3 * (t - 2) / 2 else 31 / 2 + (t - 3) / 2

/-- New: the longest joint time.  Slope `6/7` up to `15/4` (reaching `31/2`), then slope `2`. -/
noncomputable def vHi (t : ℝ) : ℝ := if t ≤ 15 / 4 then 14 + 6 * (t - 2) / 7 else 31 / 2 + 2 * (t - 15 / 4)

theorem vV_le {t : ℝ} (h : t ≤ 3) : vV t = 14 + (t - 2) / 2 := if_pos h
theorem vV_gt {t : ℝ} (h : 3 < t) : vV t = 29 / 2 + 3 * (t - 3) / 2 := if_neg (not_le.2 h)
theorem vLo_le {t : ℝ} (h : t ≤ 3) : vLo t = 14 + 3 * (t - 2) / 2 := if_pos h
theorem vLo_gt {t : ℝ} (h : 3 < t) : vLo t = 31 / 2 + (t - 3) / 2 := if_neg (not_le.2 h)
theorem vHi_le {t : ℝ} (h : t ≤ 15 / 4) : vHi t = 14 + 6 * (t - 2) / 7 := if_pos h
theorem vHi_gt {t : ℝ} (h : 15 / 4 < t) : vHi t = 31 / 2 + 2 * (t - 15 / 4) := if_neg (not_le.2 h)

theorem vJ_mem : vJ ∈ SuffixDrive :=
  ⟨by norm_num [vJ], by norm_num [vJ], fun t τ _ _ _ => by simp only [vJ]; constructor <;> linarith⟩

theorem vV_mem : vV ∈ SuffixDrive := by
  refine ⟨by rw [vV_le (by norm_num)]; norm_num, by rw [vV_gt (by norm_num)]; norm_num, fun t τ _ hle _ => ?_⟩
  rcases le_or_gt τ 3 with hτ | hτ
  · rw [vV_le hτ, vV_le (le_trans hle hτ)]; constructor <;> linarith
  · rcases le_or_gt t 3 with ht | ht
    · rw [vV_gt hτ, vV_le ht]; constructor <;> linarith
    · rw [vV_gt hτ, vV_gt ht]; constructor <;> linarith

theorem vLo_mem : vLo ∈ SuffixDrive := by
  refine ⟨by rw [vLo_le (by norm_num)]; norm_num, by rw [vLo_gt (by norm_num)]; norm_num, fun t τ _ hle _ => ?_⟩
  rcases le_or_gt τ 3 with hτ | hτ
  · rw [vLo_le hτ, vLo_le (le_trans hle hτ)]; constructor <;> linarith
  · rcases le_or_gt t 3 with ht | ht
    · rw [vLo_gt hτ, vLo_le ht]; constructor <;> linarith
    · rw [vLo_gt hτ, vLo_gt ht]; constructor <;> linarith

theorem vHi_mem : vHi ∈ SuffixDrive := by
  refine ⟨by rw [vHi_le (by norm_num)]; norm_num, by rw [vHi_gt (by norm_num)]; norm_num, fun t τ _ hle _ => ?_⟩
  rcases le_or_gt τ (15 / 4) with hτ | hτ
  · rw [vHi_le hτ, vHi_le (le_trans hle hτ)]; constructor <;> linarith
  · rcases le_or_gt t (15 / 4) with ht | ht
    · rw [vHi_gt hτ, vHi_le ht]; constructor <;> linarith
    · rw [vHi_gt hτ, vHi_gt ht]; constructor <;> linarith

/-- **The exposed route: `3/2`** (G41 `wTimes_dur` / `joint_duration`; G54 `handoff_query`). -/
theorem vJ_dur : Dur (jointTimes vJ) 0 4 (3 / 2) := by
  have p₁ : Dur (jointTimes vJ) 0 2 0 := Dur.empty (by norm_num) fun t h1 h2 => not_joint_before h1 h2
  have p₂ : Dur (jointTimes vJ) 2 (7 / 2) (7 / 2 - 2) := Dur.full (by norm_num) fun t h1 h2 => by
    rcases le_or_gt t 3 with h3 | h3
    · exact ⟨vJ t, (vJ t + 2) / 6, Or.inr (Or.inr (Or.inl ⟨h1.le, h3, rfl, rfl⟩)),
        by simp only [vJ]; linarith, by simp only [vJ]; linarith⟩
    · exact ⟨vJ t, (vJ t + 6) / 7, Or.inr (Or.inr (Or.inr ⟨h3.le, by linarith, rfl, rfl⟩)),
        by simp only [vJ]; linarith, by simp only [vJ]; linarith⟩
  have p₃ : Dur (jointTimes vJ) (7 / 2) 4 0 := Dur.empty (by norm_num) fun t h1 _ => by
    rintro ⟨x, σ, hr, -, hx⟩
    rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩
    · linarith
    · linarith
    · linarith
    · simp only [vJ] at hx; linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- **The varied witness: `5/3`** (G41 `wTimesV_dur`, `g34_duration_not_fixed`). -/
theorem vV_dur : Dur (jointTimes vV) 0 4 (5 / 3) := by
  have p₁ : Dur (jointTimes vV) 0 2 0 := Dur.empty (by norm_num) fun t h1 h2 => not_joint_before h1 h2
  have p₂ : Dur (jointTimes vV) 2 (11 / 3) (11 / 3 - 2) := Dur.full (by norm_num) fun t h1 h2 => by
    rcases le_or_gt t 3 with h3 | h3
    · exact ⟨vV t, (vV t + 2) / 6, Or.inr (Or.inr (Or.inl ⟨h1.le, h3, rfl, rfl⟩)),
        by rw [vV_le h3]; linarith, by rw [vV_le h3]; linarith⟩
    · exact ⟨vV t, (vV t + 6) / 7, Or.inr (Or.inr (Or.inr ⟨h3.le, by linarith, rfl, rfl⟩)),
        by rw [vV_gt h3]; linarith, by rw [vV_gt h3]; linarith⟩
  have p₃ : Dur (jointTimes vV) (11 / 3) 4 0 := Dur.empty (by norm_num) fun t h1 _ => by
    rintro ⟨x, σ, hr, -, hx⟩
    rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩
    · linarith
    · linarith
    · linarith
    · rw [vV_gt (by linarith)] at hx; linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- New extremal witness: `1`. -/
theorem vLo_dur : Dur (jointTimes vLo) 0 4 1 := by
  have p₁ : Dur (jointTimes vLo) 0 2 0 := Dur.empty (by norm_num) fun t h1 h2 => not_joint_before h1 h2
  have p₂ : Dur (jointTimes vLo) 2 3 (3 - 2) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨vLo t, (vLo t + 2) / 6, Or.inr (Or.inr (Or.inl ⟨h1.le, h2.le, rfl, rfl⟩)),
      by rw [vLo_le h2.le]; linarith, by rw [vLo_le h2.le]; linarith⟩
  have p₃ : Dur (jointTimes vLo) 3 4 0 := Dur.empty (by norm_num) fun t h1 _ => by
    rintro ⟨x, σ, hr, -, hx⟩
    rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩
    · linarith
    · linarith
    · linarith
    · rw [vLo_gt h1] at hx; linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- New extremal witness: `7/4`. -/
theorem vHi_dur : Dur (jointTimes vHi) 0 4 (7 / 4) := by
  have p₁ : Dur (jointTimes vHi) 0 2 0 := Dur.empty (by norm_num) fun t h1 h2 => not_joint_before h1 h2
  have p₂ : Dur (jointTimes vHi) 2 (15 / 4) (15 / 4 - 2) := Dur.full (by norm_num) fun t h1 h2 => by
    rcases le_or_gt t 3 with h3 | h3
    · exact ⟨vHi t, (vHi t + 2) / 6, Or.inr (Or.inr (Or.inl ⟨h1.le, h3, rfl, rfl⟩)),
        by rw [vHi_le h2.le]; linarith, by rw [vHi_le h2.le]; linarith⟩
    · exact ⟨vHi t, (vHi t + 6) / 7, Or.inr (Or.inr (Or.inr ⟨h3.le, by linarith, rfl, rfl⟩)),
        by rw [vHi_le h2.le]; linarith, by rw [vHi_le h2.le]; linarith⟩
  have p₃ : Dur (jointTimes vHi) (15 / 4) 4 0 := Dur.empty (by norm_num) fun t h1 _ => by
    rintro ⟨x, σ, hr, -, hx⟩
    rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩
    · linarith
    · linarith
    · linarith
    · rw [vHi_gt h1] at hx; linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

theorem jointDur_vJ : jointDur vJ = 3 / 2 := dur_eq vJ_dur
theorem jointDur_vV : jointDur vV = 5 / 3 := dur_eq vV_dur
theorem jointDur_vLo : jointDur vLo = 1 := dur_eq vLo_dur
theorem jointDur_vHi : jointDur vHi = 7 / 4 := dur_eq vHi_dur

/-! ### The adverse case: the duration is not constant across the hidden witnesses -/

/-- **G41 `g34_duration_not_fixed`, as an answer field**: over the one exposed value, the duration readout takes
(at least) the values `3/2` and `5/3`. -/
theorem jointDur_underdetermined : Field.Underdetermined (Over SuffixDrive expose (14, 16)) jointDur :=
  ⟨vJ, mem_over.2 ⟨vJ_mem, expose_const vJ_mem⟩, vV, mem_over.2 ⟨vV_mem, expose_const vV_mem⟩, by
    rw [jointDur_vJ, jointDur_vV]; norm_num⟩

/-- So the duration is not a function of the exposed data, and the `3/2` of the exposed route cannot be
attributed to the hidden witness. -/
theorem jointDur_not_from_exposed : ¬ ReadsFromExposed SuffixDrive expose jointDur := fun h =>
  (not_constOver_iff.2 ⟨_, jointDur_underdetermined⟩) (readsFromExposed_iff_constOver.1 h)

theorem jointDur_not_attributable :
    ¬ ∀ v ∈ SuffixDrive, expose v = expose vJ → jointDur v = jointDur vJ := fun h => by
  have := h vV vV_mem ((expose_const vV_mem).trans (expose_const vJ_mem).symm)
  rw [jointDur_vJ, jointDur_vV] at this
  norm_num at this

/-- Exposing the profile (G54's `PEq ws (suf ρc)` premise of `handoff_query`) determines it. -/
theorem jointDur_determined_by_profile : ConstOver SuffixDrive (fun v : ℝ → ℝ => v) jointDur := constOver_id

/-! ### What IS constant across every hidden witness -/

/-- **At least one unit, on every lawful hidden suffix.**  G41 records "both witnesses meet the threshold at
least one unit"; it holds for the whole family: on `[2,3]` the corridor keeps the drive at most `31/2`. -/
theorem atLeast_one {v : ℝ → ℝ} (hv : v ∈ SuffixDrive) : AtLeast (jointTimes v) 0 4 1 := by
  obtain ⟨h2, h4, hc⟩ := hv
  refine AtLeast.of_sub (S' := Set.Icc 2 3) (d := 3 - 2) (Dur.Icc (by norm_num) (by norm_num) (by norm_num))
    (fun t _ _ ht => ?_) (by norm_num)
  obtain ⟨ht2, ht3⟩ := ht
  have ha := (hc 2 t le_rfl ht2 (by linarith)).1
  have hb := (hc t 4 ht2 (by linarith) le_rfl).1
  exact ⟨v t, (v t + 2) / 6, Or.inr (Or.inr (Or.inl ⟨ht2, ht3, rfl, rfl⟩)), by linarith, by linarith⟩

/-- **At most `7/4`, on every lawful hidden suffix**: after `15/4` the corridor has pushed the drive above
`31/2`. -/
theorem atLeast_le {v : ℝ → ℝ} (hv : v ∈ SuffixDrive) {τ : ℝ} (h : AtLeast (jointTimes v) 0 4 τ) : τ ≤ 7 / 4 := by
  obtain ⟨-, h4, hc⟩ := hv
  obtain ⟨S', d, hsub, hd, hτ⟩ := h
  have hI : Dur (Set.Icc (2 : ℝ) (15 / 4)) 0 4 (15 / 4 - 2) :=
    Dur.Icc (by norm_num) (by norm_num) (by norm_num)
  have hle : d ≤ 15 / 4 - 2 := hI.mono hd fun t h0 h4' ht => by
    have hj := hsub t h0 h4' ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact not_joint_before h0 (not_le.1 hlt) hj
    · by_contra hgt
      have hgt' : 15 / 4 < t := not_le.1 hgt
      obtain ⟨x, σ, hr, -, hx⟩ := hj
      have hb := (hc t 4 (by linarith) h4'.le le_rfl).2
      rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩ <;> linarith
  linarith

/-- **Which duration thresholds are constant across the hidden witnesses.**  "The joint time is at least `τ`" is
true on every hidden witness when `τ ≤ 1`, false on every one when `7/4 < τ`, and takes both values in between
(`vHi` yes, `vLo` no). -/
theorem atLeast_status (τ : ℝ) :
    (τ ≤ 1 → ∀ v ∈ SuffixDrive, AtLeast (jointTimes v) 0 4 τ) ∧
    (7 / 4 < τ → ∀ v ∈ SuffixDrive, ¬ AtLeast (jointTimes v) 0 4 τ) ∧
    (1 < τ → τ ≤ 7 / 4 → AtLeast (jointTimes vHi) 0 4 τ ∧ ¬ AtLeast (jointTimes vLo) 0 4 τ) := by
  refine ⟨fun hτ v hv => ?_, fun hτ _ hv h => ?_, fun h1 h2 => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨S', d, hs, hd, h1⟩ := atLeast_one hv
    exact ⟨S', d, hs, hd, le_trans hτ h1⟩
  · linarith [atLeast_le hv h]
  · exact (vHi_dur.atLeast_iff).2 h2
  · linarith [(vLo_dur.atLeast_iff).1 h]

/-- **The threshold readout is constant across the hidden witnesses iff `τ ≤ 1` or `7/4 < τ`.** -/
theorem atLeast_constOver_iff (τ : ℝ) :
    ConstOver SuffixDrive expose (fun v => AtLeast (jointTimes v) 0 4 τ) ↔ τ ≤ 1 ∨ 7 / 4 < τ := by
  obtain ⟨hyes, hno, hmix⟩ := atLeast_status τ
  constructor
  · intro hc
    by_contra hcon
    have h1 : 1 < τ := not_le.1 fun h => hcon (Or.inl h)
    have h2 : τ ≤ 7 / 4 := not_lt.1 fun h => hcon (Or.inr h)
    obtain ⟨hHi, hLo⟩ := hmix h1 h2
    have e : AtLeast (jointTimes vHi) 0 4 τ = AtLeast (jointTimes vLo) 0 4 τ :=
      hc vHi vHi_mem vLo vLo_mem ((expose_const vHi_mem).trans (expose_const vLo_mem).symm)
    exact hLo (e ▸ hHi)
  · rintro (h | h) v₁ hv₁ v₂ hv₂ -
    · exact propext ⟨fun _ => hyes h v₂ hv₂, fun _ => hyes h v₁ hv₁⟩
    · exact propext ⟨fun h' => absurd h' (hno h v₁ hv₁), fun h' => absurd h' (hno h v₂ hv₂)⟩

/-- The threshold of the source (`AtLeast … 1`, G41 `joint_duration`) is determined true on the fibre. -/
theorem atLeast_one_determined :
    Field.Determined (Over SuffixDrive expose (14, 16)) (fun v => AtLeast (jointTimes v) 0 4 1) True :=
  ⟨⟨vJ, mem_over.2 ⟨vJ_mem, expose_const vJ_mem⟩⟩, fun _ hv => eq_true (atLeast_one (mem_over.1 hv).1)⟩

/-- **The post-cut side of the `eAlt` step is constant**: drive `14`, response `8/3` (`s3 2`, G54 `cut_steps`:
`zD ⟶ zD2`), on every hidden witness — it reads the profile only at the exposed cut. -/
theorem cut_side_determined :
    Field.Determined (Over SuffixDrive expose (14, 16)) (fun v => (v 2, (v 2 + 2) / 6)) (14, 8 / 3) :=
  ⟨⟨vJ, mem_over.2 ⟨vJ_mem, expose_const vJ_mem⟩⟩, fun v hv => by
    have h2 : v 2 = 14 := (mem_over.1 hv).1.1
    show (v 2, (v 2 + 2) / 6) = (14, 8 / 3)
    rw [h2]; norm_num⟩

end G54

/-! ## 3. Generalization55 (bearing): one exposed prefix clause set, many hidden approach profiles -/

namespace G55

/-- **The formed settlement at drive `x` on the approach bearer** (`b1`/`bD`; G55 `bal1x`). -/
noncomputable def settle (x : ℝ) : ℝ := if x ≤ 4 then x / 4 else (2 * x + 1) / 9

theorem settle_lt {a b : ℝ} (h : a < b) : settle a < settle b := by
  unfold settle
  split_ifs <;> linarith

theorem settle_pos {a : ℝ} (h : 0 < a) : 0 < settle a := by
  unfold settle
  split_ifs <;> linarith

/-- **The hidden witnesses**: drive profiles of a prefix `A' ⟶ zD` over `[0,2]`: start drive `u 0 = 1/2`, junction
drive `u 2 = 9/2`, corridor `[1,3]` (`CB = bctx … 1 3`).  G34's prefix clauses (start, end `zD`, label `[q1]`,
time chain `[0,2]`, the clock record) say no more about the profile (G55 `prefix_profile_not_fixed`).  Only the
approach segment `[1,2]` after `q1` (bearer `bD`, settlement law `settle`) is read below. -/
def ApproachDrive : Set (ℝ → ℝ) :=
  {x | x 0 = 1 / 2 ∧ x 2 = 9 / 2 ∧
    ∀ t τ, 0 ≤ t → t ≤ τ → τ ≤ 2 → 1 * (τ - t) ≤ x τ - x t ∧ x τ - x t ≤ 3 * (τ - t)}

/-- **What is exposed**: the drive at the start and at the junction. -/
def expose (x : ℝ → ℝ) : ℝ × ℝ := (x 0, x 2)

theorem expose_const {x : ℝ → ℝ} (hx : x ∈ ApproachDrive) : expose x = (1 / 2, 9 / 2) :=
  Prod.ext hx.1 hx.2.1

/-- The bound approach of G55's explicit prefix `psD` (`u t = 1/2 + 2t`). -/
noncomputable def xD (t : ℝ) : ℝ := 1 / 2 + 2 * t

/-- G55's other word `psAlt`: slope `3` on `[0,1]` (`uw`), slope `1` on `[1,2]` (`uv`). -/
noncomputable def xAlt (t : ℝ) : ℝ := if t ≤ 1 then 1 / 2 + 3 * t else 5 / 2 + t

theorem xAlt_le {t : ℝ} (h : t ≤ 1) : xAlt t = 1 / 2 + 3 * t := if_pos h
theorem xAlt_gt {t : ℝ} (h : 1 < t) : xAlt t = 5 / 2 + t := if_neg (not_le.2 h)

theorem xD_mem : xD ∈ ApproachDrive :=
  ⟨by norm_num [xD], by norm_num [xD], fun t τ _ _ _ => by simp only [xD]; constructor <;> linarith⟩

theorem xAlt_mem : xAlt ∈ ApproachDrive := by
  refine ⟨by rw [xAlt_le (by norm_num)]; norm_num, by rw [xAlt_gt (by norm_num)]; norm_num,
    fun t τ _ hle _ => ?_⟩
  rcases le_or_gt τ 1 with hτ | hτ
  · rw [xAlt_le hτ, xAlt_le (le_trans hle hτ)]; constructor <;> linarith
  · rcases le_or_gt t 1 with ht | ht
    · rw [xAlt_gt hτ, xAlt_le ht]; constructor <;> linarith
    · rw [xAlt_gt hτ, xAlt_gt ht]; constructor <;> linarith

/-- **The realized reading** at settlement `σ` with `sep` disclosed as `o` (G50 `rdP_eq`, with the actual priors
`nw (1,0)` and `sep (1,1)` at `bD`): `nw`'s contact reading plus the (actual − disclosed) `sep` contribution. -/
noncomputable def reading (o : ℝ × ℝ) (σ : ℝ) : ℝ :=
  1 * max (σ - 0) 0 + 1 * max (σ - 1) 0 - o.1 * max (σ - o.2) 0

/-- With the correct disclosure `sep (1,1)` the reading is `nw`'s contact reading (G50 `rdP_prior`). -/
theorem reading_correct {σ : ℝ} (h : 0 ≤ σ) : reading (1, 1) σ = σ := by
  unfold reading
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ σ - 0)]
  ring

/-- G39's two-reading decoder (`BearingResidual.dec2`), verbatim. -/
noncomputable def dec2 (s₁ s₂ r₁ r₂ : ℝ) : Option (ℝ × ℝ) :=
  if r₂ - r₁ = 0 then none else some ((r₂ - r₁) / (s₂ - s₁), s₁ - r₁ * (s₂ - s₁) / (r₂ - r₁))

/-- G50's conditioned decoder (`BearingActivation.decA`), verbatim: a verdict only on a positive lower reading. -/
noncomputable def decA (s₁ s₂ r₁ r₂ : ℝ) : Option (Option (ℝ × ℝ)) :=
  if 0 < r₁ ∧ s₁ < s₂ then some (dec2 s₁ s₂ r₁ r₂) else none

/-- **The decoder is exact on an active contact** (G50 `decA_sound` with `decA_isSome_iff`, for a present contact
`(k, g)` with `g` below the lower settlement). -/
theorem decA_contact {k g s₁ s₂ : ℝ} (hk : 0 < k) (hg : g < s₁) (h12 : s₁ < s₂) :
    decA s₁ s₂ (k * max (s₁ - g) 0) (k * max (s₂ - g) 0) = some (some (k, g)) := by
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ s₁ - g), max_eq_left (by linarith : (0 : ℝ) ≤ s₂ - g)]
  have h1 : 0 < k * (s₁ - g) := mul_pos hk (by linarith)
  have hd : k * (s₂ - g) - k * (s₁ - g) = k * (s₂ - s₁) := by ring
  have hne : k * (s₂ - s₁) ≠ 0 := ne_of_gt (mul_pos hk (by linarith))
  have hs : s₂ - s₁ ≠ 0 := ne_of_gt (by linarith)
  have hk' : k ≠ 0 := ne_of_gt hk
  unfold decA
  rw [if_pos ⟨h1, h12⟩]
  unfold dec2
  rw [hd, if_neg hne]
  congr 2
  refine Prod.ext ?_ ?_
  · show k * (s₂ - s₁) / (s₂ - s₁) = k
    field_simp
  · show s₁ - k * (s₁ - g) * (s₂ - s₁) / (k * (s₂ - s₁)) = g
    field_simp
    ring

/-- **A zero lower reading gives no verdict** (G50 `no_decoder_on_zero` is the reason it must not). -/
theorem decA_zero (s₁ s₂ r₂ : ℝ) : decA s₁ s₂ 0 r₂ = none := by
  unfold decA
  rw [if_neg (fun h => lt_irrefl 0 h.1)]

/-- The settlement of a hidden approach at time `t`. -/
noncomputable def sig (x : ℝ → ℝ) (t : ℝ) : ℝ := settle (x t)

/-- **The reading readout** at `t = 3/2`, with `sep` disclosed correctly. -/
noncomputable def readingAt (x : ℝ → ℝ) : ℝ := reading (1, 1) (sig x (3 / 2))

/-- **The verdict readout**: the conditioned decoder on the readings at `t = 5/4` and `t = 3/2`, with `sep`
disclosed as `o`. -/
noncomputable def verdict (o : ℝ × ℝ) (t₁ t₂ : ℝ) (x : ℝ → ℝ) : Option (Option (ℝ × ℝ)) :=
  decA (sig x t₁) (sig x t₂) (reading o (sig x t₁)) (reading o (sig x t₂))

theorem sig_xD (t : ℝ) : sig xD t = settle (1 / 2 + 2 * t) := rfl

/-- The source's numbers on the bound approach: settlements `3/4`, `7/8` (G55 `bound_readings`). -/
theorem sig_xD_values : sig xD (5 / 4) = 3 / 4 ∧ sig xD (3 / 2) = 7 / 8 ∧ sig xD (15 / 8) = 19 / 18 ∧
    sig xD 2 = 10 / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sig, xD, settle] <;> norm_num

/-- The source's number on the other word: settlement `1` at `t = 3/2` (G55 `prefix_profile_not_fixed`). -/
theorem sig_xAlt_value : sig xAlt (3 / 2) = 1 := by
  simp only [sig]
  rw [xAlt_gt (by norm_num)]
  simp only [settle]
  norm_num

/-- Both words end at `zD`'s settlement `10/9`. -/
theorem sig_end {x : ℝ → ℝ} (hx : x ∈ ApproachDrive) : sig x 2 = 10 / 9 := by
  simp only [sig, hx.2.1, settle]
  norm_num

/-! ### The adverse case: an earlier measurement is not constant across the hidden witnesses -/

theorem readingAt_xD : readingAt xD = 7 / 8 := by
  unfold readingAt
  rw [sig_xD_values.2.1, reading_correct (by norm_num)]

theorem readingAt_xAlt : readingAt xAlt = 1 := by
  unfold readingAt
  rw [sig_xAlt_value, reading_correct (by norm_num)]

/-- **G55 `prefix_profile_not_fixed`, as an answer field**: over the one exposed value the reading at `t = 3/2`
takes the values `7/8` (bound approach) and `1` (`psAlt`).  "Agreement at `D` alone does not bind an earlier
measurement." -/
theorem reading_underdetermined : Field.Underdetermined (Over ApproachDrive expose (1 / 2, 9 / 2)) readingAt :=
  ⟨xD, mem_over.2 ⟨xD_mem, expose_const xD_mem⟩, xAlt, mem_over.2 ⟨xAlt_mem, expose_const xAlt_mem⟩, by
    rw [readingAt_xD, readingAt_xAlt]; norm_num⟩

theorem reading_not_from_exposed : ¬ ReadsFromExposed ApproachDrive expose readingAt := fun h =>
  (not_constOver_iff.2 ⟨_, reading_underdetermined⟩) (readsFromExposed_iff_constOver.1 h)

/-! ### The constant case: the verdict, and with it the first guard -/

/-- Along every hidden approach the settlement is positive and strictly increasing after time `0`. -/
theorem sig_pos_lt {x : ℝ → ℝ} (hx : x ∈ ApproachDrive) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 2) :
    0 < sig x t₁ ∧ sig x t₁ < sig x t₂ := by
  obtain ⟨hx0, -, hc⟩ := hx
  have ha := (hc 0 t₁ le_rfl h0 (by linarith)).1
  have hb := (hc t₁ t₂ h0 h12.le h2).1
  exact ⟨settle_pos (by linarith), settle_lt (by linarith)⟩

/-- **The verdict is the same on every hidden approach**: with `sep` disclosed correctly, the conditioned decoder
on ANY two reading times of the approach segment after `q1`, `1 ≤ t₁ < t₂ ≤ 2`, returns `nw`'s actual prior
`(1,0)` (G50 `seg_recovery`; G55 `bound_readings`, `reading_cert`: "the verdict … depends on the profile only
through the bearer and a positive lower settlement").  The times are kept on ONE segment ending at the junction,
as the source requires: a pair straddling an edit is not licensed (G55 `jump_limit`). -/
theorem verdict_const {x : ℝ → ℝ} (hx : x ∈ ApproachDrive) {t₁ t₂ : ℝ} (h1 : 1 ≤ t₁) (h12 : t₁ < t₂)
    (h2 : t₂ ≤ 2) : verdict (1, 1) t₁ t₂ x = some (some (1, 0)) := by
  obtain ⟨hp, hlt⟩ := sig_pos_lt hx (by linarith) h12 h2
  unfold verdict
  rw [reading_correct hp.le, reading_correct (hp.trans hlt).le]
  have h := decA_contact (k := 1) (g := 0) one_pos hp hlt
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ sig x t₁ - 0), max_eq_left (by linarith : (0 : ℝ) ≤ sig x t₂ - 0)] at h
  simpa using h

/-- **Determined on the fibre**, at the source's reading times `5/4`, `3/2`. -/
theorem verdict_determined :
    Field.Determined (Over ApproachDrive expose (1 / 2, 9 / 2)) (verdict (1, 1) (5 / 4) (3 / 2))
      (some (some (1, 0))) :=
  ⟨⟨xD, mem_over.2 ⟨xD_mem, expose_const xD_mem⟩⟩, fun x hx =>
    verdict_const (mem_over.1 hx).1 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The first guard** of `eAlt = rem nw (1,0)` read at the verdict (`dGuard`): a removal of `nw` with datum
`(1,0)` is guarded exactly when the prior is `some (1,0)`. -/
def guardAlt (v : Option (Option (ℝ × ℝ))) : Prop := v = some (some (1, 0))

/-- **The guard readout is constant across the hidden witnesses** although the readings that produce it are not
(`reading_underdetermined`). -/
theorem guard_determined :
    Field.Determined (Over ApproachDrive expose (1 / 2, 9 / 2))
      (fun x => guardAlt (verdict (1, 1) (5 / 4) (3 / 2) x)) True :=
  ⟨⟨xD, mem_over.2 ⟨xD_mem, expose_const xD_mem⟩⟩, fun x hx =>
    eq_true (verdict_const (mem_over.1 hx).1 (by norm_num) (by norm_num) (by norm_num))⟩

theorem guard_from_exposed :
    ReadsFromExposed ApproachDrive expose (verdict (1, 1) (5 / 4) (3 / 2)) :=
  ⟨fun _ => some (some (1, 0)), fun x hx => verdict_const hx (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### The constancy is relative to the supplied disclosure -/

/-- With the falsely precise disclosure `sep (1,0)` the reading is that of a contact `(1,1)` (G50
`wrong_identity_D`). -/
theorem reading_wrong {σ : ℝ} (h : 0 ≤ σ) : reading (1, 0) σ = 1 * max (σ - 1) 0 := by
  unfold reading
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ σ - 0)]
  ring

/-- **G55 `wrong_identity_bound`** on the bound approach: both early readings are `0` and the decoder abstains;
at the late pair `(15/8, 2)` it returns the wrong `nw (1,1)`, at which `eAlt`'s guard fails. -/
theorem wrong_disclosure :
    reading (1, 0) (sig xD (5 / 4)) = 0 ∧ reading (1, 0) (sig xD (3 / 2)) = 0 ∧
    verdict (1, 0) (5 / 4) (3 / 2) xD = none ∧
    verdict (1, 0) (15 / 8) 2 xD = some (some (1, 1)) ∧ ¬ guardAlt (verdict (1, 0) (15 / 8) 2 xD) := by
  obtain ⟨e1, e2, e3, e4⟩ := sig_xD_values
  have r1 : reading (1, 0) (sig xD (5 / 4)) = 0 := by
    rw [e1, reading_wrong (by norm_num), max_eq_right (by norm_num)]; norm_num
  have r2 : reading (1, 0) (sig xD (3 / 2)) = 0 := by
    rw [e2, reading_wrong (by norm_num), max_eq_right (by norm_num)]; norm_num
  have hv : verdict (1, 0) (15 / 8) 2 xD = some (some (1, 1)) := by
    unfold verdict
    rw [e3, e4, reading_wrong (by norm_num), reading_wrong (by norm_num)]
    exact decA_contact (k := 1) (g := 1) one_pos (by norm_num) (by norm_num)
  refine ⟨r1, r2, ?_, hv, ?_⟩
  · unfold verdict
    rw [r1]
    exact decA_zero _ _ _
  · unfold guardAlt
    rw [hv]
    intro h
    have h' := congrArg (fun o : Option (Option (ℝ × ℝ)) => (o.getD none).map Prod.snd) h
    norm_num at h'

end G55

end Cascade.Port.G54G55
