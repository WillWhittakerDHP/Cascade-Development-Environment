import ASIMath.TimedInput.Profile

/-!
# ASIMath.TimedInput.Env — a separately specified external participant with its own law and commands

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Real time; generic; no physics.

The external participant is the inherited `FeedbackRun.extDyn lo hi Dr`: its present is a real quantity (a drive,
a set point, a supply state); its own law is the rate corridor `[lo, hi]` and the domain `Dr` on every segment; its
events keep the quantity.  It is a dynamics of its own, coupled to a whole only through a compatibility relation in
`Joint.pairDyn`.  Caution: `extDyn` is also the inherited IMAGE of a forcing context's drive (`conn_run_external`); with
the whole's own corridor it would add no constraint.  The consumers therefore give the participant a strictly narrower
law and prove that the coupling excludes runs the whole admits alone (`thermal_env_excludes`, `bearing_env_excludes`).
The coupling only filters (both components evolve under their own laws); neither component drives the other.

* `envAcc Dr`: its command account (states: the quantity; command `f`: follow the relative-time profile `f`, from
  `f 0` to `f 1`).
* `envOk`, `envPieces`, `envKrun`, `envPlan`: the timing contract (same form as `DSetup.Ok`) and the constructed step
  interface — the segment is the profile itself, admissible by the corridor and domain.
* `env_segFit`, `env_evFit`: fitting for the identity key (the present is its own retained value).

Scope.  Only profile-following commands; the participant makes no events in the selected compositions (it idles at
the whole's admission by a zero-span unit, `Joint.pair_run_proj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

/-- The external participant's command account. -/
def envAcc (Dr : ℝ → Prop) : RMoore (ℝ → ℝ) ℝ where
  S := ℝ
  adm := Dr
  step := fun u f v => f 0 = u ∧ v = f 1
  out := fun u => u

variable (lo hi : ℝ) (Dr : ℝ → Prop)

/-- Its timing contract. -/
def envOk (t d : ℝ) (_u : ℝ) (f : ℝ → ℝ) (_v : ℝ) : Prop :=
  0 < d ∧ (∀ θ, 0 ≤ θ → θ ≤ 1 → Dr (f θ)) ∧
    ∀ θ θ', 0 ≤ θ → θ ≤ θ' → θ' ≤ 1 → lo * (d * (θ' - θ)) ≤ f θ' - f θ ∧ f θ' - f θ ≤ hi * (d * (θ' - θ))

/-- Its supplied piece: the profile over `[t, t+d]`. -/
def envPieces (t d : ℝ) (_u : ℝ) (f : ℝ → ℝ) (_v : ℝ) : List (KPiece ℝ ℝ) :=
  [KPiece.seg t (t + d) (fun τ => f (DSetup.relTime t d τ))]

theorem envKrun {t d u : ℝ} {f : ℝ → ℝ} {v : ℝ} (hst : f 0 = u ∧ v = f 1) (hok : envOk lo hi Dr t d u f v) :
    KRun (extDyn lo hi Dr) id (envPieces t d u f v) u v := by
  obtain ⟨hd, hDr, hcor⟩ := hok
  have hseg : (extDyn lo hi Dr).L.Adm t (t + d) (fun τ => f (DSetup.relTime t d τ)) := by
    refine ⟨fun s τ hs hst' ht => ?_, fun τ h1 h2 =>
      hDr _ (DSetup.relTime_mem hd h1 h2).1 (DSetup.relTime_mem hd h1 h2).2⟩
    have h := hcor _ _ (DSetup.relTime_mem hd hs (le_trans hst' ht)).1 (DSetup.relTime_le hd hst')
      (DSetup.relTime_mem hd (le_trans hs hst') ht).2
    rw [DSetup.relTime_diff hd.ne'] at h
    exact h
  have hend : f (DSetup.relTime t d (t + d)) = v := by rw [DSetup.relTime_end hd.ne', hst.2]
  refine ⟨by linarith, ⟨_, hseg, fun _ _ _ => rfl⟩, by simp [DSetup.relTime_start, hst.1], hend, _,
    (extDyn lo hi Dr).formed hseg (t + d) (by linarith) (le_refl _), rfl⟩

/-- **The external participant's constructed plan.** -/
def envPlan : Plan (envAcc Dr) (extDyn lo hi Dr) id where
  enc := fun u => u
  Ok := envOk lo hi Dr
  pieces := envPieces
  nonneg := fun h => h.1.le
  chain := fun _ => ⟨rfl, rfl⟩
  krun := fun _ hst _ hok => envKrun lo hi Dr hst hok

/-- Fitting for the participant's identity key: the present is its own retained value. -/
theorem env_segFit : SegFit (extDyn lo hi Dr) id := by
  intro a c p hac hp x' _ hπ
  exact ⟨p, hp, hπ.symm, fun _ _ _ => rfl⟩

theorem env_evFit : EvFit (extDyn lo hi Dr) id := by
  intro x y x' hE _ hπ
  have : x' = x := hπ
  subst this
  exact ⟨y, hE, rfl⟩

end

end ASIMath.TimedInput
