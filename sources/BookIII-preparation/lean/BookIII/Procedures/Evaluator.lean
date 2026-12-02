import BookIII.Records.Recorder
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# BookIII.Procedures.Evaluator — from a correct answer to a usable procedure

Executable evaluators over rational time, each proved equal to the history-family semantics.

* `scanQ`: the log scan over `ℚ`; `scanQ_cast`: it is the source's real-time `Hist.logScan` on the cast log.
* `evalFiring`, `evalFiring_agrees`: on the furnace family, the firing time of any history whose ordered log
  has rational stamps is what the evaluator returns.
* `bucketAnswers`, **`field_of_bucket`**: for EVERY list of operations recorded at one rational stamp `t` of
  `[0, 15]` without order, the answer field of the firing time over the furnace histories with that record is
  the set of values the evaluator returns on the lawful orders.  `bucketAnswers_at_four`: at clock `4` it
  returns `[11, 0]`; `listed_verdict_at_four`: the assembly's listed evaluator reports them as
  underdetermined.
* **Summaries and size** (queue item 37).  `scanState_summary`: a summary of the state with its own step law
  answers every duration query that factors through it, in one pass over the log
  (`scanCount_steps`: one update per entry).  `card_configs`: `n` independent two-valued channels have `2 ^ n`
  configurations; the summary for a `k`-channel query has `2 ^ k`, whatever `n` is (`toggle_summary`).
  `marginals_lose_joint`: single-channel summaries do not answer a two-channel query — two logs with the same
  time on for each channel and joint times `2` and `0`; the pair summary does (`pair_summary`).
-/

set_option autoImplicit false

namespace Cascade.Procedure

open ASIMath ASIMath.Inquiry ASIMath.Duration Cascade.Answer Cascade.Family
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.History Cascade.History.Furnace

/-! ## The log scan over rational time -/

/-- **The executable log scan.** -/
def scanQ {O : Type} (g : O → Bool → Bool) : Bool → ℚ → ℚ → List (ℚ × O) → ℚ
  | β, t, c, [] => if β = true then c - t else 0
  | β, t, c, (s, o) :: l => (if β = true then s - t else 0) + scanQ g (g o β) s c l

/-- A rational log read in real time. -/
def castLog {O : Type} (l : List (ℚ × O)) : List (ℝ × O) := l.map fun e => ((e.1 : ℝ), e.2)

/-- **The executable scan is the source's real-time log scan.** -/
theorem scanQ_cast {O : Type} (g : O → Bool → Bool) :
    ∀ (β : Bool) (t c : ℚ) (l : List (ℚ × O)),
      ((scanQ g β t c l : ℚ) : ℝ) = Hist.logScan g β (t : ℝ) (c : ℝ) (castLog l)
  | β, t, c, [] => by cases β <;> simp [scanQ, Hist.logScan, castLog]
  | β, t, c, (s, o) :: l => by
    have ih := scanQ_cast g (g o β) s c l
    cases β <;> simp [scanQ, Hist.logScan, castLog] <;> simpa [castLog] using ih

/-! ## The furnace -/

/-- **The firing-time evaluator**: scan a rational ordered log from "burner off" over `[0, 15]`. -/
def evalFiring (l : List (ℚ × Op)) : ℚ := scanQ burnerStep false 0 15 l

/-- **Agreement with the semantics.**  For every history of the furnace family whose ordered log is the
rational log `l`, the firing time is `evalFiring l`. -/
theorem evalFiring_agrees {h : RCase} (hh : h ∈ family) {l : List (ℚ × Op)} (hl : h.ops = castLog l) :
    firingTime h = (evalFiring l : ℝ) := by
  rw [firingTime_eq_scan hh, hl, evalFiring, scanQ_cast]
  norm_num

/-- An order of operations is lawful from `s0`. -/
def lawful (l : List Op) : Bool := (run l s0).isSome

/-- **The bucket evaluator**: the firing times of the lawful orders of operations all recorded at stamp `t`. -/
def bucketAnswers (ops : List Op) (t : ℚ) : List ℚ :=
  (ops.permutations'.filter lawful).map fun l => evalFiring (l.map fun o => (t, o))

theorem bucketAnswers_at_four : bucketAnswers bucketOps 4 = [11, 0] := by
  have h := exactly_two_of_24.2
  unfold bucketAnswers
  rw [show (bucketOps.permutations'.filter lawful) = [releaseThenFire, fireThenRelease] from h]
  norm_num [evalFiring, scanQ, burnerStep, releaseThenFire, fireThenRelease]

/-- The assembly's listed evaluator, on the two lawful ordered logs at clock `4`: underdetermined. -/
theorem listed_verdict_at_four :
    Cascade.Listed.eval [releaseThenFire.map (fun o => ((4 : ℚ), o)), fireThenRelease.map (fun o => ((4 : ℚ), o))]
      evalFiring = .underdetermined [11, 0] := by
  have e₁ : evalFiring (releaseThenFire.map fun o => ((4 : ℚ), o)) = 11 := by
    norm_num [evalFiring, scanQ, burnerStep, releaseThenFire]
  have e₂ : evalFiring (fireThenRelease.map fun o => ((4 : ℚ), o)) = 0 := by
    norm_num [evalFiring, scanQ, burnerStep, fireThenRelease]
  simp [Cascade.Listed.eval, Cascade.Listed.answers, e₁, e₂]

theorem run_formed : ∀ (l : List Op) (x y : Pres), Formed x → run l x = some y → Formed y
  | [], x, y, hx, h => (Option.some.inj h) ▸ hx
  | o :: l, x, y, hx, h => by
    by_cases hc : Formed x ∧ Pre o x
    · exact run_formed l (post o x) y (post_formed hc.1 hc.2) (by simpa [run, hc] using h)
    · simp [run, hc] at h

/-- A lawful list of operations, all at one instant, as history pieces before a given tail. -/
theorem exists_chainHist (t c : ℝ) : ∀ (l : List Op) (x y z : Pres), run l x = some y →
    ∀ tail : Hist fur Ev t c y z, ∃ H : Hist fur Ev t c x z, H.ops = (l.map fun o => (t, o)) ++ tail.ops
  | [], x, y, z, h, tail => by
    have e : x = y := Option.some.inj h
    subst e
    exact ⟨tail, rfl⟩
  | o :: l, x, y, z, h, tail => by
    by_cases hc : Formed x ∧ Pre o x
    · have h' : run l (post o x) = some y := by simpa [run, hc] using h
      obtain ⟨H, hH⟩ := exists_chainHist t c l (post o x) y z h' tail
      exact ⟨Hist.evt o ⟨hc.1, hc.2, rfl⟩ H, by show (t, o) :: H.ops = _; rw [hH]; rfl⟩
    · simp [run, hc] at h

/-- **Every lawful order at a stamp of `[0, 15]` is the log of a history of the family.** -/
theorem exists_hist_of_lawful {l : List Op} {y : Pres} (hl : run l s0 = some y) {t : ℝ} (h0 : 0 ≤ t)
    (h15 : t ≤ 15) : ∃ h : RCase, h ∈ family ∧ h.ops = l.map fun o => (t, o) := by
  have hy : Formed y := run_formed l s0 y s0_formed hl
  obtain ⟨H, hH⟩ := exists_chainHist t 15 l s0 y y hl (hold hy h15 (Hist.done 15 y hy))
  refine ⟨⟨s0, y, hold s0_formed h0 H⟩, rfl, ?_⟩
  show H.ops = _
  rw [hH]
  show _ ++ [] = _
  rw [List.append_nil]

/-- **The answer field of an unordered same-clock record is what the bucket evaluator returns** — for every
list of operations and every rational stamp of `[0, 15]`. -/
theorem field_of_bucket (ops : List Op) (t : ℚ) (h0 : 0 ≤ t) (h15 : t ≤ 15) :
    Field (restrict family fun h =>
        unorderedLog h = ((ops.map fun o => ((t : ℝ), o) : List (ℝ × Op)) : Multiset (ℝ × Op))) firingTime =
      {d | ∃ a ∈ bucketAnswers ops t, (a : ℝ) = d} := by
  have hcast : ∀ l : List Op, castLog (l.map fun o => (t, o)) = l.map fun o => ((t : ℝ), o) := fun l => by
    simp [castLog, List.map_map, Function.comp_def]
  ext d
  constructor
  · rintro ⟨h, ⟨hf, hrec⟩, rfl⟩
    have hp : h.ops.Perm (ops.map fun o => ((t : ℝ), o)) := Multiset.coe_eq_coe.1 hrec
    have hst : ∀ e ∈ h.ops, e.1 = (t : ℝ) := fun e he => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 (hp.subset he)
      rfl
    have hperm : (h.ops.map Prod.snd).Perm ops := by
      simpa [List.map_map, Function.comp_def] using hp.map Prod.snd
    have e := eq_map_of_stamps hst
    obtain ⟨start, stop, hist⟩ := h
    have hs' : start = s0 := hf
    subst hs'
    have hc := stepChain_ops fur_segmentsConstant hist
    have hr : run (hist.ops.map Prod.snd) s0 = some stop := (run_eq_some_iff _ _ _).2 hc
    refine ⟨evalFiring ((hist.ops.map Prod.snd).map fun o => (t, o)), List.mem_map.2
      ⟨hist.ops.map Prod.snd, List.mem_filter.2 ⟨List.mem_permutations'.2 hperm, by simp [lawful, hr]⟩, rfl⟩, ?_⟩
    exact (evalFiring_agrees (h := ⟨s0, stop, hist⟩) rfl (by rw [hcast]; exact e)).symm
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hperm, hlaw⟩ := List.mem_filter.1 hl
    have hperm' : l.Perm ops := List.mem_permutations'.1 hperm
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show (run l s0).isSome = true from hlaw)
    obtain ⟨h, hf, hops⟩ := exists_hist_of_lawful hy (t := (t : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h15)
    refine ⟨h, ⟨hf, ?_⟩, evalFiring_agrees hf (by rw [hcast]; exact hops)⟩
    show ((h.ops : List (ℝ × Op)) : Multiset (ℝ × Op)) = _
    rw [hops]
    exact Multiset.coe_eq_coe.2 (hperm'.map _)

/-! ## Summaries and size -/

section Summary
variable {O S σ : Type}

/-- **The reference calculation**: scan the full state through the log, adding the gaps in which `P` holds. -/
def scanState (step : O → S → S) (P : S → Bool) : S → ℚ → ℚ → List (ℚ × O) → ℚ
  | s, t, c, [] => if P s = true then c - t else 0
  | s, t, c, (u, o) :: l => (if P s = true then u - t else 0) + scanState step P (step o s) u c l

/-- **A summary with its own step law answers every query that factors through it.** -/
theorem scanState_summary (step : O → S → S) (π : S → σ) (stepσ : O → σ → σ)
    (hπ : ∀ o s, π (step o s) = stepσ o (π s)) (Q : σ → Bool) :
    ∀ (s : S) (t c : ℚ) (l : List (ℚ × O)),
      scanState step (fun s => Q (π s)) s t c l = scanState stepσ Q (π s) t c l
  | _, _, _, [] => rfl
  | s, t, c, (u, o) :: l => by
    show _ + scanState step (fun s => Q (π s)) (step o s) u c l = _ + scanState stepσ Q (stepσ o (π s)) u c l
    rw [scanState_summary step π stepσ hπ Q (step o s) u c l, hπ]

/-- The scan with a count of its state updates. -/
def scanCount (step : O → S → S) (P : S → Bool) : S → ℚ → ℚ → List (ℚ × O) → ℚ × Nat
  | s, t, c, [] => (if P s = true then c - t else 0, 0)
  | s, t, c, (u, o) :: l =>
    let r := scanCount step P (step o s) u c l
    ((if P s = true then u - t else 0) + r.1, r.2 + 1)

/-- **One pass**: the scan computes the reference value with exactly one state update per log entry. -/
theorem scanCount_steps (step : O → S → S) (P : S → Bool) :
    ∀ (s : S) (t c : ℚ) (l : List (ℚ × O)),
      (scanCount step P s t c l).1 = scanState step P s t c l ∧ (scanCount step P s t c l).2 = l.length
  | _, _, _, [] => ⟨rfl, rfl⟩
  | s, t, c, (u, o) :: l => by
    obtain ⟨h1, h2⟩ := scanCount_steps step P (step o s) u c l
    exact ⟨by show _ + _ = _ + _; rw [h1], by show _ + 1 = _; rw [h2]; rfl⟩

end Summary

/-- **What grows**: `n` independent two-valued channels have `2 ^ n` configurations. -/
theorem card_configs (n : Nat) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- Toggle one of `n` channels. -/
def toggle {n : Nat} (i : Fin n) (s : Fin n → Bool) : Fin n → Bool := Function.update s i (!s i)

/-- **What is retained**: for a query on the channels `J`, the summary is the restriction to `J` — `2 ^ k`
configurations for `k` channels, whatever `n` is — and it has its own step law. -/
theorem toggle_summary {n k : Nat} (J : Fin k → Fin n) (hJ : Function.Injective J) (Q : (Fin k → Bool) → Bool)
    (s : Fin n → Bool) (t c : ℚ) (l : List (ℚ × Fin n)) :
    scanState toggle (fun s => Q fun j => s (J j)) s t c l =
      scanState (fun (i : Fin n) (r : Fin k → Bool) => fun j => if J j = i then !r j else r j) Q
        (fun j => s (J j)) t c l := by
  refine scanState_summary toggle (fun s j => s (J j)) _ (fun i s => ?_) Q s t c l
  funext j
  by_cases h : J j = i
  · subst h
    simp [toggle]
  · simp [toggle, h, Function.update_of_ne h]

/-! ### Single-channel summaries lose the joint -/

/-- Two channels; `false` toggles the first and `true` the second. -/
def step2 (o : Bool) (s : Bool × Bool) : Bool × Bool := if o then (s.1, !s.2) else (!s.1, s.2)

/-- Both channels on over `[0, 2]`. -/
def together : List (ℚ × Bool) := [(0, false), (0, true), (2, false), (2, true)]
/-- The first on over `[0, 2]`, the second over `[2, 4]`. -/
def apart : List (ℚ × Bool) := [(0, false), (2, false), (2, true), (4, true)]

/-- **Per-channel summaries agree, the joint differs.**  Each channel is on for `2` of `[0, 4]` in both logs;
both are on together for `2` in one and for `0` in the other.  A summary that keeps the channels separately
answers every single-channel duration and loses this correlation. -/
theorem marginals_lose_joint :
    scanState step2 (fun s => s.1) (false, false) 0 4 together = 2 ∧
      scanState step2 (fun s => s.1) (false, false) 0 4 apart = 2 ∧
      scanState step2 (fun s => s.2) (false, false) 0 4 together = 2 ∧
      scanState step2 (fun s => s.2) (false, false) 0 4 apart = 2 ∧
      scanState step2 (fun s => s.1 && s.2) (false, false) 0 4 together = 2 ∧
      scanState step2 (fun s => s.1 && s.2) (false, false) 0 4 apart = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [scanState, step2, together, apart]

/-- **The pair summary answers the joint query** — it is the whole state here; in `n` channels it is two of
them (`toggle_summary` with `k = 2`). -/
theorem pair_summary (Q : Bool × Bool → Bool) (s : Bool × Bool) (t c : ℚ) (l : List (ℚ × Bool)) :
    scanState step2 (fun s => Q (id s)) s t c l = scanState step2 Q s t c l :=
  scanState_summary step2 id step2 (fun _ _ => rfl) Q s t c l

end Cascade.Procedure
