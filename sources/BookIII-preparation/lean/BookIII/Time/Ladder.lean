import BookIII.Records.Recorder
import BookIII.Procedures.Evaluator
import BookIII.Source.Coordinates
import Cascade.Agreement

/-!
# BookIII.Time.Ladder — what order gives, what an interval gives, what a law gives; and record revision

Claims of the earlier generations (Gen2 *Elements* Books II and VII, the stable specification) with real
mathematical content, as checked statements.

* **A law holds on its declared interval and says nothing beyond it** (Gen2 THM VII.7a: a law needs an
  explicit domain, or interpolation silently licenses forecast).  `forecast_free_beyond_domain`: for every
  interval law, a behaviour admissible on `[a, b]` can be continued to ANY present at a later time and stay
  admissible on `[a, b]`.  Order-only; it is the law's `ext`.
* **Order gives no magnitude** (Gen2 NR′.1).  `Cascade.Record.Furnace.untimed_log_field`: the same operations
  in the same order, every duration.  **An interval and two endpoint readings give a finite difference and
  nothing between** (rung 3 against rung 4): `finite_difference_suffOn`, with
  `Cascade.Time.timeAbove_field_antitone`.  **A rate law gives the interior** (rung 5) when it is attained:
  `Cascade.Time.timeAbove_field_rate`.
  `finite_difference_weaker`: the difference asserts strictly less than the two readings it was computed from
  (Gen2 THM VII.7; Gen3 FUT-83).
* **Record revision needs a standing law** (Gen2 Book II: "later wins is not derivable").
  `conflicting_entries_empty`: two entries about one valid time with different values leave no admissible
  case; `laterWins_reads_order`: a "latest entry wins" reading gives different answers for the two append
  orders of the same two entries.  The entries alone do not say which reading is in force.
* **A change that respects a summary** (Cascade 3.0.0 Part IX, `recordTracks_of_semiconj`).
  `summary_respects`: a summary with its own step law is respected by every operation, in the sense of the
  current `Cascade.Agreement.Respects`; `Cascade.Procedure.scanState_summary` is that fact iterated along a
  log.
-/

set_option autoImplicit false

namespace Cascade.Time

open ASIMath Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## A law and its domain -/

section Domain
variable {T V : Type} [LE T] [Std.IsLinearOrder T]

open Classical in
/-- **A law is silent beyond its interval.**  If `p` is admissible on `[a, b]` and `c` is later than `b`, then
for every present `v` there is a behaviour admissible on `[a, b]`, equal to `p` there, with value `v` at `c`.
What holds at `c` needs a law declared on an interval containing `c`. -/
theorem forecast_free_beyond_domain (L : ILaw T V) {a b c : T} {p : T → V} (h : L.Adm a b p) (hc : ¬ c ≤ b)
    (v : V) : ∃ q : T → V, L.Adm a b q ∧ (∀ t, a ≤ t → t ≤ b → q t = p t) ∧ q c = v := by
  refine ⟨fun t => if t ≤ b then p t else v, L.ext (fun t _ h2 => by simp [h2]) h, fun t _ h2 => by simp [h2],
    by simp [hc]⟩

end Domain

/-! ## A finite difference -/

/-- **The retrospective finite difference is a function of the two endpoint readings**, on every family of
profiles — and of nothing else. -/
theorem finite_difference_suffOn (Γ : Set (ℝ → ℝ)) (a b : ℝ) :
    SuffOn Γ (fun ℓ => ℓ b - ℓ a) (fun ℓ => (ℓ a, ℓ b)) (fun r => r.2 - r.1) := fun _ _ => rfl

/-- **The finite difference asserts strictly less than its grounds** (Gen2 THM VII.7, "the weakening
theorem"; Gen3 FUT-83).  Every profile with the two endpoint readings has the difference; a profile with both
readings shifted has the difference and neither reading.  The statistic neither projects nor ranks: it is a
weaker statement than the entries it was computed from. -/
theorem finite_difference_weaker (a b x y : ℝ) (hab : a ≠ b) :
    {ℓ : ℝ → ℝ | ℓ a = x ∧ ℓ b = y} ⊂ {ℓ : ℝ → ℝ | ℓ b - ℓ a = y - x} := by
  refine ⟨fun ℓ h => ?_, fun hsub => ?_⟩
  · show ℓ b - ℓ a = y - x
    rw [h.1, h.2]
  · have hmem : (fun t : ℝ => if t = a then x + 1 else y + 1) ∈ {ℓ : ℝ → ℝ | ℓ b - ℓ a = y - x} := by
      show (if b = a then x + 1 else y + 1) - (if a = a then x + 1 else y + 1) = y - x
      rw [if_neg (Ne.symm hab), if_pos rfl]; ring
    have h := (hsub hmem).1
    simp only [if_pos] at h
    linarith

/-! ## Record revision -/

/-- A claim about one valve at one valid time: open, or closed. -/
abbrev Claim := Bool

/-- **Two entries about one valid time with different values leave no admissible case.**  Without a standing
law that retires one of them, the record is contradictory, not revised. -/
theorem conflicting_entries_empty :
    restrict (restrict (Set.univ : Set Bool) fun s => s = true) (fun s => s = false) = ∅ := by
  ext s
  simp only [restrict, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  exact Bool.noConfusion (h1.symm.trans h2)

/-- The reading "the latest entry is in force". -/
def laterWins (ρ : List Claim) : Option Claim := ρ.getLast?

/-- **"Later wins" reads the append order**: the same two entries, appended in the two orders, give opposite
answers.  So the entries as a set do not determine the answer; the standing law and the order it reads are
supplied. -/
theorem laterWins_reads_order :
    laterWins [true, false] = some false ∧ laterWins [false, true] = some true ∧
      ([true, false] : List Claim).Perm [false, true] :=
  ⟨rfl, rfl, List.Perm.swap _ _ _⟩

/-- A change over time is a different thing: claims at DIFFERENT valid times are jointly admissible (the
recovered `Preservation.Basis.change_is_consistent`), while the same two claims at one time are not
(`same_time_conflict_empty`). -/
theorem change_is_not_conflict :
    (Preservation.Basis.atTime 2019 .p60 ∩ Preservation.Basis.atTime 2023 .p200).Nonempty ∧
      Preservation.Basis.atTime 2019 .p60 ∩ Preservation.Basis.atTime 2019 .p200 = ∅ :=
  ⟨Preservation.Basis.change_is_consistent, Preservation.Basis.same_time_conflict_empty⟩

/-! ## Changes that respect a summary -/

/-- **A summary with its own step law is respected by every operation**: presents that agree on the summary
still agree on it after the operation. -/
theorem summary_respects {O S σ : Type} (step : O → S → S) (π : S → σ) (stepσ : O → σ → σ)
    (hπ : ∀ o s, π (step o s) = stepσ o (π s)) (o : O) :
    Cascade.Agreement.Respects (fun (_ : Unit) (s : S) => π s) (step o) := fun m m' h _ => by
  show π (step o m) = π (step o m')
  rw [hπ, hπ, show π m = π m' from h ()]

end Cascade.Time
