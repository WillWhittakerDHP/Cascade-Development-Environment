import CascadeMemory.Reports.FaultLedger.OrderEffects
import CascadeMemory.Reports.FaultLedger.TransmissionAutomaton

/-!
# Which logs have the same transmission cost after every continuation

* The transmission cost of a log depends only on which runs there are, not on their order
  (`transmission_eq_of_runs_perm`).
* If contentless entries are dropped before the runs are formed, withdrawing the content of a report has the same effect
  as deleting the report, in every log (`transSkip_withdrawAt`).
* Two logs have the same costs after every continuation exactly when they have the same penalty now and, at every
  history, the same logger whose open run is already charged, if any (`future_transmission_eq_iff`).  This is coarser
  than the state of the automaton in `TransmissionAutomaton` (`runAuto_not_coarsest`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.TransmissionRule

open Examples.WallWetness OrderEffects TransmissionAutomaton

theorem transmission_eq_of_runs_perm (d : ℕ) {xs ys : List Examples.WallWetness.Report}
    (h : (runs xs).Perm (runs ys)) : transmission d xs = transmission d ys :=
  funext fun _ => congrArg _ ((h.filter _).map _).sum_eq

theorem transSkip_withdrawAt (d i : ℕ) (xs : List Examples.WallWetness.Report) :
    transSkip d (withdrawAt i xs) = transSkip d (deleteAt i xs) := by
  have (i : ℕ) : (withdrawAt i xs).filter (·.content.isSome) = (deleteAt i xs).filter (·.content.isSome) := by
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons r xs ih => cases i <;> simp [withdrawAt, deleteAt, Report.withdraw, List.filter_cons, ih]
  funext h
  simp only [transSkip, this]

/-- The logger whose run is open at the end of the log and already charged at `h`, if there is one.  The
automaton's first number is `⊤` when a report of the open run is violated at `h`. -/
def chargedOpen (xs : List Examples.WallWetness.Report) (h : H) : Option Src :=
  (runAuto xs).opn.filter fun s => s.isLogger ∧ (runAuto xs).u0 h = ⊤

theorem transPen_chargedOpen_snoc (xs : List Examples.WallWetness.Report) (r : Examples.WallWetness.Report) (h : H) :
    transPen (xs ++ [r]) h = transPen xs h + (if r.viol h ∧ chargedOpen xs h ≠ some r.src then r.src.cost else 0) ∧
      chargedOpen (xs ++ [r]) h = if r.viol h then (some r.src).filter (·.isLogger) else
        (chargedOpen xs h).filter (· = r.src) := by
  have pen (xs) : (transPen xs h : WithTop ℕ) = min ((runAuto xs).u0 h) ((runAuto xs).u1 h) :=
    (min_eq_penRuns (inv_runAuto xs) h).symm
  have open_cost (xs) : (runAuto xs).u0 h ≠ ⊤ → ∀ s ∈ (runAuto xs).opn,
      (runAuto xs).u1 h = (runAuto xs).u0 h + (s.cost : WithTop ℕ) := by
    induction xs using List.reverseRecOn with
    | nil => simp [runAuto, init]
    | append_singleton xs a ih =>
      rw [runAuto_snoc, step]
      split_ifs with hc
      · cases ho : (runAuto xs).opn <;> simp_all [cont]
      · by_cases hv : a.viol h = true <;> simp [hv]
  have key (st : St) (p p' : ℕ) (hp : (p : WithTop ℕ) = min (st.u0 h) (st.u1 h))
      (hp' : (p' : WithTop ℕ) = min ((step st r).u0 h) ((step st r).u1 h))
      (hc : st.u0 h ≠ ⊤ → ∀ s ∈ st.opn, st.u1 h = st.u0 h + (s.cost : WithTop ℕ)) :
      p' = p + (if r.viol h ∧ (st.opn.filter fun s => s.isLogger ∧ st.u0 h = ⊤) ≠ some r.src then r.src.cost else 0) ∧
        ((step st r).opn.filter fun s => s.isLogger ∧ (step st r).u0 h = ⊤) =
          if r.viol h then (some r.src).filter (·.isLogger) else
            (st.opn.filter fun s => s.isLogger ∧ st.u0 h = ⊤).filter (· = r.src) := by
    obtain ⟨opn, u0, u1⟩ := st
    have hm : min (u0 h) (u1 h) ≠ ⊤ := hp ▸ WithTop.coe_ne_top
    rw [← Nat.cast_inj (R := WithTop ℕ), hp', Nat.cast_add, hp]
    clear hp hp'
    by_cases ho : cont opn r = true
    · rw [step, if_pos ho]
      rcases opn with _ | s <;> simp only [cont, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at ho
      obtain ⟨rfl, hs⟩ := ho
      by_cases hv : r.viol h = true <;> by_cases ha : u0 h = ⊤ <;> simp_all [Option.filter_some]
    · rw [step, if_neg ho]
      have hn (e : opn = some r.src) : r.src.isLogger = false := by simpa [e, cont] using ho
      by_cases hv : r.viol h = true <;> simp [hv, hm, Option.filter_some]
      · intro e hs; simp [hn e] at hs
      · refine (Option.filter_eq_none_iff.2 fun s e => ?_).symm
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨hs, -⟩, rfl⟩; simp [hn e] at hs
  simp only [chargedOpen]
  have h₂ := pen (xs ++ [r])
  rw [runAuto_snoc] at h₂ ⊢
  exact key _ _ _ (pen xs) h₂ (open_cost xs)

theorem future_transmission_eq_iff (d : ℕ) (xs xs' : List Examples.WallWetness.Report) :
    (∀ ys, transmission d (xs ++ ys) = transmission d (xs' ++ ys)) ↔
      transPen xs = transPen xs' ∧ chargedOpen xs = chargedOpen xs' := by
  constructor
  · intro e
    have pen (ys h) : transPen (xs ++ ys) h = transPen (xs' ++ ys) h := Nat.add_left_cancel (congrFun (e ys) h)
    have e₀ (h) : transPen xs h = transPen xs' h := by simpa using pen [] h
    refine ⟨funext e₀, funext fun h => Option.ext fun s => ?_⟩
    have := pen [⟨s, some (0, !h 0)⟩] h
    have hs : 0 < s.cost := by cases s <;> decide
    simp only [transPen_chargedOpen_snoc, e₀ h, Report.viol] at this
    by_cases h₁ : chargedOpen xs h = some s <;> by_cases h₂ : chargedOpen xs' h = some s <;> simp_all
  · rintro ⟨e₁, e₂⟩ ys
    have : transPen (xs ++ ys) = transPen (xs' ++ ys) ∧ chargedOpen (xs ++ ys) = chargedOpen (xs' ++ ys) := by
      induction ys using List.reverseRecOn with
      | nil => simpa using ⟨e₁, e₂⟩
      | append_singleton ys r ih =>
        simp only [← List.append_assoc, funext_iff, transPen_chargedOpen_snoc, ih, implies_true, and_self]
    funext h
    simp only [transmission, this.1]

theorem runAuto_not_coarsest : (runAuto [C]).u0 ≠ (runAuto [C, X.withdraw]).u0 ∧
    ∀ d ys, transmission d ([C] ++ ys) = transmission d ([C, X.withdraw] ++ ys) :=
  ⟨fun h => absurd (congrFun h WWW) (by decide), fun d => (future_transmission_eq_iff d _ _).2 (by decide)⟩

end Cascade.Reports.FaultLedger.TransmissionRule
