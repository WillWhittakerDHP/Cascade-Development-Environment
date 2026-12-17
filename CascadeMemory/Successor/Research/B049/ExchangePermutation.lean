import Mathlib
import Research.EntryLedger
import Research.GapCodes.PresentationTransfer

/-!
# Local exchange of reports and permutation invariance up to future equivalence

A total deterministic update `δ : S → X → S` (states `S`, reports `X`), extended to lists by
`foldl` (`EntryLedger.runOps`), and a diagnosis `D : S → α`.  Future equivalence
`EntryLedger.Fut δ D Set.univ s t` says that `s` and `t` give the same diagnosis after every list
of further reports: the future equivalence of research card pg9r8kkf (§1) for the repertoire of all
reports.  (This file first restated it as its own `FutEq δ D`.)

Main results
* `futEq_equivalence`, `futEq_step`, `futEq_after`: an equivalence and a congruence.
* `perm_futEq_of_exchangeOn`: local exchange (up to future equivalence) of `Y`-reports at every state of a
  `δ`-closed set `R` gives future equivalence for every permutation of a list of `Y`-reports, from any
  state of `R`.
* `block_perm_futEq`: the same for a block of `Y`-reports placed between an arbitrary prefix and
  an arbitrary suffix.
* `perm_futEq`, `perm_continuation`, `reachable_perm_futEq`: the case `Y = univ`, and the
  reachable-set instance.
* `exchangeOn_iff_perm`: on a closed set, local exchange is equivalent to block permutation
  invariance.
* `AppendLog.diag_exchange_not_enough`, `AppendLog.initial_exchange_not_enough`: the two
  separating examples.
-/

namespace B049.ExchangePermutation

variable {S X α : Type*}


open EntryLedger (Fut)

section Basic

variable {δ : S → X → S} {D : S → α}

/-- Future-equivalent states have the same present diagnosis (the empty continuation). -/
theorem futEq_diag {s t : S} (h : Fut δ D Set.univ s t) : D s = D t := h [] (by simp)

/-- Future equivalence for all reports is an equivalence relation. -/
theorem futEq_equivalence : Equivalence (Fut δ D (Set.univ : Set X)) :=
  ⟨fun _ _ _ => rfl, fun h ys hys => (h ys hys).symm, fun h₁ h₂ ys hys => (h₁ ys hys).trans (h₂ ys hys)⟩

/-- Congruence for one report. -/
theorem futEq_step {s t : S} (h : Fut δ D Set.univ s t) (x : X) : Fut δ D Set.univ (δ s x) (δ t x) :=
  fun ys _ => h (x :: ys) (by simp)

/-- Congruence for a list of reports. -/
theorem futEq_after {s t : S} (h : Fut δ D Set.univ s t) (xs : List X) :
    Fut δ D Set.univ (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ t xs) := fun ys _ => by
  rw [← EntryLedger.runOps_append, ← EntryLedger.runOps_append]; exact h _ (by simp)

end Basic

/-- A set of states closed under every report. -/
def ClosedUnder (δ : S → X → S) (R : Set S) : Prop := ∀ s ∈ R, ∀ x, δ s x ∈ R

theorem ClosedUnder.runMem {δ : S → X → S} {R : Set S} (hR : ClosedUnder δ R) {s : S}
    (hs : s ∈ R) (xs : List X) : EntryLedger.runOps δ s xs ∈ R := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (hR s hs x)

/-- The states reachable from `s₀`. -/
def Reachable (δ : S → X → S) (s₀ : S) : Set S := {s | ∃ xs, EntryLedger.runOps δ s₀ xs = s}

theorem start_mem_reachable (δ : S → X → S) (s₀ : S) : s₀ ∈ Reachable δ s₀ := ⟨[], rfl⟩

theorem reachable_closed (δ : S → X → S) (s₀ : S) : ClosedUnder δ (Reachable δ s₀) := by
  rintro _ ⟨xs, rfl⟩ x
  exact ⟨xs ++ [x], by rw [EntryLedger.runOps_append]; rfl⟩

/-- Local exchange of `Y`-reports, up to future equivalence, at every state of `R`. -/
def ExchangeOn (δ : S → X → S) (D : S → α) (R : Set S) (Y : Set X) : Prop :=
  ∀ s ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, Fut δ D Set.univ (δ (δ s x) y) (δ (δ s y) x)

section Exchange

variable {δ : S → X → S} {D : S → α} {R : Set S} {Y : Set X}

/-- **Local exchange gives permutation invariance.**  If `R` is closed under `δ` and any two
`Y`-reports exchange up to future equivalence at every state of `R`, then from any state of `R`
every permutation of a list of `Y`-reports leads to a future-equivalent state. -/
theorem perm_futEq_of_exchangeOn (hR : ClosedUnder δ R) (hex : ExchangeOn δ D R Y)
    {xs xs' : List X} (hp : xs.Perm xs') (hY : ∀ x ∈ xs, x ∈ Y) :
    ∀ s ∈ R, Fut δ D Set.univ (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') := by
  revert hY
  induction hp with
  | nil => intro _ s _; exact futEq_equivalence.refl _
  | cons x _ ih =>
    intro hY s hs
    simp only [EntryLedger.runOps_cons]
    exact ih (fun a ha => hY a (List.mem_cons_of_mem _ ha)) _ (hR s hs x)
  | swap x y l =>
    intro hY s hs
    simp only [EntryLedger.runOps_cons]
    exact futEq_after (hex s hs y (hY y (by simp)) x (hY x (by simp))) l
  | trans h₁ _ ih₁ ih₂ =>
    intro hY s hs
    exact futEq_equivalence.trans (ih₁ hY s hs)
      (ih₂ (fun a ha => hY a (h₁.mem_iff.mpr ha)) s hs)

/-- **Block permutation inside a longer history.**  With exchange for `Y`-reports on a closed
`R`, permuting a block of `Y`-reports between an arbitrary prefix and an arbitrary suffix gives
future-equivalent states. -/
theorem block_perm_futEq (hR : ClosedUnder δ R) (hex : ExchangeOn δ D R Y) {s : S}
    (hs : s ∈ R) (pre suf : List X) {b b' : List X} (hp : b.Perm b') (hY : ∀ x ∈ b, x ∈ Y) :
    Fut δ D Set.univ (EntryLedger.runOps δ s (pre ++ b ++ suf)) (EntryLedger.runOps δ s (pre ++ b' ++ suf)) := by
  simp only [EntryLedger.runOps_append]
  exact futEq_after (perm_futEq_of_exchangeOn hR hex hp hY _ (hR.runMem hs pre)) suf

/-- On a closed set, local exchange is equivalent to permutation invariance of `Y`-lists. -/
theorem exchangeOn_iff_perm (hR : ClosedUnder δ R) :
    ExchangeOn δ D R Y ↔
      ∀ s ∈ R, ∀ xs xs' : List X, xs.Perm xs' → (∀ x ∈ xs, x ∈ Y) →
        Fut δ D Set.univ (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') := by
  constructor
  · intro hex s hs xs xs' hp hY
    exact perm_futEq_of_exchangeOn hR hex hp hY s hs
  · intro h s hs x hx y hy
    have := h s hs [x, y] [y, x] (List.Perm.swap y x []) (by simp [hx, hy])
    simpa using this

/-- The case `Y = univ`: all reports exchange at every state of a closed `R`. -/
theorem perm_futEq (hR : ClosedUnder δ R)
    (hex : ∀ s ∈ R, ∀ x y : X, Fut δ D Set.univ (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ R) {xs xs' : List X} (hp : xs.Perm xs') :
    Fut δ D Set.univ (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') :=
  perm_futEq_of_exchangeOn (Y := Set.univ) hR (fun s hs x _ y _ => hex s hs x y) hp
    (fun _ _ => trivial) s hs

/-- After any common continuation, permuted histories give the same diagnosis. -/
theorem perm_continuation (hR : ClosedUnder δ R)
    (hex : ∀ s ∈ R, ∀ x y : X, Fut δ D Set.univ (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ R) {xs xs' : List X} (hp : xs.Perm xs') (zs : List X) :
    D (EntryLedger.runOps δ s (xs ++ zs)) = D (EntryLedger.runOps δ s (xs' ++ zs)) := by
  rw [EntryLedger.runOps_append, EntryLedger.runOps_append]; exact perm_futEq hR hex hs hp zs (by simp)

/-- The reachable-set instance: exchange at every state reachable from `s₀`. -/
theorem reachable_perm_futEq {s₀ : S}
    (hex : ∀ s ∈ Reachable δ s₀, ∀ x y : X, Fut δ D Set.univ (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ Reachable δ s₀) {xs xs' : List X} (hp : xs.Perm xs') :
    Fut δ D Set.univ (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') :=
  perm_futEq (reachable_closed δ s₀) hex hs hp

end Exchange

/-! ## Separating examples: the state is the whole log of Boolean reports. -/

namespace AppendLog

/-- Append the report to the log. -/
def δ : List Bool → Bool → List Bool := fun s x => s ++ [x]

theorem run_eq (s ys : List Bool) : EntryLedger.runOps δ s ys = s ++ ys := by
  induction ys generalizing s with
  | nil => simp
  | cons y ys ih => rw [EntryLedger.runOps_cons, ih]; simp [δ]

/-- (a) Diagnosis: the first report, once at least three reports are in. -/
def Dfirst (s : List Bool) : Option Bool := if 3 ≤ s.length then s.head? else none

/-- **(a) Exchange checked only on the present diagnosis is not enough.**  At every state (so
at every reachable state) two-step swaps agree on `Dfirst` now; yet the permuted histories
`[true, false]` and `[false, true]` from the empty log are not future equivalent: after the
continuation `[true]` their diagnoses differ. -/
theorem diag_exchange_not_enough :
    (∀ s : List Bool, ∀ x y : Bool, Dfirst (δ (δ s x) y) = Dfirst (δ (δ s y) x)) ∧
    [true, false].Perm [false, true] ∧
    ¬ Fut δ Dfirst Set.univ (EntryLedger.runOps δ [] [true, false]) (EntryLedger.runOps δ [] [false, true]) ∧
    Dfirst (EntryLedger.runOps δ [] ([true, false] ++ [true])) ≠ Dfirst (EntryLedger.runOps δ [] ([false, true] ++ [true])) := by
  refine ⟨?_, List.Perm.swap false true [], ?_, ?_⟩
  · intro s x y
    cases s <;> simp [Dfirst, δ]
  · intro h
    have := h [true] (by simp)
    simp [δ, Dfirst] at this
  · simp [δ, Dfirst]

/-- (b) Diagnosis: the third report, if any. -/
def Dthird (s : List Bool) : Option Bool := s[2]?

/-- **(b) Exchange at the initial state only is not enough.**  From the empty log every two
reports exchange up to future equivalence; but at the reachable state `[true]` the exchange
fails, and the permutation `[true, true, false]` / `[true, false, true]` from the empty log
gives different diagnoses already now. -/
theorem initial_exchange_not_enough :
    (∀ x y : Bool, Fut δ Dthird Set.univ (δ (δ [] x) y) (δ (δ [] y) x)) ∧
    [true] ∈ Reachable δ [] ∧
    ¬ Fut δ Dthird Set.univ (δ (δ [true] true) false) (δ (δ [true] false) true) ∧
    [true, true, false].Perm [true, false, true] ∧
    ¬ Fut δ Dthird Set.univ (EntryLedger.runOps δ [] [true, true, false]) (EntryLedger.runOps δ [] [true, false, true]) := by
  refine ⟨?_, ⟨[true], rfl⟩, ?_, by decide, ?_⟩
  · intro x y ys _
    simp [run_eq, δ, Dthird]
  · intro h
    have := h [] (by simp)
    simp [δ, Dthird] at this
  · intro h
    have := h [] (by simp)
    simp [δ, Dthird] at this

end AppendLog

end B049.ExchangePermutation
