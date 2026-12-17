import Mathlib
import Research.EntryLedger
import Research.GapCodes.PresentationTransfer

/-!
# Local exchange of reports and permutation invariance up to future equivalence

A total deterministic update `δ : S → X → S` (states `S`, reports `X`), extended to lists by
`foldl` (`run`), and a diagnosis `D : S → α`.  Future equivalence `FutEq δ D s t` says that
`s` and `t` give the same diagnosis after every list of further reports.

`FutEq δ D` is `CascadeResearch.Revision.Fut δ D Set.univ` of research card pg9r8kkf (§1), whose
Lean lives only at an experimental commit; it is restated here self-contained, for the
repertoire of all reports.

Main results
* `futEq_equivalence`, `FutEq.step`, `FutEq.after`: an equivalence and a congruence.
* `perm_futEq_of_exchangeOn`: local exchange (up to `FutEq`) of `Y`-reports at every state of a
  `δ`-closed set `R` gives `FutEq` for every permutation of a list of `Y`-reports, from any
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


@[simp] theorem run_cons (δ : S → X → S) (s : S) (x : X) (xs : List X) :
    EntryLedger.runOps δ s (x :: xs) = EntryLedger.runOps δ (δ s x) xs := rfl


/-- Future equivalence: the same diagnosis after every list of further reports. -/
def FutEq (δ : S → X → S) (D : S → α) (s t : S) : Prop :=
  ∀ ys : List X, D (EntryLedger.runOps δ s ys) = D (EntryLedger.runOps δ t ys)

section Basic

variable {δ : S → X → S} {D : S → α}

/-- Future-equivalent states have the same present diagnosis (the empty continuation). -/
theorem FutEq.diag {s t : S} (h : FutEq δ D s t) : D s = D t := h []

/-- Future equivalence is an equivalence relation. -/
theorem futEq_equivalence : Equivalence (FutEq δ D) :=
  ⟨fun _ _ => rfl, fun h ys => (h ys).symm, fun h₁ h₂ ys => (h₁ ys).trans (h₂ ys)⟩

/-- Congruence for one report. -/
theorem FutEq.step {s t : S} (h : FutEq δ D s t) (x : X) : FutEq δ D (δ s x) (δ t x) :=
  fun ys => h (x :: ys)

/-- Congruence for a list of reports. -/
theorem FutEq.after {s t : S} (h : FutEq δ D s t) (xs : List X) :
    FutEq δ D (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ t xs) := fun ys => by
  rw [← CascadeResearch.B015.Transfer.runOps_append, ← CascadeResearch.B015.Transfer.runOps_append]; exact h _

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
  exact ⟨xs ++ [x], by rw [CascadeResearch.B015.Transfer.runOps_append]; rfl⟩

/-- Local exchange of `Y`-reports, up to future equivalence, at every state of `R`. -/
def ExchangeOn (δ : S → X → S) (D : S → α) (R : Set S) (Y : Set X) : Prop :=
  ∀ s ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, FutEq δ D (δ (δ s x) y) (δ (δ s y) x)

section Exchange

variable {δ : S → X → S} {D : S → α} {R : Set S} {Y : Set X}

/-- **Local exchange gives permutation invariance.**  If `R` is closed under `δ` and any two
`Y`-reports exchange up to future equivalence at every state of `R`, then from any state of `R`
every permutation of a list of `Y`-reports leads to a future-equivalent state. -/
theorem perm_futEq_of_exchangeOn (hR : ClosedUnder δ R) (hex : ExchangeOn δ D R Y)
    {xs xs' : List X} (hp : xs.Perm xs') (hY : ∀ x ∈ xs, x ∈ Y) :
    ∀ s ∈ R, FutEq δ D (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') := by
  revert hY
  induction hp with
  | nil => intro _ s _; exact futEq_equivalence.refl _
  | cons x _ ih =>
    intro hY s hs
    simp only [run_cons]
    exact ih (fun a ha => hY a (List.mem_cons_of_mem _ ha)) _ (hR s hs x)
  | swap x y l =>
    intro hY s hs
    simp only [run_cons]
    exact (hex s hs y (hY y (by simp)) x (hY x (by simp))).after l
  | trans h₁ _ ih₁ ih₂ =>
    intro hY s hs
    exact futEq_equivalence.trans (ih₁ hY s hs)
      (ih₂ (fun a ha => hY a (h₁.mem_iff.mpr ha)) s hs)

/-- **Block permutation inside a longer history.**  With exchange for `Y`-reports on a closed
`R`, permuting a block of `Y`-reports between an arbitrary prefix and an arbitrary suffix gives
future-equivalent states. -/
theorem block_perm_futEq (hR : ClosedUnder δ R) (hex : ExchangeOn δ D R Y) {s : S}
    (hs : s ∈ R) (pre suf : List X) {b b' : List X} (hp : b.Perm b') (hY : ∀ x ∈ b, x ∈ Y) :
    FutEq δ D (EntryLedger.runOps δ s (pre ++ b ++ suf)) (EntryLedger.runOps δ s (pre ++ b' ++ suf)) := by
  simp only [CascadeResearch.B015.Transfer.runOps_append]
  exact (perm_futEq_of_exchangeOn hR hex hp hY _ (hR.runMem hs pre)).after suf

/-- On a closed set, local exchange is equivalent to permutation invariance of `Y`-lists. -/
theorem exchangeOn_iff_perm (hR : ClosedUnder δ R) :
    ExchangeOn δ D R Y ↔
      ∀ s ∈ R, ∀ xs xs' : List X, xs.Perm xs' → (∀ x ∈ xs, x ∈ Y) →
        FutEq δ D (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') := by
  constructor
  · intro hex s hs xs xs' hp hY
    exact perm_futEq_of_exchangeOn hR hex hp hY s hs
  · intro h s hs x hx y hy
    have := h s hs [x, y] [y, x] (List.Perm.swap y x []) (by simp [hx, hy])
    simpa using this

/-- The case `Y = univ`: all reports exchange at every state of a closed `R`. -/
theorem perm_futEq (hR : ClosedUnder δ R)
    (hex : ∀ s ∈ R, ∀ x y : X, FutEq δ D (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ R) {xs xs' : List X} (hp : xs.Perm xs') :
    FutEq δ D (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') :=
  perm_futEq_of_exchangeOn (Y := Set.univ) hR (fun s hs x _ y _ => hex s hs x y) hp
    (fun _ _ => trivial) s hs

/-- After any common continuation, permuted histories give the same diagnosis. -/
theorem perm_continuation (hR : ClosedUnder δ R)
    (hex : ∀ s ∈ R, ∀ x y : X, FutEq δ D (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ R) {xs xs' : List X} (hp : xs.Perm xs') (zs : List X) :
    D (EntryLedger.runOps δ s (xs ++ zs)) = D (EntryLedger.runOps δ s (xs' ++ zs)) := by
  rw [CascadeResearch.B015.Transfer.runOps_append, CascadeResearch.B015.Transfer.runOps_append]; exact perm_futEq hR hex hs hp zs

/-- The reachable-set instance: exchange at every state reachable from `s₀`. -/
theorem reachable_perm_futEq {s₀ : S}
    (hex : ∀ s ∈ Reachable δ s₀, ∀ x y : X, FutEq δ D (δ (δ s x) y) (δ (δ s y) x))
    {s : S} (hs : s ∈ Reachable δ s₀) {xs xs' : List X} (hp : xs.Perm xs') :
    FutEq δ D (EntryLedger.runOps δ s xs) (EntryLedger.runOps δ s xs') :=
  perm_futEq (reachable_closed δ s₀) hex hs hp

end Exchange

/-! ## Separating examples: the state is the whole log of Boolean reports. -/

namespace AppendLog

/-- Append the report to the log. -/
def δ : List Bool → Bool → List Bool := fun s x => s ++ [x]

theorem run_eq (s ys : List Bool) : EntryLedger.runOps δ s ys = s ++ ys := by
  induction ys generalizing s with
  | nil => simp
  | cons y ys ih => rw [run_cons, ih]; simp [δ]

/-- (a) Diagnosis: the first report, once at least three reports are in. -/
def Dfirst (s : List Bool) : Option Bool := if 3 ≤ s.length then s.head? else none

/-- **(a) Exchange checked only on the present diagnosis is not enough.**  At every state (so
at every reachable state) two-step swaps agree on `Dfirst` now; yet the permuted histories
`[true, false]` and `[false, true]` from the empty log are not future equivalent: after the
continuation `[true]` their diagnoses differ. -/
theorem diag_exchange_not_enough :
    (∀ s : List Bool, ∀ x y : Bool, Dfirst (δ (δ s x) y) = Dfirst (δ (δ s y) x)) ∧
    [true, false].Perm [false, true] ∧
    ¬ FutEq δ Dfirst (EntryLedger.runOps δ [] [true, false]) (EntryLedger.runOps δ [] [false, true]) ∧
    Dfirst (EntryLedger.runOps δ [] ([true, false] ++ [true])) ≠ Dfirst (EntryLedger.runOps δ [] ([false, true] ++ [true])) := by
  refine ⟨?_, List.Perm.swap false true [], ?_, ?_⟩
  · intro s x y
    cases s <;> simp [Dfirst, δ]
  · intro h
    have := h [true]
    simp [δ, Dfirst] at this
  · simp [δ, Dfirst]

/-- (b) Diagnosis: the third report, if any. -/
def Dthird (s : List Bool) : Option Bool := s[2]?

/-- **(b) Exchange at the initial state only is not enough.**  From the empty log every two
reports exchange up to future equivalence; but at the reachable state `[true]` the exchange
fails, and the permutation `[true, true, false]` / `[true, false, true]` from the empty log
gives different diagnoses already now. -/
theorem initial_exchange_not_enough :
    (∀ x y : Bool, FutEq δ Dthird (δ (δ [] x) y) (δ (δ [] y) x)) ∧
    [true] ∈ Reachable δ [] ∧
    ¬ FutEq δ Dthird (δ (δ [true] true) false) (δ (δ [true] false) true) ∧
    [true, true, false].Perm [true, false, true] ∧
    ¬ FutEq δ Dthird (EntryLedger.runOps δ [] [true, true, false]) (EntryLedger.runOps δ [] [true, false, true]) := by
  refine ⟨?_, ⟨[true], rfl⟩, ?_, by decide, ?_⟩
  · intro x y ys
    simp [run_eq, δ, Dthird]
  · intro h
    have := h []
    simp [δ, Dthird] at this
  · intro h
    have := h []
    simp [δ, Dthird] at this

end AppendLog

end B049.ExchangePermutation
