import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Settling while access changes

What may be read next depends on a state that each reading changes, according to the test and its outcome; the case
stays as it is.  The state may be the set of tests still accessible, from which a reading removes some.

If a set of states is closed under readings and offers exactly the tests of `U` in each of them, settleability from one
of these states is settleability with access `U` (`settleableFrom_iff_settleable`); one state is the case of access that
never changes (`settleable_iff_settleableFrom`).

A strategy that first reads a test settles iff the test is accessible and each outcome's cell is settleable from the
state that the outcome leaves (`settlesFrom_ask_iff`).  When readings remove tests according to their outcomes, the
report of a test that some settling strategy reads first is sufficient (`reportSuffices_of_settlesFrom_ask`).

If the states of a closed set offer only tests of `U`, a strategy that is within an allowance from one of them is within
it with access `U` (`Tree.WithinFrom.within`), so what is settleable from one of them is settleable with access `U`
(`settleable_of_settleableFrom_of_closed`).  In particular, if no reading adds an accessible test, a family settleable
from a state within an allowance is settleable within it by the tests accessible there (`settleable_of_settleableFrom`).

A wait is a visit that reads a test whose outcome is the same at every live case, and it counts against the allowance.
If a strategy that waits first settles the family, so does one that first reads a test offered at once, provided each
outcome of the reading leaves at least the state that the wait leaves, and access and the next state are monotone in the
state (`settles_ask_of_wait`).  The proviso holds for a timetable of visits, where the next state does not depend on the
test or its outcome.

A family is not settleable from a state within an allowance exactly when some sequence of sets of states with families
defeats every reading (`not_settleableFrom_iff`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.Schema
open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type}

/-- From state `q`, `σ` asks at most `n` tests along any branch, each accessible in the state then reached.  In state
`q` the tests `acc q` are accessible, and reading `i` with outcome `o` leads to the state `next q i o`. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinFrom (acc : Q → Set ι)
    (next : Q → ι → O → Q) : Q → Tree ι O Y → ℕ → Prop
  | _, .done _, _ => True
  | _, .ask _ _, 0 => False
  | q, .ask i k, n + 1 => i ∈ acc q ∧ ∀ o, (k o).WithinFrom acc next (next q i o) n

def SettleableFrom (R : X → Y → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (q : Q) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∃ σ : Tree ι O Y, Tree.WithinFrom acc next q σ n ∧ settles R t σ Γ

variable {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ} {Γ : Set X}

theorem settlesFrom_ask_iff {i : ι} :
    (∃ k, Tree.WithinFrom acc next q (.ask i k) (n + 1) ∧ settles R t (.ask i k) Γ) ↔
      i ∈ acc q ∧ ∀ o, SettleableFrom R t acc next (next q i o) n (cell t Γ i o) := by
  refine ⟨fun ⟨k, hw, hs⟩ => ⟨hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩, fun ⟨hi, h⟩ => ?_⟩
  choose k hk using h
  exact ⟨k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinFrom.mono [Preorder Q] (ha : Monotone acc)
    (hn : ∀ i o, Monotone (next · i o)) {q' : Q} (hq : q ≤ q') {σ : Tree ι O Y} (hw : σ.WithinFrom acc next q n) :
    σ.WithinFrom acc next q' n := by
  induction σ generalizing q q' n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨ha hq hw.1, fun o => ih o (hn i o hq) (hw.2 o)⟩

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinFrom.within {S : Set Q} {U : Set ι}
    (hS : ∀ q ∈ S, acc q ⊆ U) (hn : ∀ q ∈ S, ∀ i o, next q i o ∈ S) (hq : q ∈ S) {σ : Tree ι O Y}
    (hw : σ.WithinFrom acc next q n) : σ.Within U n := by
  induction σ generalizing q n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨hS q hq hw.1, fun o => ih o (hn q hq i o) (hw.2 o)⟩

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.Within.withinFrom {S : Set Q} {U : Set ι}
    (hS : ∀ q ∈ S, U ⊆ acc q) (hn : ∀ q ∈ S, ∀ i o, next q i o ∈ S) (hq : q ∈ S) {σ : Tree ι O Y}
    (hw : σ.Within U n) : σ.WithinFrom acc next q n := by
  induction σ generalizing q n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨hS q hq hw.1, fun o => ih o (hn q hq i o) (hw.2 o)⟩

theorem settleable_of_settleableFrom_of_closed {S : Set Q} {U : Set ι} (hS : ∀ q ∈ S, acc q ⊆ U)
    (hn : ∀ q ∈ S, ∀ i o, next q i o ∈ S) (hq : q ∈ S) :
    SettleableFrom R t acc next q n Γ → Settleable R t U n Γ :=
  fun ⟨σ, hw, hs⟩ => ⟨σ, hw.within hS hn hq, hs⟩

theorem settleableFrom_iff_settleable {S : Set Q} {U : Set ι} (hS : ∀ q ∈ S, acc q = U)
    (hn : ∀ q ∈ S, ∀ i o, next q i o ∈ S) (hq : q ∈ S) :
    SettleableFrom R t acc next q n Γ ↔ Settleable R t U n Γ :=
  ⟨settleable_of_settleableFrom_of_closed (fun q hq => (hS q hq).le) hn hq,
    fun ⟨σ, hw, hs⟩ => ⟨σ, hw.withinFrom (fun q hq => (hS q hq).ge) hn hq, hs⟩⟩

theorem settleableFrom_mono [Preorder Q] (ha : Monotone acc) (hn : ∀ i o, Monotone (next · i o))
    {q' : Q} (hq : q ≤ q') : SettleableFrom R t acc next q n Γ → SettleableFrom R t acc next q' n Γ :=
  fun ⟨σ, hw, hs⟩ => ⟨σ, hw.mono ha hn hq, hs⟩

theorem settleable_of_settleableFrom (h : ∀ q i o, acc (next q i o) ⊆ acc q) :
    SettleableFrom R t acc next q n Γ → Settleable R t (acc q) n Γ :=
  settleable_of_settleableFrom_of_closed (S := {q' | acc q' ⊆ acc q}) (fun _ h => h)
    (fun q' hq i o => (h q' i o).trans hq) (Set.Subset.refl _)

theorem settles_ask_of_wait [Preorder Q] (ha : Monotone acc) (hn : ∀ i o, Monotone (next · i o)) {i j : ι} {c : O}
    (hi : i ∈ acc q) (hj : ∀ x ∈ Γ, t j x = c) (hq : ∀ o, next q j c ≤ next q i o)
    (h : ∃ k, Tree.WithinFrom acc next q (.ask j k) (n + 1) ∧ settles R t (.ask j k) Γ) :
    ∃ k, Tree.WithinFrom acc next q (.ask i k) (n + 1) ∧ settles R t (.ask i k) Γ := by
  refine settlesFrom_ask_iff.2 ⟨hi, fun o => settleableFrom_mono ha hn (hq o) ?_⟩
  obtain ⟨σ, hw, hs⟩ := (settlesFrom_ask_iff.1 h).2 c
  exact ⟨σ, hw, settles_mono R t σ (show cell t Γ i o ⊆ cell t Γ j c from fun x hx => ⟨hx.1, hj x hx.1⟩) hs⟩

theorem reportSuffices_of_settlesFrom_ask {D : ι → O → Set ι} {A : Set ι} {i : ι} {k : O → Tree ι O Y}
    (hw : Tree.WithinFrom id (fun A i o => A \ D i o) A (.ask i k) (n + 1)) (hs : settles R t (.ask i k) Γ) (o : O) :
    SettleableFrom R t id (fun A i o => A \ D i o) A n (OutcomeCells.cell Γ (t i) o) :=
  settleableFrom_mono (next := fun A i o => A \ D i o) monotone_id (fun _ _ _ _ h => Set.sdiff_subset_sdiff_left h)
    Set.sdiff_subset
    ((settlesFrom_ask_iff.1 ⟨k, hw, hs⟩).2 o)

theorem not_settleableFrom_iff :
    ¬ SettleableFrom R t acc next q n Γ ↔ ∃ F : ℕ → Set (Q × Set X), (∀ k, ∀ s ∈ F k, s.2 ∉ mentionSome R) ∧
      (∀ k, ∀ s ∈ F (k + 1), ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ F k) ∧ (q, Γ) ∈ F n := by
  refine ⟨fun h => ⟨fun k => {s | ¬ SettleableFrom R t acc next s.1 k s.2}, fun k s hs ⟨y, hy⟩ =>
    hs ⟨.done y, trivial, hy⟩, fun k s hs i hi => ?_, h⟩, ?_⟩
  · by_contra! hc
    obtain ⟨c, hc⟩ := settlesFrom_ask_iff.2 ⟨hi, fun o => not_not.1 (hc o)⟩
    exact hs ⟨_, hc⟩
  · rintro ⟨F, h0, h1, hF⟩ ⟨σ, hw, hs⟩
    induction σ generalizing q n Γ with
    | done y => exact h0 _ _ hF ⟨y, hs⟩
    | ask i k ih =>
      cases n with
      | zero => exact hw
      | succ n =>
        obtain ⟨o, ho⟩ := h1 n _ hF i hw.1
        exact ih o ho (hw.2 o) (hs o)

theorem settleable_iff_settleableFrom {A : Set ι} :
    Settleable R t A n Γ ↔ SettleableFrom R t (fun _ : Unit => A) (fun _ _ _ => ()) () n Γ :=
  (settleableFrom_iff_settleable (S := Set.univ) (by simp) (by simp) trivial).symm

end Cascade.Settling.Remedies
