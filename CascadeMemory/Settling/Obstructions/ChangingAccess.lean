import CascadeMemory.Inquiry.DisturbingTests.StrategyTraps
import CascadeMemory.Settling.Obstructions.AdversarySystems

/-!
# Failure to settle while access changes

What may be read depends on a state that the readings change (`SettleableFrom`).

* **An allowance suffices** (`exists_settles_iff_exists_settleableFrom`). If every accessible test has finitely many
  outcomes, a family is settled by some strategy that asks accessible tests only iff it is settleable within some
  allowance.
* **One adversary for all allowances** (`forall_not_settles_usesOnlyFrom_iff`, `forall_not_settleableFrom_iff`). No
  strategy that asks accessible tests only settles the family iff the state with the family lies in one set of such
  pairs whose families have no common response and in which every accessible test has an outcome that stays in the
  set. With finitely many outcomes that is also when no allowance suffices.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Set Remedies _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type}

/-- From state `q`, `σ` asks only tests accessible in the state then reached, with the states of `Tree.WithinFrom`. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.UsesOnlyFrom (acc : Q → Set ι)
    (next : Q → ι → O → Q) : Q → Tree ι O Y → Prop
  | _, .done _ => True
  | q, .ask i k => i ∈ acc q ∧ ∀ o, (k o).UsesOnlyFrom acc next (next q i o)

variable {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ} {Γ : Set X}

private theorem usesOnlyFrom_of_withinFrom {σ : Tree ι O Y} (h : σ.WithinFrom acc next q n) :
    σ.UsesOnlyFrom acc next q := by
  induction σ generalizing q n with
  | done => trivial
  | ask i k ih => cases n with
    | zero => exact h.elim
    | succ n => exact ⟨h.1, fun o => ih o (h.2 o)⟩

private theorem withinFrom_mono {m : ℕ} (hnm : n ≤ m) {σ : Tree ι O Y} (h : σ.WithinFrom acc next q n) :
    σ.WithinFrom acc next q m := by
  induction σ generalizing q n m with
  | done => cases m <;> trivial
  | ask i k ih =>
    obtain _ | n := n
    · exact h.elim
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨h.1, fun o => ih o (by omega) (h.2 o)⟩

theorem settleableFrom_zero_iff : SettleableFrom R t acc next q 0 Γ ↔ Γ ∈ mentionSome R := by
  constructor
  · rintro ⟨_ | _, hw, hs⟩
    exacts [⟨_, hs⟩, hw.elim]
  · exact fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩

theorem settleableFrom_succ_iff : SettleableFrom R t acc next q (n + 1) Γ ↔
    Γ ∈ mentionSome R ∨ ∃ i ∈ acc q, ∀ o, SettleableFrom R t acc next (next q i o) n (cell t Γ i o) := by
  constructor
  · rintro ⟨_ | ⟨i, k⟩, hw, hs⟩
    exacts [.inl ⟨_, hs⟩, .inr ⟨i, settlesFrom_ask_iff.1 ⟨k, hw, hs⟩⟩]
  · rintro (⟨y, hy⟩ | ⟨i, h⟩)
    exacts [⟨.done y, trivial, hy⟩, (settlesFrom_ask_iff.2 h).imp' _ fun _ h => h]

theorem exists_settles_iff_exists_settleableFrom (h : ∀ q, ∀ i ∈ acc q, (range (t i)).Finite) :
    (∃ σ : Tree ι O Y, σ.UsesOnlyFrom acc next q ∧ settles R t σ Γ) ↔ ∃ n, SettleableFrom R t acc next q n Γ := by
  constructor
  · rintro ⟨σ, hw, hs⟩
    induction σ generalizing q Γ with
    | done y => exact ⟨0, .done y, trivial, hs⟩
    | ask i k ih =>
      choose n hn using fun o => ih o (hw.2 o) (hs o)
      obtain ⟨m, hm⟩ := ((h q i hw.1).image n).bddAbove
      refine ⟨m + 1, settleableFrom_succ_iff.2 (.inr ⟨i, hw.1, fun o => ?_⟩)⟩
      by_cases ho : o ∈ range (t i)
      · exact (hn o).imp fun _ h => ⟨withinFrom_mono (hm ⟨o, ho, rfl⟩) h.1, h.2⟩
      · -- some branch below `o` ends in a response, and that response settles the empty cell
        obtain ⟨y⟩ : Nonempty Y := by
          have hσ (σ : Tree ι O Y) : Nonempty Y := by
            induction σ with
            | done y => exact ⟨y⟩
            | ask i k ih => exact ih o
          exact hσ (k o)
        exact ⟨.done y, by cases m <;> trivial, fun x hx => (ho ⟨x, hx.2⟩).elim⟩
  · exact fun ⟨_, σ, hw, hs⟩ => ⟨σ, usesOnlyFrom_of_withinFrom hw, hs⟩

theorem forall_not_settles_usesOnlyFrom_iff :
    (∀ σ : Tree ι O Y, σ.UsesOnlyFrom acc next q → ¬ settles R t σ Γ) ↔ ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧
      ∀ s ∈ C, s.2 ∉ mentionSome R ∧ ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ C := by
  have := Inquiry.DisturbingTests.StrategyTraps.forall_not_wins_iff (s := (q, Γ))
    (wins := fun (σ : Tree ι O Y) (s : Q × Set X) => σ.UsesOnlyFrom acc next s.1 ∧ settles R t σ s.2)
    (ok := fun s i => i ∈ acc s.1) (next := fun s i o => (next s.1 i o, cell t s.2 i o))
    fun i k s => by simp [Tree.UsesOnlyFrom, settles, forall_and, and_assoc]
  simp only [not_and] at this
  refine this.trans (exists_congr fun C => and_congr_right fun _ => forall₂_congr fun s _ => and_congr_left' ?_)
  exact ⟨fun h ⟨y, hy⟩ => h y trivial hy, fun h y _ hy => h ⟨y, hy⟩⟩

theorem forall_not_settleableFrom_iff (h : ∀ q, ∀ i ∈ acc q, (range (t i)).Finite) :
    (∀ n, ¬ SettleableFrom R t acc next q n Γ) ↔ ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧
      ∀ s ∈ C, s.2 ∉ mentionSome R ∧ ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ C := by
  rw [← not_exists, ← exists_settles_iff_exists_settleableFrom h, ← forall_not_settles_usesOnlyFrom_iff]
  simp only [not_exists, not_and]

end Cascade.Settling.Obstructions
