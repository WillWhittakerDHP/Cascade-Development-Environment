import Mathlib.Data.Set.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases

/-!
# One trial versus two trials

`S : Set H` is a set of possible joint histories; `πA`, `πB` project a history to what A and
B record.  Records `(a, b)` are *one-trial explicable* when a single history yields both, and
*two-trial explicable* when some history yields `a` and some (possibly other) history
yields `b`.
-/

namespace JointIdentification.Trials

variable {H α β : Type*} (S : Set H) (πA : H → α) (πB : H → β)

def OneTrial (a : α) (b : β) : Prop := ∃ h ∈ S, πA h = a ∧ πB h = b

def TwoTrial (a : α) (b : β) : Prop := (∃ h ∈ S, πA h = a) ∧ ∃ h' ∈ S, πB h' = b

/-- Joint image of the histories. -/
def jointImage : Set (α × β) := (fun h => (πA h, πB h)) '' S

theorem oneTrial_iff_mem_jointImage (a : α) (b : β) :
    OneTrial S πA πB a b ↔ (a, b) ∈ jointImage S πA πB := by
  simp [OneTrial, jointImage]

theorem twoTrial_iff_mem_prod (a : α) (b : β) :
    TwoTrial S πA πB a b ↔ (a, b) ∈ (πA '' S) ×ˢ (πB '' S) := by
  simp [TwoTrial]

/-- Any one-trial explanation yields a two-trial explanation (use the same history twice). -/
theorem OneTrial.twoTrial {a : α} {b : β} (h : OneTrial S πA πB a b) :
    TwoTrial S πA πB a b := by
  obtain ⟨h, hS, ha, hb⟩ := h
  exact ⟨⟨h, hS, ha⟩, ⟨h, hS, hb⟩⟩

theorem jointImage_subset_prod : jointImage S πA πB ⊆ (πA '' S) ×ˢ (πB '' S) := by
  rintro ⟨a, b⟩ hab
  exact (twoTrial_iff_mem_prod S πA πB a b).1
    (((oneTrial_iff_mem_jointImage S πA πB a b).2 hab).twoTrial)

/-- The converse holds for every record iff the joint image is the full rectangle of its
marginals. -/
theorem twoTrial_imp_oneTrial_iff_rectangle :
    (∀ a b, TwoTrial S πA πB a b → OneTrial S πA πB a b) ↔
      jointImage S πA πB = (πA '' S) ×ˢ (πB '' S) := by
  constructor
  · intro H
    refine (jointImage_subset_prod S πA πB).antisymm ?_
    rintro ⟨a, b⟩ hab
    exact (oneTrial_iff_mem_jointImage S πA πB a b).1
      (H a b ((twoTrial_iff_mem_prod S πA πB a b).2 hab))
  · intro H a b h
    rw [oneTrial_iff_mem_jointImage, H, ← twoTrial_iff_mem_prod]
    exact h

/-- Records can favour two trials over one (two-trial explicable, one-trial inexplicable)
exactly when the joint image is not a rectangle. -/
theorem exists_twoTrial_not_oneTrial_iff :
    (∃ a b, TwoTrial S πA πB a b ∧ ¬ OneTrial S πA πB a b) ↔
      jointImage S πA πB ≠ (πA '' S) ×ˢ (πB '' S) := by
  rw [Ne, ← twoTrial_imp_oneTrial_iff_rectangle]
  push Not
  rfl

/-- No record refutes the two-trial reading while admitting a one-trial reading:
there is no `(a, b)` with a one-trial explanation and no two-trial explanation. -/
theorem not_exists_oneTrial_not_twoTrial :
    ¬ ∃ a b, OneTrial S πA πB a b ∧ ¬ TwoTrial S πA πB a b := by
  rintro ⟨a, b, h1, h2⟩
  exact h2 h1.twoTrial

/-! ## Concrete instance

Three histories `0, 1, 2 : Fin 3`, with A-records `0, 0, 1` and B-records `0, 1, 0`.
The record `(0, 0)` has exactly one one-trial reconstruction (history `0`), yet it is also
two-trial explicable by two *distinct* histories, neither of which is that reconstruction
(history `1` for A, history `2` for B).  The joint image misses `(1, 1)`, so it is not a
rectangle. -/

def exA : Fin 3 → ℕ := ![0, 0, 1]
def exB : Fin 3 → ℕ := ![0, 1, 0]

theorem example_unique_oneTrial :
    ∃! h, h ∈ (Set.univ : Set (Fin 3)) ∧ exA h = 0 ∧ exB h = 0 := by
  refine ⟨0, ⟨trivial, rfl, rfl⟩, ?_⟩
  rintro h ⟨-, ha, hb⟩
  fin_cases h <;> simp_all [exA, exB]

theorem example_twoTrial_distinct :
    exA 1 = 0 ∧ exB 2 = 0 ∧ (1 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧
      TwoTrial Set.univ exA exB 0 0 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ⟨1, trivial, rfl⟩, ⟨2, trivial, rfl⟩⟩

theorem example_not_rectangle :
    TwoTrial Set.univ exA exB 1 1 ∧ ¬ OneTrial Set.univ exA exB 1 1 ∧
      jointImage Set.univ exA exB ≠ (exA '' Set.univ) ×ˢ (exB '' Set.univ) := by
  have h2 : TwoTrial Set.univ exA exB 1 1 := ⟨⟨2, trivial, rfl⟩, ⟨1, trivial, rfl⟩⟩
  have h1 : ¬ OneTrial Set.univ exA exB 1 1 := by
    rintro ⟨h, -, ha, hb⟩
    fin_cases h <;> simp_all [exA, exB]
  exact ⟨h2, h1, (exists_twoTrial_not_oneTrial_iff _ _ _).1 ⟨1, 1, h2, h1⟩⟩

end JointIdentification.Trials
