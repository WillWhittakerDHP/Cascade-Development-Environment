import CascadeMemory.Observation.Retention.DeclaredQuestions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# How many states a horizon tells apart

Take the states that words of exactly `n` operations reach from one state, and call two of them alike when every word of
at most `h` further operations gives them the same answer.  With `k` operations and `m` answers, both finite, there are
at most `k ^ n` classes and at most `m ^ q`, with `q` the number of words of length at most `h` (`classes_le`).  For
each `n` and `h` the smaller of the two bounds is attained in the system whose states are tables of future answers, from
a starting state chosen for that `n` and `h` (`exists_classes_eq`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Withdrawal.Ledgers.EntryLedger (runOps)

variable {S Op O : Type}

/-- The answers after every word of at most `h` operations. -/
def upTo (act : S → Op → S) (obs : S → O) (h : ℕ) (s : S) (w : {w : List Op // w.length ≤ h}) : O :=
  obs (runOps act s w)

/-- The number of classes, at horizon `h`, of the states reached from `s` by words of length `n`. -/
noncomputable def classes (act : S → Op → S) (obs : S → O) (s : S) (n h : ℕ) : ℕ :=
  Nat.card (Set.range fun w : List.Vector Op n => upTo act obs h (runOps act s w.1))

variable [Finite Op] [Finite O]

instance (h : ℕ) : Finite {w : List Op // w.length ≤ h} := (List.finite_length_le Op h).to_subtype

private theorem card_words (n : ℕ) : Nat.card (List.Vector Op n) = Nat.card Op ^ n := by
  cases nonempty_fintype Op
  rw [Nat.card_eq_fintype_card, card_vector, Nat.card_eq_fintype_card]

private theorem exists_card_range (A B : Type) [Finite A] [Finite B] [Nonempty B] :
    ∃ g : A → B, Nat.card (Set.range g) = min (Nat.card A) (Nat.card B) := by
  cases nonempty_fintype A
  cases nonempty_fintype B
  rcases le_total (Nat.card A) (Nat.card B) with h | h
  · obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
    exact ⟨g, by rw [min_eq_left h, Nat.card_range_of_injective g.injective]⟩
  · obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
    have : Nonempty A := ⟨g (Classical.arbitrary B)⟩
    exact ⟨_, by rw [min_eq_right h, (Function.invFun_surjective g.injective).range_eq, Nat.card_univ]⟩

theorem classes_le (act : S → Op → S) (obs : S → O) (s : S) (n h : ℕ) :
    classes act obs s n h ≤ min (Nat.card Op ^ n) (Nat.card O ^ Nat.card {w : List Op // w.length ≤ h}) := by
  refine le_min ?_ ?_
  · rw [← card_words]
    exact Finite.card_range_le _
  · rw [← Nat.card_fun]
    exact Finite.card_subtype_le _

theorem exists_classes_eq [Nonempty O] (n h : ℕ) :
    ∃ s, classes (S := List Op → O) (fun s o w => s (o :: w)) (fun s => s []) s n h =
      min (Nat.card Op ^ n) (Nat.card O ^ Nat.card {w : List Op // w.length ≤ h}) := by
  classical
  obtain ⟨g, hg⟩ := exists_card_range (List.Vector Op n) ({w : List Op // w.length ≤ h} → O)
  rw [card_words, Nat.card_fun] at hg
  have hrun : ∀ (w v : List Op) (s : List Op → O), runOps (fun s o w => s (o :: w)) s w v = s (w ++ v) := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons o w ih => intro v s; exact ih v _
  refine ⟨fun u => if hu : n ≤ u.length ∧ u.length ≤ n + h then
    g ⟨u.take n, by simp [hu.1]⟩ ⟨u.drop n, by simp; omega⟩ else Classical.arbitrary O, ?_⟩
  rw [← hg, classes]
  congr 3
  funext w v
  have hw := w.2
  have hv := v.2
  simp only [upTo, hrun, List.append_nil]
  rw [dif_pos (by simp; omega)]
  exact congrArg₂ g (Subtype.ext (List.take_left' hw)) (Subtype.ext (List.drop_left' hw))

end Cascade.Observation.Retention
