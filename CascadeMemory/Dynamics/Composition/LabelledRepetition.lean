import CascadeMemory.Dynamics.Courses.Excursions
import CascadeMemory.Histories.JointReturns.SharedOccurrences

/-!
# A joint course repeats for as long as its labels do

When the label and the present value of `g` determine the next value of `g`, a return of `g` is followed by the same
values for as long as the labels after the two occasions agree (`repeat_of_labels`).  For a synchronous composition,
`g` can be the joint present when both parts are deterministic (`Deterministic.sync`), and the present of one part when
only that part is (`sync_snd_repeat`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Composition
open Runs Courses Histories.JointReturns
open Bisimulation (LTS)

variable {X Y L K : Type}

theorem repeat_of_labels {S : LTS X L} {g : X → K}
    (hg : ∀ x x' a y y', g x = g x' → S.step a x y → S.step a x' y' → g y = g y') {z : ℕ → X} {l : ℕ → L}
    (hz : ∀ n, S.step (l n) (z n) (z (n + 1))) {i j m : ℕ} (h : g (z i) = g (z j))
    (hl : ∀ k < m, l (i + k) = l (j + k)) : ∀ k ≤ m, g (z (i + k)) = g (z (j + k)) := by
  intro k hk
  induction k with
  | zero => exact h
  | succ k ih => exact hg _ _ _ _ _ (ih (by omega)) (hz (i + k)) (hl k hk ▸ hz (j + k))

variable {S : LTS X L} {T : LTS Y L} {A B : L → Prop}

theorem sync_snd_repeat (hT : Deterministic T) {z : ℕ → X × Y} {l : ℕ → L}
    (hz : ∀ n, (sync S T A B).step (l n) (z n) (z (n + 1))) {i j m : ℕ} (h : (z i).2 = (z j).2)
    (hl : ∀ k < m, l (i + k) = l (j + k)) : ∀ k ≤ m, (z (i + k)).2 = (z (j + k)).2 := by
  refine repeat_of_labels (g := Prod.snd) (fun p p' a q q' e h h' => ?_) hz h hl
  by_cases hB : B a
  · exact hT _ _ _ _ (e ▸ h.2.2.1 hB) (h'.2.2.1 hB)
  · rw [h.2.2.2 hB, h'.2.2.2 hB, e]

theorem _root_.Cascade.Dynamics.Courses.Deterministic.sync (hS : Deterministic S) (hT : Deterministic T) :
    Deterministic (sync S T A B) := fun p a q q' h h' => by
  by_cases hA : A a <;> by_cases hB : B a <;> refine Prod.ext ?_ ?_
  all_goals first
    | exact hS _ _ _ _ (h.1 hA) (h'.1 hA)
    | exact hT _ _ _ _ (h.2.2.1 hB) (h'.2.2.1 hB)
    | exact (h.2.1 hA).trans (h'.2.1 hA).symm
    | exact (h.2.2.2 hB).trans (h'.2.2.2 hB).symm

end Cascade.Dynamics.Composition
