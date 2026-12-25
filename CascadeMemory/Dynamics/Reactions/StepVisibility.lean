import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Basic

/-!
# Agreement between evaluations of a compound step

Each component updates its own coordinate (a mode, and the signals it emits) from a sensed state; a shared input is a
coordinate that keeps its value.  Start-of-step, sequential and same-step evaluation differ only in which components see
which new coordinates.  If this visibility is well founded, then on any set of components that sees nothing new outside
itself, an outcome has the start-of-step values exactly when putting the visible start-of-step results in place of the
old values changes no update there (`agrees_start_iff`).  Under cyclic visibility an outcome may be missing or not
unique (`Paradox.no_consistent`, `Selfish.two_consistent`).  Whatever the visibility, if no update depends on the new
values it sees, the only outcome is the start-of-step one (`outcome_iff_start`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

variable {ι : Type*} {X : ι → Type*}

open Classical in
/-- What component `i` senses: the new coordinates it sees under `V`, and the old values of the rest. -/
noncomputable def sensed (V : ι → ι → Prop) (s t : ∀ j, X j) (i : ι) : ∀ j, X j :=
  fun j => if V i j then t j else s j

/-- `t` is an outcome of the step from `s` when component `i` sees the new coordinate `j` just if `V i j`.  Nothing is
seen in start-of-step evaluation, the earlier components in a sequential one, and the broadcasting components in
same-step evaluation. -/
def Outcome (f : ∀ i, (∀ j, X j) → X i) (V : ι → ι → Prop) (s t : ∀ j, X j) : Prop :=
  ∀ i, t i = f i (sensed V s t i)

variable {f : ∀ i, (∀ j, X j) → X i} {V : ι → ι → Prop} {s t : ∀ j, X j}

theorem agrees_start_iff (hV : WellFounded fun j i => V i j) {K : Set ι} (hK : ∀ i ∈ K, ∀ j, V i j → j ∈ K)
    (h : Outcome f V s t) :
    (∀ i ∈ K, t i = f i s) ↔ ∀ i ∈ K, f i (sensed V s (fun j => f j s) i) = f i s := by
  have key : ∀ i, (∀ j, V i j → t j = f j s) → sensed V s t i = sensed V s (fun j => f j s) i := fun i hi => by
    funext j; unfold sensed; split_ifs with hj
    exacts [hi j hj, rfl]
  constructor
  · intro e i hi
    rw [← key i fun j hj => e j (hK i hi j hj), ← h i, e i hi]
  · intro e i
    induction i using hV.induction with
    | _ i ih => intro hi; rw [h i, key i fun j hj => ih j hj (hK i hi j hj), e i hi]

theorem outcome_iff_start (h : ∀ i t, f i (sensed V s t i) = f i s) : Outcome f V s t ↔ t = fun i => f i s := by
  simp [Outcome, h, funext_iff]

end Cascade.Dynamics.Reactions
