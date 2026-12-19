import COMMISSIONS.«B3-A11».synthesis.Retention

/-!
# B3-A11 · State — consumer-relative quotients versus attributed coordinates

Nothing here is adopted.  Imports locked N-r2 and B3-A11's `Retention`.

Two serious accounts of "the state" of a bearer meet here.

* **Attributed coordinates** (A07, Will's bearer proposal): a bearer bears attributed degrees of
  freedom; a state is a value of those coordinates.
* **Consumer-relative retention** (A09/A10, `Retention`): for a declared class of later questions and
  operations, the state is what must be retained — the canonical record, coarsest by construction.

They answer different questions and neither reduces to the other.  The coordinates are a
*presentation*; the retained record is a *quotient* of it.  The quotient need not be any sub-tuple of
the coordinates (`parity_not_coordinate`): for the consumer "do the two readings differ?" the retained
state is their parity, while neither coordinate alone suffices and the pair is not coarsest.  And the
quotient moves with the operation class (`reset_refines`): adding the operation "reset the second
reading" forces the whole pair to be retained, although the present question is unchanged.

So the useful reconstruction is not to choose one account but to relate them: attributed coordinates
supply meaning, identity and the operations that act on them; a consumer class supplies the quotient
that "state" names for that use; and the relation between them is a sufficiency statement, provable or
refutable in each case.
-/

set_option autoImplicit false

namespace B3A11.State

open Cascade.Observation B3A11.Retention CascadeResearch.Revision
open EntryLedger (runOps Fut le_fut fut_mono)

/-- Two attributed readings of one bearer. -/
abbrev Coord := Bool × Bool

/-- The consumer's present question: do the readings differ? -/
def differ (s : Coord) : Bool := s.1 != s.2

/-- **The retained state for this consumer is the parity, which is no sub-tuple of the coordinates.** -/
theorem parity_not_coordinate :
    Restates Set.univ differ (Cascade.Agreement.view fun (_ : Unit) => differ) ∧
      ¬ Resolves Set.univ (fun s : Coord => s.1) differ ∧
      ¬ Resolves Set.univ (fun s : Coord => s.2) differ ∧
      ¬ Resolves Set.univ differ (fun s : Coord => s) := by
  refine ⟨⟨(resolves_view_iff).2 fun _ => resolves_self _, fun m _ m' _ h => ?_⟩, ?_, ?_, ?_⟩
  · exact congrFun h ()
  · intro h; have := h (true, true) trivial (true, false) trivial rfl; simp [differ] at this
  · intro h; have := h (true, true) trivial (false, true) trivial rfl; simp [differ] at this
  · intro h; have := h (true, true) trivial (false, false) trivial rfl; simp at this

/-- Operations: `true` flips both readings (keeps parity); `false` resets the second reading. -/
def act : Coord → Bool → Coord
  | (x, y), true => (!x, !y)
  | (x, _), false => (x, false)

/-- Under flipping alone, parity is still all that must be retained. -/
theorem flip_keeps_parity {s s' : Coord} (h : differ s = differ s') : Fut act differ {true} s s' := by
  refine le_fut (fun s s' => differ s = differ s') (fun _ _ h => h) ?_ h
  intro s s' o ho h
  rw [Set.mem_singleton_iff] at ho; subst ho
  revert s s'; decide

/-- **Adding a reset forces the whole pair to be retained**, with the same present question. -/
theorem reset_refines :
    differ (true, true) = differ (false, false) ∧ Fut act differ {true} (true, true) (false, false) ∧
      ¬ Fut act differ {true, false} (true, true) (false, false) := by
  refine ⟨rfl, flip_keeps_parity rfl, fun h => ?_⟩
  have := h [false] (by simp)
  simp [runOps, act, differ] at this

/-- With flipping and resetting, future equivalence is equality of the coordinates. -/
theorem reset_full (s s' : Coord) : Fut act differ {true, false} s s' ↔ s = s' := by
  constructor
  · intro h
    have h0 := h [] (by simp)
    have h1 := h [false] (by simp)
    clear h
    simp only [runOps, List.foldl] at h0 h1
    revert h0 h1
    revert s s'
    decide
  · rintro rfl; exact (fut_equivalence _).1 s

end B3A11.State
