import Cascade.Observation
import Mathlib.Data.Fintype.Prod

/-!
# Keys kept at a cut

A key is a function on the runs of a labelled system up to a cut.  On one system the display, the display with the
available continuations, these with the origin, and the whole run are strictly ordered as keys, each a component of the
next; among the runs with one endpoint the endpoint, the origin and the whole run already differ (`consumers_separate`).
A key resolves every numerical weight of the origins iff it resolves the origin (`resolves_weights_iff`), so one bit of
the origin does not when two origins share its negative value (`bit_not_weights`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent.KeysAtACut
open Cascade.Observation

/-- Steps `(source, label, target)`. -/
def steps : Finset (Fin 5 × Fin 4 × Fin 5) := {(0, 0, 2), (0, 1, 2), (1, 0, 2), (0, 2, 3), (2, 3, 4)}

/-- The runs of one step from the states `0` and `1`. -/
def runs : Finset (Fin 5 × Fin 4 × Fin 5) := steps.filter (·.1 < 2)

/-- Whether the run ends in the state `4`; the states `2` and `3` look alike. -/
def display (r : Fin 5 × Fin 4 × Fin 5) : Bool := r.2.2 = 4

/-- The labels of the steps that can follow a run. -/
def next (r : Fin 5 × Fin 4 × Fin 5) : Finset (Fin 4) := (steps.filter (·.1 = r.2.2)).image (·.2.1)

theorem consumers_separate :
    ¬ Resolves {r | r ∈ runs} display (fun r => (display r, next r)) ∧
      ¬ Resolves {r | r ∈ runs} (fun r => (display r, next r)) (fun r => (display r, next r, r.1)) ∧
      ¬ Resolves {r | r ∈ runs} (fun r => (display r, next r, r.1)) id ∧
      ¬ Resolves {r | r ∈ runs ∧ r.2.2 = 2} (·.2.2) (·.1) ∧ ¬ Resolves {r | r ∈ runs ∧ r.2.2 = 2} (·.1) id := by
  simp only [Resolves, Set.mem_setOf_eq, id]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

variable {M K L : Type} {Γ : Set M} {o : M → L}

theorem resolves_weights_iff {k : M → K} : (∀ w : L → ℕ, Resolves Γ k (w ∘ o)) ↔ Resolves Γ k o := by
  classical
  refine ⟨fun h m hm m' hm' e => ?_, fun h w m hm m' hm' e => congrArg w (h m hm m' hm' e)⟩
  simpa using (h (fun l => if l = o m' then 1 else 0) m hm m' hm' e)

theorem bit_not_weights {l : L} {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ) (h : o m ≠ l) (h' : o m' ≠ l)
    (hne : o m ≠ o m') : ¬ ∀ w : L → ℕ, Resolves Γ (fun m => o m = l) (w ∘ o) := fun hw =>
  hne (resolves_weights_iff.1 hw m hm m' hm' (by simp [h, h']))

end Cascade.Sufficiency.Descent.KeysAtACut
