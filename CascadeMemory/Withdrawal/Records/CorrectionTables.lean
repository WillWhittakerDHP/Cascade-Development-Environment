import CascadeMemory.Withdrawal.Records.Revision
import CascadeMemory.Inquiry.Wanted

/-!
# Tables of the answers after correcting one past step

`correctionTable` lists the answers after replacing each step of a history in turn; it is the coarsest record that
answers every correction (`Cascade.Observation.Retention.view_coarsest`).  If the step to be corrected is known in
advance, the state before it and the composite of the later steps suffice (`run_set`).

Wanted: `correctionTables_unbounded_iff`, a criterion for the number of tables to be unbounded in the length, for any
finite set of states.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

variable {Q A : Type}

/-- The answers `g` to replacing each step in turn by each operation of `ops`. -/
def correctionTable (ops : Set (Q → Q)) (g : Q → A) (q : Q) (h : List (Q → Q)) : List (ops → A) :=
  (List.range h.length).map fun k r => g (run (h.set k r) q)

/-- `u` repeated before `y` and `v` repeated after it are two loops of one length: they change neither the state before
a later step nor the answers after an earlier one. -/
def correctionTables_unbounded_iff : Cascade.Wanted := ⟨
  ∀ (Q A : Type) [Finite Q] (ops : Set (Q → Q)) (g : Q → A) (q : Q),
    (¬ ∃ b, ∀ n, (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ b) ↔
      ∃ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) ∧ u.length = v.length ∧
        run (x ++ u) q = run x q ∧ run (x ++ y ++ v) q = run (x ++ y) q ∧
        g ∘ run (u ++ y ++ z) = g ∘ run (y ++ z) ∧ g ∘ run (v ++ z) = g ∘ run z ∧
        correctionTable ops g q (x ++ u ++ y ++ z) ≠ correctionTable ops g q (x ++ y ++ v ++ z)⟩

end Cascade.Withdrawal.Revision
