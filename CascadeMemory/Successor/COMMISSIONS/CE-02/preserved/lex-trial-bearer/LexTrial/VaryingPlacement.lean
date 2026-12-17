import Cascade.Reference.Varying
import Research.Reference.NoAtoms
open Cascade Cascade.Reference
open CascadeResearch.Reference (noAtoms)

namespace LexTrial

/-- An interval in which bearer 0's placement under whole 0 is open: one admitted supplier places
it, another does not.  Placement (as flat bearer–whole atoms, not `Org.μ`) varies among the
admissible situations of `Cascade.Reference.Varying`. -/
def Vopen : AtomInterval := ⟨1, [], [(.constituent 0, 0)]⟩

def Ain : Atoms := ⟨fun X b => X = 0 ∧ b = 0, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
/-! The supplier that does not place it is `CascadeResearch.Reference.noAtoms`. -/

theorem placement_open_in_interval :
    Ain ∈ Vopen.family ∧ noAtoms ∈ Vopen.family ∧ Ain.constituent 0 0 ∧ ¬ noAtoms.constituent 0 0 := by
  refine ⟨⟨by simp [Vopen], ?_⟩, ⟨by simp [Vopen], ?_⟩, ⟨rfl, rfl⟩, id⟩
  · intro k b h
    cases k <;> simp_all [Atoms.holds, Ain, Vopen]
  · intro k b h
    cases k <;> simp_all [Atoms.holds, noAtoms]

end LexTrial
