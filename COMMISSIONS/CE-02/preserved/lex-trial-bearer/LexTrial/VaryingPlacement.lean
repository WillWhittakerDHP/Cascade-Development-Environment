import Cascade.Reference.Varying
open Cascade Cascade.Reference

namespace LexTrial

/-- An interval in which bearer 0's placement under whole 0 is open: one admitted supplier places
it, another does not.  Placement (as flat bearer–whole atoms, not `Org.μ`) varies among the
admissible situations of `Cascade.Reference.Varying`. -/
def Vopen : AtomInterval := ⟨1, [], [(.constituent 0, 0)]⟩

def Ain : Atoms := ⟨fun X b => X = 0 ∧ b = 0, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
def Aout : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩

theorem placement_open_in_interval :
    Ain ∈ Vopen.family ∧ Aout ∈ Vopen.family ∧ Ain.constituent 0 0 ∧ ¬ Aout.constituent 0 0 := by
  refine ⟨⟨by simp [Vopen], ?_⟩, ⟨by simp [Vopen], ?_⟩, ⟨rfl, rfl⟩, id⟩
  · intro k b h
    cases k <;> simp_all [Atoms.holds, Ain, Vopen]
  · intro k b h
    cases k <;> simp_all [Atoms.holds, Aout]

end LexTrial
