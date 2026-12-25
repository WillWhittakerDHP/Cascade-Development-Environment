import CascadeMemory.Choice.Transversal.Redescription

/-!
# Tests in succession

Two components are compared by the partitions of the cases that their records of a succession of tests induce.
Agreement on every single test from a fresh start does not give agreement on successions without reset
(`single_tests_agree_succession_differs`): there a test may reset the first component (`eEx`) and never changes the
second.
-/

set_option autoImplicit false

namespace Cascade.Agreement.CommonQuestion

open Choice.Transversal.Redescription

theorem single_tests_agree_succession_differs :
    (∀ i, readSeq rEx eEx [i] = readSeq rEx (fun _ s => s) [i]) ∧
      Setoid.ker (readSeq rEx eEx [true, false]) ≠ Setoid.ker (readSeq rEx (fun _ s => s) [true, false]) := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have := (Setoid.ext_iff.1 h true false).1 (by simp [readSeq_nil, readSeq_cons, rEx, eEx])
  simp [readSeq_nil, readSeq_cons, rEx] at this

end Cascade.Agreement.CommonQuestion
