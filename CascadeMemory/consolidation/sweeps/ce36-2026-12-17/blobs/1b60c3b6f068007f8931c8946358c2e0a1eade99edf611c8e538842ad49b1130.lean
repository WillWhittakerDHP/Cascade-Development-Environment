import CE22.WhichLow
import Cascade.Answer.Which

namespace CE22.Low
open Cascade Cascade.Answer

theorem statusSem'_eq : statusSem' = statusSem := rfl

/-- The low-import operation, read through the bridge, meets the library's contract. -/
theorem lowWhich_correct {I : Input} {κ p : Fml} (hwf : I.checkWF = true) {st : WhichStatus}
    (h : lowWhich I κ p = .ok st) : WhichCorrect ⟨I, κ, p⟩ st := by
  rw [lowWhich_eq hwf] at h
  cases h
  rfl

end CE22.Low
