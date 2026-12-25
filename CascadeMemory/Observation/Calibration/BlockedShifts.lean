import CascadeMemory.Observation.Calibration.Accounts

/-!
# Which shifts an admitted family must block

By `agree_iff`, with one subject for each occasion and `A' = A`, readings determine a target on `A` iff the target
ignores every shift from one member of `A` to another, a shift being chosen occasion by occasion.  Blocking the common
shifts is enough when one value is shared by all occasions (`value_determined_iff`), and not in general
(`common_shifts_blocked`).  When the error equals the value, in `ℤ`, the readings determine the value, although
every value and every error is admitted (`error_equal_to_value`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration.Shift

theorem common_shifts_blocked :
    let A : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := {(![0, 0], ![0, 0]), (![1, 0], ![-1, 0])}
    (∀ p ∈ A, ∀ c, ((fun i => p.1 i + c), (fun i => p.2 i - c)) ∈ A → c = 0) ∧
      ∃ p ∈ A, ∃ p' ∈ A, reading p.1 p.2 = reading p'.1 p'.2 ∧ p.1 0 ≠ p'.1 0 := by
  refine ⟨?_, _, .inl rfl, _, .inr rfl, by decide, by decide⟩
  rintro p (rfl | rfl) c (h | h) <;>
    · have := congrFun (congrArg Prod.fst h) 1
      simpa using this

theorem error_equal_to_value :
    let A : Set ((Unit → ℤ) × (Unit → ℤ)) := {p | p.2 = p.1}
    (∀ p ∈ A, ∀ p' ∈ A, reading p.1 p.2 = reading p'.1 p'.2 → p.1 = p'.1) ∧
      Prod.fst '' A = Set.univ ∧ Prod.snd '' A = Set.univ := by
  refine ⟨?_, Set.eq_univ_of_forall fun v => ⟨(v, v), rfl, rfl⟩, Set.eq_univ_of_forall fun v => ⟨(v, v), rfl, rfl⟩⟩
  rintro ⟨v, e⟩ (rfl : e = v) ⟨v', e'⟩ (rfl : e' = v') h
  funext i
  have := congrFun h i
  simp only [reading] at this ⊢
  omega

end Cascade.Observation.Calibration.Shift
