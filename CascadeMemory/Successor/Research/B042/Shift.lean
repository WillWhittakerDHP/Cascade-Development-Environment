import Mathlib

/-!
# The shift reading in an abelian group

Readings indexed by `ι`: `reading v e i = v i + e i` (true value plus occasion error) in an additive
commutative group `G`. A history is a pair `(v, e)`; an admitted family is a set of histories.
-/

namespace B042.Shift

variable {ι G : Type*} [AddCommGroup G]

def reading (v e : ι → G) : ι → G := fun i => v i + e i

/-- Shifting every value by `c` and every error by `-c` leaves every reading unchanged. -/
theorem shift_preserves (v e : ι → G) (c : G) :
    reading (fun i => v i + c) (fun i => e i - c) = reading v e := by
  funext i; simp [reading]

/-- If the admitted family is closed under the common shift by `c`, no target that the shift moves is
determined by the readings. -/
theorem shift_odd_not_determined {α : Type*} (A : Set ((ι → G) × (ι → G))) (q : (ι → G) → α) (c : G)
    (hA : ∀ p ∈ A, ((fun i => p.1 i + c), (fun i => p.2 i - c)) ∈ A)
    (p : (ι → G) × (ι → G)) (hp : p ∈ A) (hq : q (fun i => p.1 i + c) ≠ q p.1) :
    ∃ p' ∈ A, reading p'.1 p'.2 = reading p.1 p.2 ∧ q p'.1 ≠ q p.1 :=
  ⟨_, hA p hp, shift_preserves p.1 p.2 c, hq⟩

/-- Differences of values on occasions with equal errors are determined by the readings. -/
theorem difference_determined (v e v' e' : ι → G) (i j : ι) (he : e i = e j) (he' : e' i = e' j)
    (h : reading v e = reading v' e') : v i - v j = v' i - v' j := by
  have hi := congrFun h i; have hj := congrFun h j
  simp only [reading] at hi hj
  have : v i - v j = (v i + e i) - (v j + e j) := by rw [he]; abel
  have : v' i - v' j = (v' i + e' i) - (v' j + e' j) := by rw [he']; abel
  rw [‹v i - v j = _›, ‹v' i - v' j = _›, hi, hj]

/-- Anchoring: a reference `i₀` of independently known value `z` whose error equals the subject's
determines the subject's value: `v j = reading j - reading i₀ + z`. -/
theorem anchored (v e : ι → G) (i₀ j : ι) (z : G) (hz : v i₀ = z) (he : e i₀ = e j) :
    v j = reading v e j - reading v e i₀ + z := by
  simp only [reading]; rw [hz, he]; abel

/-- Hence two admitted histories with the same readings, the reference fixed at `z` and the
carry-over premise, agree on the subject. -/
theorem anchored_determined (v e v' e' : ι → G) (i₀ j : ι) (z : G)
    (hz : v i₀ = z) (hz' : v' i₀ = z) (he : e i₀ = e j) (he' : e' i₀ = e' j)
    (h : reading v e = reading v' e') : v j = v' j := by
  rw [anchored v e i₀ j z hz he, anchored v' e' i₀ j z hz' he', h]

/-- Without the known value, the shift moves the subject: the family of histories with carry-over
`e i₀ = e j` is closed under every common shift. -/
theorem carryover_shift_closed (e : ι → G) (i₀ j : ι) (c : G) (he : e i₀ = e j) :
    (fun i => e i - c) i₀ = (fun i => e i - c) j := by simp [he]

/-- Circular certification: taking the reference value from its own reading under the presumption of
zero error (`z := reading i₀`) yields the estimate `reading j`, i.e. the raw subject reading. -/
theorem circular (v e : ι → G) (i₀ j : ι) :
    reading v e j - reading v e i₀ + reading v e i₀ = reading v e j := by abel

end B042.Shift
