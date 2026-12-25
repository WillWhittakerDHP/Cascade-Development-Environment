import Cascade.Answer.Field
import Cascade.Family

/-!
# A gerrymandered law that decides nothing

The law of `Cascade.State.Observation.gerrymander` excludes one state at a reading.  With a third state it leaves the
other two open, so the conclusion of that theorem cannot be strengthened to "decides `s₁`".
-/

set_option autoImplicit false
namespace Cascade.State.Observation.Counterexamples
open Cascade.Family

inductive Three | a | b | c deriving DecidableEq
def Γ3 : Set (Bool × Three) := Set.univ
theorem gerrymander_not_deciding :
    let L : Bool × Three → Prop := fun p => ¬ (id p.1 = true ∧ p.2 = Three.b)
    ¬ ∀ p ∈ restrict Γ3 L, id p.1 = true → p.2 = Three.a := by
  intro L h
  exact absurd (h (true, Three.c) ⟨trivial, by simp [L]⟩ rfl) (by decide)

end Cascade.State.Observation.Counterexamples
