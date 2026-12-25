import CascadeMemory.Inquiry.Wanted
import Combined.Public

/-!
# The cost of the general route after a class refusal

An admitted request outside the class of the direct route is left to `Combined.Public.generalT`.
`superpolynomialFallback` states that for every `k` some such request costs the counted search of that route more than
`requestSize ^ k + k` operations.  The count leaves out grounding and the choice of a variable order.
-/

set_option autoImplicit false

namespace Cascade.Ops.FallbackCost

open Prep Combined.Public
open _root_.Ops hiding Costed

/-- The size of an input and a request of the link shape: formulas, candidate lists, the tables of the organization,
gates and the bound on the link in unary.  The magnitude of identifiers is not counted. -/
def requestSize (I : Input) (sh : Shape) : ℕ :=
  I.size + I.policy.length + (tabC I.org).work + sh.φ.size + (sh.edges.map fun e => e.gate.toFml.size + 1).sum + sh.ℓ

/-- `admT … = none` says that the request is admitted.  The class is `ClassT`, not a refusal by
`Combined.Public.publicT`. -/
def superpolynomialFallback : Cascade.Wanted := ⟨
  ∀ k : ℕ, ∃ (S : Catalogue) (I : Input) (r : Request) (sh : Shape), shapeOf S r = some sh ∧
    (admT I sh (tabC I.org).val).val = none ∧ (¬ ∃ h, ClassT S I r sh h) ∧
    requestSize I sh ^ k + k < (Reference.runPolar I (elabQ S I r) none).2.ops⟩

end Cascade.Ops.FallbackCost
