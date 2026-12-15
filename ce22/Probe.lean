import Cascade.Pipeline
import Organization.Supplier

/-! CE-22 probe, kept as a record.  The attempt

```
example (I : Input) (Q : Query) (b : Option Nat) :
    Reference.run I Q b = Supplied.run I.toA I.org.decider Q b := by
  rfl
```

fails under lean_check on 1.0.1+lean4.36.0-1657eb89fad5eb75 with
"Tactic `rfl` failed: The left-hand side Reference.run I Q b is not definitionally equal to the
right-hand side Supplied.run I.toA I.org.decider Q b".  The two evaluators are separate code,
not one specialized to the other.  The statement is also false in general on unvalidated input,
because `Input.checkWF` adds `Org.wellFormed` to the generic check (`checkWF_eq`). -/

namespace Cascade.CE22.Probe
open Cascade

/-- What does hold unconditionally: the validation gates factor as stated. -/
example (I : Input) :
    I.checkWF = (I.org.wellFormed && Supplied.checkWF I.toA I.org.decider.wholes) :=
  Organization.Supplier.checkWF_eq I

end Cascade.CE22.Probe
