import Cascade.Pipeline
import Organization.Supplier
import Organization.Atoms

/-!
# CE-22 · the two reference evaluators

Cascade has two executable reference evaluators for polar questions:

* `Cascade.Reference.run I Q b` (module `Cascade.Pipeline`), over an `Input` whose organisation's
  atoms are computed by `Org.constSet`, `Org.memAtom`, … inside `Cascade.compile`;
* `Cascade.Supplied.run I D Q b` (module `Cascade.Reference.Evaluator`), over an `InputA` and a
  `Decider` for the structural atoms.

Their soundness theorems (`Reference.run_sound`, `Supplied.run_sound`) are proved separately, over
duplicated grounding code.  The semantic bridge `Organization.Atoms.semanticAnswer_eq` (no
hypothesis) and `Org.decider_decides` (acyclicity) give a second, independent derivation of
soundness for the organisation's own decider.  This file states it, and the agreement of the two
evaluators on validated input without a budget.

Not established: agreement of the two evaluators' outcomes under a budget (they are not
definitionally equal: `rfl` fails, see `ce22/Probe.lean`), and in general they cannot agree on
unvalidated input, since `Reference.run` additionally refuses organisations that fail
`Org.wellFormed` (`Organization.Supplier.checkWF_eq`).
-/

namespace Cascade.CE22
open Cascade

/-- **Soundness by the supplier route**: the supplied evaluator, run with the organisation's own
decider, returns only the semantic answer of the `Input` (acyclicity is the only hypothesis). -/
theorem supplied_org_sound (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (hc : I.org.H.acyclicCheck = true)
    (h : Supplied.run I.toA I.org.decider (.polar q) b = .verdict v) :
    v = semanticAnswer I q := by
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.run_sound _ _ (Org.decider_decides _ hc) q b v h

/-- **The two evaluators agree** on validated input without a budget (both return the semantic
verdict). -/
theorem run_eq_supplied_org_none (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) :
    Reference.run I (.polar q) none = Supplied.run I.toA I.org.decider (.polar q) none := by
  have hc := checkWF_acyclic hwf
  have hwf' : Supplied.checkWF I.toA I.org.decider.wholes = true := by
    rw [Organization.Supplier.checkWF_eq, Bool.and_eq_true] at hwf; exact hwf.2
  have hq' : Supplied.checkQ I.toA I.org.decider.wholes q = true := by
    rw [← Organization.Supplier.checkQ_eq]; exact hq
  rw [Reference.run_eq_semanticAnswer I q hwf hq,
    Supplied.run_eq_semanticAnswerA _ _ (Org.decider_decides _ hc) q hwf' hq',
    Organization.Atoms.semanticAnswer_eq]

end Cascade.CE22
