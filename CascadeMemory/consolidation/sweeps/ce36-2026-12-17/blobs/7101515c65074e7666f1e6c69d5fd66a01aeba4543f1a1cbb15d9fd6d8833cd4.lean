import Cascade.Pipeline
import Organization.Supplier
import Organization.Atoms

namespace Cascade.CE22A
open Cascade

theorem supplied_org_sound (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (hc : I.org.H.acyclicCheck = true)
    (h : Supplied.run I.toA I.org.decider (.polar q) b = .verdict v) :
    v = semanticAnswer I q := by
  rw [Organization.Atoms.semanticAnswer_eq]
  exact Supplied.run_sound _ _ (Org.decider_decides _ hc) q b v h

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

end Cascade.CE22A
