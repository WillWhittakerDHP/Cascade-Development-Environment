import Cascade.Ask
import Organization.Supplier

/-!
# Entry answers as verdicts over suppliers

Whatever the policy, an answered polar question has the verdict of the unbudgeted reference evaluator
(`run_eq_of_askWith_polar`).  With `Cascade.askWith_sound_orgs` and `Organization.Supplier.alternatives_eq_over`, an
answer over listed organizations is the verdict over the family of their suppliers.
-/

set_option autoImplicit false

namespace Cascade.Answer

theorem run_eq_of_askWith_polar {p : AskPolicy} {a : PolarAsk} {v : Verdict} {r : PolarRoute}
    (h : askWith p (.polar a) = .polar (.answered v r)) : Reference.run a.I (.polar a.q) none = .verdict v := by
  cases hv : validatePolar a with
  | none =>
    obtain ⟨hwf, hq⟩ := validatePolar_none hv
    rw [askWith_sound_polar h, Organization.Supplier.run_eq_semanticAnswer_generic _ _ hwf hq]
  | some d => cases (Setting.askWith_invalid (S := Setting.polar) hv).symm.trans (Reply.polar.inj h)

end Cascade.Answer
