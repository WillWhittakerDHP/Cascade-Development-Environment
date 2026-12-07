import Cascade.Answer.Polar
import Cascade.Answer.Which
import Cascade.Answer.Request

/-!
# B1A06.FallbackCoverage — why a reference fallback is never counted as coverage

Book I §15.4.  A claim of an account (`Setting.Claim`) is proved **for every policy**.  So if some policy
registers no route flagged as a reference fallback (`RouteInfo.fallback`), then the covering route of every
answering or covering claim with a nonempty class is not a fallback (`claim_route_not_fallback`).  The
library's prose says that "no claim counts" a fallback as question-directed coverage
(`Cascade.Answer.Coverage`); for the three settings that have fallbacks (polar, `which`, request) this is a
consequence of the policy quantifier and the strict policy (`polar_account_directed` etc.), not a separate
check.  Conversely: in a setting whose only route is a reference procedure that every policy registers
(the supplied setting of §15.2), nothing prevents that procedure from being the covering route.
-/

namespace B1A06.FallbackCoverage
open Cascade.Answer

/-- **A claim's covering route is registered under every policy**, so it is not a fallback if some policy
registers none. -/
theorem claim_route_not_fallback {S : Setting} {Cl : S.Q → Prop} (cl : S.Claim Cl) (p : S.Policy)
    (hp : ∀ rt ∈ S.registry p, (S.info rt.id).fallback = false) {q : S.Q} (hq : Cl q) {r : S.Id}
    (hr : cl.route? = some r) : (S.info r).fallback = false := by
  cases cl with
  | answers r' h =>
    simp only [Setting.Claim.route?, Option.some.injEq] at hr; subst hr
    obtain ⟨-, rt, hm, hid, -⟩ := h p q hq
    subst hid; exact hp rt hm
  | covers r' h _ =>
    simp only [Setting.Claim.route?, Option.some.injEq] at hr; subst hr
    obtain ⟨-, rt, hm, hid, -⟩ := h p q hq
    subst hid; exact hp rt hm
  | invalid _ => simp [Setting.Claim.route?] at hr
  | gap _ => simp [Setting.Claim.route?] at hr

theorem of_all {S : Setting} {p : S.Policy}
    (h : (S.registry p).all (fun rt => !(S.info rt.id).fallback) = true) :
    ∀ rt ∈ S.registry p, (S.info rt.id).fallback = false := by
  intro rt hm
  have := List.all_eq_true.1 h rt hm
  simpa using this

/-- No claim of the polar account has a fallback as its covering route (for a nonempty class). -/
theorem polar_account_directed (c : Setting.Account.polar.Class) {q : PolarAsk}
    (hq : Setting.Account.polar.classify q = c) {r : PolarRoute}
    (hr : (Setting.Account.polar.claim c).route? = some r) : (PolarRoute.info r).fallback = false :=
  claim_route_not_fallback (Setting.Account.polar.claim c) SearchPolicy.strict
    (of_all polar_strict_directed) hq hr

theorem which_account_directed (c : Setting.Account.which.Class) {q : WhichAsk}
    (hq : Setting.Account.which.classify q = c) {r : WhichRoute}
    (hr : (Setting.Account.which.claim c).route? = some r) : (WhichRoute.info r).fallback = false :=
  claim_route_not_fallback (Setting.Account.which.claim c) SearchPolicy.strict
    (of_all which_strict_directed) hq hr

theorem request_account_directed (c : Setting.Account.request.Class) {q : RequestAsk}
    (hq : Setting.Account.request.classify q = c) {r : RequestRoute}
    (hr : (Setting.Account.request.claim c).route? = some r) : (RequestRoute.info r).fallback = false :=
  claim_route_not_fallback (Setting.Account.request.claim c) SearchPolicy.strict
    (of_all request_strict_directed) hq hr

end B1A06.FallbackCoverage
