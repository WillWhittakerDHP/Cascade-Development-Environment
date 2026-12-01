import Cascade.Answer.Setting
import Form.LeafClaimWitness

/-!
# Cascade.Answer.LeafClaim — questions that quantify over the unnamed leaves of declared holders

A question of this setting (`LeafClaimAsk`) gives a presentation `P`, the holders whose leaves the
question presupposes (`presup`) and a leaf claim (`Form.LeafClaim.Claim`: route atoms between named
referents or bound leaves, membership and identity of bound leaves, quantifiers over the leaves of a
declared holder).  The answer is correct when it is the semantic verdict of the presupposing question
over every completion of `P` (`LeafClaimCorrect`, `Form.LeafClaim.PQ.verdict`, functional): *yes* or
*no* where the presupposed holders have leaves, *inapplicable* where one of them has none.  The
standard question of a claim presupposes the holders its quantifiers range over
(`Form.LeafClaim.PF.holderNames`).

**Validation** (`validateLeafClaim`), as the procedure checks: a presentation that is not well
declared is malformed; a presupposed holder, quantified holder or route endpoint that is not a declared
referent, and a leaf variable that is unbound, are out of scope.

**One route**, `leaf/extremal` (`leafClaimRoute`), runs the exact procedure `Form.LeafClaim.Claim.ask`:
possible *yes* at the top (for universal bodies, at the top restricted to the largest self-consistent
set of holders), possible *no* at the bottoms of the resolved alternatives (with one idle leaf for one
holder at a time, for universal bodies), possible *inapplicable* at those bottoms.  Every answer is
correct (`leafClaim_agree`, from `Form.LeafClaim.Claim.ask_eq`).  It answers every validated question
whose body is positive existential or a universal claim over a positive existential matrix
(`leafClaim_answers`), and declines every other body as unsupported (`leafClaim_declines_unsupported`,
from `Form.LeafClaim.Claim.ask_refuses_unsupported`).  The resolved alternatives and the restricted tops
can be exponentially many; the route has no allowance.

The setting is the value `Setting.leafClaim`: identifiers `LeafClaimRoute`, no resource policy.  Its
account (`Setting.Account.leafClaim`) has four classes: validation refusals; positive existential
bodies and universal bodies over positive existential matrices (each answered by `leaf/extremal`,
which never declines there); every other body — negation, alternating quantifiers, Boolean
combinations of universal claims — a named gap: these claims have a semantics and an exact
translation into the completion signature, and no procedure.
-/

namespace Cascade.Answer
open Cascade Form Form.LeafClaim

/-- **A leaf question**: a presentation, the presupposed holders and a leaf claim. -/
structure LeafClaimAsk where
  P : Pres
  presup : List Nat
  claim : Claim

/-- Correct: the semantic verdict of the presupposing question over all completions. -/
def LeafClaimCorrect (a : LeafClaimAsk) (v : Verdict) : Prop :=
  v = (PQ.presupposing a.presup a.claim).verdict a.P

theorem leafClaimCorrect_functional :
    ∀ a v w, LeafClaimCorrect a v → LeafClaimCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- Validation: well declared, every presupposed holder, quantified holder and route endpoint
declared, no unbound leaf variable. -/
def validateLeafClaim (a : LeafClaimAsk) : Option Decline :=
  if !a.P.wellDeclared then some (.malformed Pres.msgMalformed)
  else if !(a.presup ++ a.claim.names).all (fun x => decide (x ∈ a.P.refs)) then
    some (.outOfScope "a presupposed holder, quantified holder or route endpoint is not a declared referent")
  else if !a.claim.free.isEmpty then some (.outOfScope "a leaf variable is unbound")
  else none

theorem validateLeafClaim_none {a : LeafClaimAsk} (h : validateLeafClaim a = none) :
    a.P.wellDeclared = true ∧ (∀ x ∈ a.presup ++ a.claim.names, x ∈ a.P.refs) ∧ a.claim.free = [] := by
  unfold validateLeafClaim at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The routes of the leaf-claim setting. -/
inductive LeafClaimRoute where
  /-- tops, restricted tops, and bottoms of the resolved alternatives with idle leaves -/
  | extremal
  deriving DecidableEq, Repr, Inhabited

/-- The decline a refusal of the procedure gives. -/
def leafClaimDecline : Cascade.Outcome → Decline
  | .unsupported (.malformed s) => .malformed s
  | .unsupported (.outOfScope s) => .outOfScope s
  | .unsupported (.unsupportedQuestion s) => .unsupported s
  | .exhausted k _ => .resource "states" k
  | .verdict _ => .unsupported "no refusal"

/-- The procedure of the route. -/
def leafClaimExec (a : LeafClaimAsk) : RouteOut Verdict :=
  match Claim.ask a.P a.presup a.claim with
  | .verdict v => .answer v
  | o => .decline (leafClaimDecline o)

theorem leafClaim_agree (a : LeafClaimAsk) (v : Verdict) (_ : True) (h : leafClaimExec a = .answer v) :
    LeafClaimCorrect a v := by
  unfold leafClaimExec at h
  split at h
  · rename_i w hw
    cases h
    exact Claim.ask_eq hw
  · cases h

/-- **The route answers every validated question whose body is in its two classes.** -/
theorem leafClaim_answers (a : LeafClaimAsk) (hv : validateLeafClaim a = none)
    (hc : Claim.bodyClass a.claim ≠ none) : ∃ v, leafClaimExec a = .answer v := by
  obtain ⟨hw, hn, hf⟩ := validateLeafClaim_none hv
  obtain ⟨v, hv'⟩ := Claim.ask_answers hw hn hf hc
  exact ⟨v, by unfold leafClaimExec; rw [hv']⟩

/-- **Every other body is declined as unsupported**, never answered. -/
theorem leafClaim_declines_unsupported (a : LeafClaimAsk) (hv : validateLeafClaim a = none)
    (hc : Claim.bodyClass a.claim = none) : ∃ s, leafClaimExec a = .decline (.unsupported s) := by
  obtain ⟨hw, hn, hf⟩ := validateLeafClaim_none hv
  have hn' : (a.presup ++ a.claim.names).all (fun x => decide (x ∈ a.P.refs)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact hn
  unfold leafClaimExec Claim.ask
  simp only [hw, hn', hf, hc, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil]
  exact ⟨_, rfl⟩

/-- **The route.**  Its class is every question; outside the two classes of bodies its procedure
refuses, and the refusal is its decline. -/
def leafClaimRoute : Route LeafClaimRoute LeafClaimAsk Verdict LeafClaimCorrect where
  id := .extremal
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := leafClaimExec
  agree := leafClaim_agree

/-- What is documented of the route of the leaf-claim setting. -/
def LeafClaimRoute.info : LeafClaimRoute → RouteInfo
  | .extremal =>
    { label := "leaf/extremal"
      question := "a claim quantifying over the unnamed leaves of declared holders, over every completion of a presentation, with the existence of the presupposed holders' leaves as its presupposition"
      routeDecl := ``Cascade.Answer.leafClaimRoute
      agreement := ``Cascade.Answer.leafClaim_agree
      classTest := "every validated question (the procedure itself refuses bodies outside its two classes)"
      procedure := "Form.LeafClaim.Claim.ask: possible yes at the top or the restricted tops, possible no and inapplicable at the bottoms of the resolved alternatives, with one idle leaf per holder for universal bodies (exponential; no allowance)"
      declines := "bodies neither positive existential nor universal over a positive existential matrix, as unsupported (leafClaim_declines_unsupported); never otherwise (leafClaim_answers)" }

/-- The label of a route, as printed in replies and tables. -/
def LeafClaimRoute.label (r : LeafClaimRoute) : String := (LeafClaimRoute.info r).label

/-- **The leaf-claim setting**: questions quantifying over the unnamed leaves of declared holders. -/
@[reducible] def Setting.leafClaim : Setting where
  name := "leaf claims over a presentation"
  Q := LeafClaimAsk
  A := Verdict
  Correct := LeafClaimCorrect
  Id := LeafClaimRoute
  routes := [.extremal]
  routes_complete := fun r => by cases r; decide
  info := LeafClaimRoute.info
  Policy := Unit
  default := ()
  validate := validateLeafClaim
  registry := fun _ => [leafClaimRoute]
  distinct := fun _ => ids_nodup_of_eq (l := [.extremal]) rfl (by decide)

theorem leafClaim_functional : Setting.leafClaim.Functional := leafClaimCorrect_functional

/-- **The account of the leaf-claim setting.** -/
def Setting.Account.leafClaim : Setting.leafClaim.Account where
  Class := Option (Option BodyClass)
  classes := [none, some (some .posEx), some (some .universal), some none]
  complete := fun c => by rcases c with _ | _ | ⟨_ | _⟩ <;> decide
  classify := Setting.leafClaim.classifyValid fun a => Claim.bodyClass a.claim
  label
    | none => "leaf claims: refused by validation"
    | some (some .posEx) => "leaf claims, positive existential body"
    | some (some .universal) => "leaf claims, universal body over a positive existential matrix"
    | some none => "leaf claims, any other body (negation, alternating quantifiers, combinations of universal claims)"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some (some c) => .answers .extremal fun _ q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc : Claim.bodyClass q.claim ≠ none := by rw [hk]; simp
      refine ⟨hv, leafClaimRoute, List.mem_singleton_self _, rfl, rfl, fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := leafClaim_answers q hv hc
      change leafClaimExec q = _ at hd
      rw [hv'] at hd; cases hd
    | some none => .gap "leaf-body"

end Cascade.Answer
