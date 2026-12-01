import Cascade.Answer.Setting
import Form.JointPotential

/-!
# Cascade.Answer.Joint — a joint question over structure, reference and attributed claims

A joint input `J` (an open presentation with descriptions, typed accounts, attributed reports and
supplied meanings) and a joint question `q` have the verdict `J.jVerdict q` under the supplied
meanings (`JointCorrect`).  An **answer** is that verdict when the supplied meaning lies within its
contracts wherever it matters on the potential-admission stratum
(`Form.Joint.JInput.SuppliedRelative`) and the verdict is also that of every completion-relative
reading of the domain slots (`Form.Joint.JInput.CRAdequate`): the joint setting's correctness is
`JointAdequate`, the conjunction of the three.  The second conjunct is not idle: without it the third
holds for every verdict when no reading is relative.  The stratum and the instances a reading must
respect are read off the meaning of the constraints, not their wording, so two constraint lists that
hold together under every reading of the slots give the same adequate answers
(`jointAdequate_repackage`).

* `jointInquiryRoute` wraps `Form.Joint.JInput.progress` on questions whose joint
  constraints use no domain slot.  It reaches the verdict exactly when its entry conditions hold
  (`Form.Joint.JInput.progress_verdict_iff`), and the verdict is completion-relative adequate by
  the sufficiency theorem (`Form.Joint.JInput.progress_crAdequate`), with the supplied meaning
  faithful (`Form.Joint.JInput.progress_suppliedRelative`).  It declines only for missing or
  defective supplied meaning (`jointInquiry_declines_supply`).  Its test of meaning is the library's
  pointwise one, so an unresolved refusal here may be conservative under the completion-relative
  standard (`Form.JointSlotsDemo.jbq_routes`).
* `jointCompletionRelativeRoute` is tried on every joint question and runs `Form.Joint.JInput.slotAdequacy`;
  it is registered after the slot-free route, so it decides the questions whose constraints use
  domain slots and the slot-free questions the pointwise test refuses.  It answers iff the needed
  supplies are in place (`Form.Joint.JInput.NeededSupplied`: a meaning, a contract and type content
  at every slot instance essential on the potential-admission stratum, and the needs from no slot)
  and the question has an adequate answer (`jointCompletionRelative_exact`).  Its agreement theorem
  rests on `Form.Joint.JInput.slotAdequacy_sound` and reaches no other route's.  It declines only for
  missing, unusable, unfaithful or unresolved supplied meaning (`jointCompletionRelative_declines_supply`),
  each outcome keeping its kind in the decline (`jointSlotsDecline`): the culprits of an unfaithful
  meaning, the contested answers of an unresolved one with the instances its contracts leave open.

Validation refuses malformed declarations and questions.  Neither route takes an allowance, so no
joint refusal is a resource refusal.  The two routes answer a validated joint question with `v`
exactly when the analysis is adequate with `v`, and every refusal records the analysis's outcome
(`jointRoutes_reply`); they answer iff the needed supplies are in place and the question has an
adequate answer (`jointRoutes_answers_iff`).  Equivalent constraint lists, equally well formed and
equally interpreted outside the slots, are answered alike, and refused for the same kind of reason
(`jointRoutes_repackage`); which of the two routes answers may differ, the verdict may not.

The setting is the value `Setting.joint`: route identifiers `JointRoute` (`joint/progress`,
`joint/completion-relative`), no resource policy (`Unit`).  The classes of the two routes overlap — the
completion-relative route is tried on every joint question — and `JointAdequate` is functional, so their
order changes which route answers, never the answer.  Its account (`Setting.Account.joint`) has three
classes: validation refusals; slot-free questions, covered by `joint/progress`; questions whose
constraints read domain slots, covered by `joint/completion-relative` — each route answers or declines
for a missing or defective supplied meaning, so neither class is claimed answered.
-/

namespace Cascade.Answer
open Cascade

structure JointAsk where
  J : Form.Joint.JInput
  q : Form.Joint.JQ

def JointCorrect (a : JointAsk) (v : Verdict) : Prop := v = a.J.jVerdict a.q

theorem jointCorrect_functional : ∀ a v w, JointCorrect a v → JointCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- **An adequate joint answer**: the joint verdict under the supplied meanings; the supplied
meanings lie within their contracts wherever they matter on the potential-admission stratum; and the
verdict is that of every completion-relative reading of the domain slots. -/
def JointAdequate (a : JointAsk) (v : Verdict) : Prop :=
  JointCorrect a v ∧ a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v

theorem jointAdequate_functional : ∀ a v w, JointAdequate a v → JointAdequate a w → v = w :=
  fun a v w h1 h2 => jointCorrect_functional a v w h1.1 h2.1

/-- **Adequacy does not depend on how the constraints are written**: two constraint lists that hold
together under every reading of the slot instances, at every situation meeting the other conditions
(`Form.Joint.JInput.ConsEquiv`), have the same adequate answers. -/
theorem jointAdequate_repackage (J : Form.Joint.JInput) (q : Form.Joint.JQ) {cs : List Form.Joint.JF}
    (h : J.ConsEquiv cs) (v : Verdict) :
    JointAdequate ⟨{ J with constraints := cs }, q⟩ v ↔ JointAdequate ⟨J, q⟩ v := by
  unfold JointAdequate JointCorrect
  simp only
  rw [J.jVerdict_repackage h q, J.suppliedRelative_repackage h q, J.crAdequate_repackage h q v]

/-- Constraints use no domain slots. -/
def jointSlotFree (a : JointAsk) : Bool := (a.J.constraints.flatMap Form.Joint.JInput.JF.slots).isEmpty

def jointExec (a : JointAsk) : RouteOut Verdict :=
  match a.J.progress a.q with
  | .verdict v => .answer v
  | .malformed why => .decline (.malformed why)
  | .obligation ns => .decline (.missingMeaning s!"joint inquiry: obligations {reprStr ns}")
  | .constraintSlots ns => .decline (.outsideClass s!"joint constraints use domain slots {ns}")
  | .contractObligation ns => .decline (.missingMeaning s!"joint inquiry: no contract for {ns}")
  | .unusableContract ps => .decline (.missingMeaning s!"joint inquiry: unusable contract at {reprStr ps}")
  | .unfaithful ns => .decline (.missingMeaning s!"joint inquiry: the supplied meaning of {ns} leaves its contract at an admissible situation")
  | .unresolvedMeaning ns => .decline (.missingMeaning s!"joint inquiry: unresolved meaning of the question's slots {ns}; two readings within their contracts answer differently at one admissible situation")

theorem jointInquiry_agree (a : JointAsk) (v : Verdict) (_ : True) (h : jointExec a = .answer v) :
    JointAdequate a v := by
  unfold jointExec at h
  split at h
  · rename_i v' hv
    simp only [RouteOut.answer.injEq] at h; subst h
    have he := (a.J.progress_verdict_iff a.q).mp ⟨v', hv⟩
    have := a.J.progress_reaches he
    rw [hv] at this
    exact ⟨Form.Joint.JInput.ProgOut.verdict.inj this, a.J.progress_suppliedRelative hv,
      a.J.progress_crAdequate hv⟩
  all_goals cases h

/-- On validated, slot-free questions, the adequacy stage neither reports malformed input nor
constraint slots. -/
theorem adequacy_slotFree_out {J : Form.Joint.JInput} {q : Form.Joint.JQ}
    (hv : (J.wf && J.qOK q) = true)
    (hs : (J.constraints.flatMap Form.Joint.JInput.JF.slots).isEmpty = true)
    {o : Form.Joint.JInput.AdqOut} (h : J.adequacy q = o) :
    (∀ w, o ≠ .malformed w) ∧ (∀ ns, o ≠ .constraintSlots ns) := by
  unfold Form.Joint.JInput.adequacy at h
  split at h
  · rename_i hw; simp [hv] at hw
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  split at h
  · rename_i hsf; simp [hs] at hsf
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem jointInquiry_declines_supply (a : JointAsk) (hv : (a.J.wf && a.J.qOK a.q) = true)
    (hs : jointSlotFree a = true) {d : Decline} (h : jointExec a = .decline d) :
    d.isSupplyOrResource = true := by
  have hp := adequacy_slotFree_out hv hs (o := a.J.adequacy a.q) rfl
  unfold jointExec Form.Joint.JInput.progress at h
  revert h hp
  generalize a.J.adequacy a.q = o
  intro h hp
  cases o with
  | malformed w => exact absurd rfl (hp.1 w)
  | constraintSlots ns => exact absurd rfl (hp.2 ns)
  | adequate v => simp [Form.Joint.JInput.ProgOut.ofAdq] at h
  | _ =>
    simp only [Form.Joint.JInput.ProgOut.ofAdq, RouteOut.decline.injEq] at h
    subst h; rfl

def validateJoint (a : JointAsk) : Option Decline :=
  if a.J.wf && a.J.qOK a.q then none
  else some (.malformed (a.J.whyMalformed a.q))

/-- The routes of the joint setting. -/
inductive JointRoute where
  /-- the joint procedure with its adequacy stages, on constraints without domain slots -/
  | progress
  /-- the completion-relative analysis, on every joint question -/
  | completionRelative
  deriving DecidableEq, Repr, Inhabited

/-- **The joint route** (joint constraints without domain slots). -/
def jointInquiryRoute : Route JointRoute JointAsk Verdict JointAdequate where
  id := .progress
  Pre := fun _ => True
  cls := jointSlotFree
  cls_sound := fun _ _ => trivial
  exec := jointExec
  agree := jointInquiry_agree

/-! ## Joint constraints that read domain slots -/

/-- The decline that reports an outcome of the completion-relative analysis.  Each outcome keeps its
kind: malformed input; a missing or unusable needed supply; the culprits of an unfaithful meaning;
an unresolved meaning with its contested answers and the instances where the contracts leave the
reading open. -/
def jointSlotsDecline : Form.Joint.JInput.SlotAdqOut → Decline
  | .malformed why => .malformed why
  | .blocked ns => .missingMeaning s!"joint inquiry: obligations {reprStr ns}"
  | .noContract ns => .missingMeaning s!"joint inquiry: no contract for {ns}"
  | .unusableContract ps => .missingMeaning s!"joint inquiry: unusable contract at {reprStr ps}"
  | .unfaithful ps =>
    .missingMeaning s!"joint inquiry: the supplied meaning leaves its contract at {reprStr ps}, where it matters on the potential-admission stratum"
  | .unresolvedMeaning ps cs =>
    .missingMeaning s!"joint inquiry: unresolved meaning, open at {reprStr ps}; the answers {reprStr cs} hold under one completion-relative reading and not under another"
  | .adequate _ => .outsideClass "adequate"

/-- The completion-relative analysis, read as a route outcome. -/
def jointSlotsExec (a : JointAsk) : RouteOut Verdict :=
  match a.J.slotAdequacy a.q with
  | .adequate v => .answer v
  | o => .decline (jointSlotsDecline o)

theorem jointSlotsExec_answer_iff (a : JointAsk) (v : Verdict) :
    jointSlotsExec a = .answer v ↔ a.J.slotAdequacy a.q = .adequate v := by
  unfold jointSlotsExec
  cases a.J.slotAdequacy a.q <;> simp

theorem jointSlotsExec_decline (a : JointAsk) (h : ∀ v, a.J.slotAdequacy a.q ≠ .adequate v) :
    jointSlotsExec a = .decline (jointSlotsDecline (a.J.slotAdequacy a.q)) := by
  unfold jointSlotsExec
  cases e : a.J.slotAdequacy a.q <;> simp_all

theorem jointCompletionRelative_agree (a : JointAsk) (v : Verdict) (_ : True)
    (h : jointSlotsExec a = .answer v) : JointAdequate a v := by
  obtain ⟨hs, -, hadq, he⟩ := a.J.slotAdequacy_sound ((jointSlotsExec_answer_iff a v).mp h)
  exact ⟨he, hs, hadq⟩

/-- **The completion-relative route is exact on questions whose needed supplies are in place**
(`Form.Joint.JInput.NeededSupplied`): it answers iff the question has an adequate answer. -/
theorem jointCompletionRelative_exact (a : JointAsk) :
    (∃ v, jointSlotsExec a = .answer v) ↔ a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v := by
  simp only [jointSlotsExec_answer_iff]
  rw [a.J.slotAdequacy_decides]
  constructor
  · rintro ⟨hs, v, hr, ha⟩; exact ⟨hs, v, (a.J.jVerdict_of_adequate hr ha).symm, hr, ha⟩
  · rintro ⟨hs, v, -, hr, ha⟩; exact ⟨hs, v, hr, ha⟩

/-- On validated questions the route declines only for missing, unusable, unfaithful or unresolved
supplied meaning. -/
theorem jointCompletionRelative_declines_supply (a : JointAsk) (hv : (a.J.wf && a.J.qOK a.q) = true)
    {d : Decline} (h : jointSlotsExec a = .decline d) : d.isSupplyOrResource = true := by
  have hm : ∀ w, a.J.slotAdequacy a.q ≠ .malformed w := by
    intro w hm
    unfold Form.Joint.JInput.slotAdequacy at hm
    simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false] at hm
    split at hm <;> (try split at hm) <;> (try split at hm) <;> (try split at hm) <;>
      (try split at hm) <;> (try split at hm) <;> (try split at hm) <;> cases hm
  unfold jointSlotsExec at h
  cases e : a.J.slotAdequacy a.q with
  | adequate v => rw [e] at h; cases h
  | malformed w => exact absurd e (hm w)
  | _ => rw [e] at h; simp only [RouteOut.decline.injEq] at h; subst h; rfl

/-- **The completion-relative joint route** (every joint question; registered after the slot-free
route). -/
def jointCompletionRelativeRoute : Route JointRoute JointAsk Verdict JointAdequate where
  id := .completionRelative
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := jointSlotsExec
  agree := jointCompletionRelative_agree

/-- The joint routes in their registered order. -/
def jointRoutes : List (Route JointRoute JointAsk Verdict JointAdequate) :=
  [jointInquiryRoute, jointCompletionRelativeRoute]

/-- Where the slot-free route answers, the completion-relative analysis answers the same. -/
theorem jointExec_slotAdequacy {a : JointAsk} {v : Verdict} (h : jointExec a = .answer v) :
    a.J.slotAdequacy a.q = .adequate v := by
  unfold jointExec at h
  split at h
  · rename_i v' hv
    simp only [RouteOut.answer.injEq] at h; subst h
    exact a.J.slotAdequacy_of_progress hv
  all_goals cases h

/-- **What the joint routes reply.**  On a validated question they answer with `v` iff the
completion-relative analysis is adequate with `v`, whichever route answers; otherwise they refuse,
and the refusal records, for the completion-relative route, the decline of the analysis's outcome.
So the kind of every refusal is the kind of `Form.Joint.JInput.slotAdequacy`. -/
theorem jointRoutes_reply (a : JointAsk) :
    (∀ v, (∃ r, dispatch validateJoint jointRoutes a = .answered v r) ↔ a.J.slotAdequacy a.q = .adequate v) ∧
    (validateJoint a = none → ∀ rf, dispatch validateJoint jointRoutes a = .refused rf →
      ∃ d, rf = .allDeclined [(.progress, d), (.completionRelative, jointSlotsDecline (a.J.slotAdequacy a.q))]) := by
  have hcr : ∀ v, jointCompletionRelativeRoute.exec a = .answer v ↔ a.J.slotAdequacy a.q = .adequate v :=
    jointSlotsExec_answer_iff a
  constructor
  · intro v
    constructor
    · rintro ⟨r, h⟩
      obtain ⟨rt, hm, -, -, he⟩ := dispatch_inherits h
      simp only [jointRoutes, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · exact jointExec_slotAdequacy he
      · exact (hcr v).mp he
    · intro h
      have hval : validateJoint a = none := by
        have hsup := a.J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
        simp [validateJoint, hsup.wf, hsup.qok]
      unfold dispatch
      rw [hval]
      simp only [jointRoutes, tryRoutes]
      by_cases hcl : jointInquiryRoute.cls a = true
      · rw [if_pos hcl]
        cases he : jointInquiryRoute.exec a with
        | answer w =>
          have := jointExec_slotAdequacy he
          rw [h] at this
          cases this
          exact ⟨_, rfl⟩
        | decline d =>
          simp only [jointCompletionRelativeRoute, ite_true]
          rw [show jointSlotsExec a = .answer v from (hcr v).mpr h]
          exact ⟨_, rfl⟩
      · rw [if_neg hcl]
        simp only [jointCompletionRelativeRoute, ite_true]
        rw [show jointSlotsExec a = .answer v from (hcr v).mpr h]
        exact ⟨_, rfl⟩
  · intro hval rf h
    unfold dispatch at h
    rw [hval] at h
    simp only [jointRoutes, tryRoutes] at h
    have hna : ∀ v, a.J.slotAdequacy a.q ≠ .adequate v := by
      intro v hv
      have hx : jointSlotsExec a = .answer v := (hcr v).mpr hv
      by_cases hcl : jointInquiryRoute.cls a = true
      · rw [if_pos hcl] at h
        cases he : jointInquiryRoute.exec a with
        | answer w => rw [he] at h; cases h
        | decline d =>
          rw [he] at h
          simp only [jointCompletionRelativeRoute, ite_true, hx] at h
          cases h
      · rw [if_neg hcl] at h
        simp only [jointCompletionRelativeRoute, ite_true, hx] at h
        cases h
    have hd := jointSlotsExec_decline a hna
    by_cases hcl : jointInquiryRoute.cls a = true
    · rw [if_pos hcl] at h
      cases he : jointInquiryRoute.exec a with
      | answer w => rw [he] at h; cases h
      | decline d =>
        rw [he] at h
        simp only [jointCompletionRelativeRoute, ite_true] at h
        rw [show jointSlotsExec a = _ from hd] at h
        simp only [Out.refused.injEq] at h
        exact ⟨d, by rw [← h]; rfl⟩
    · rw [if_neg hcl] at h
      simp only [jointCompletionRelativeRoute, ite_true] at h
      rw [show jointSlotsExec a = _ from hd] at h
      simp only [Out.refused.injEq] at h
      exact ⟨_, by rw [← h]; rfl⟩

/-- **The joint routes decide adequacy on questions whose needed supplies are in place**: they answer
a joint question iff its needed supplies are in place and it has an adequate answer. -/
theorem jointRoutes_answers_iff (a : JointAsk) :
    (∃ v r, dispatch validateJoint jointRoutes a = .answered v r) ↔
      a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v := by
  rw [← jointCompletionRelative_exact]
  simp only [jointSlotsExec_answer_iff]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, ((jointRoutes_reply a).1 v).mp hv⟩
  · rintro ⟨v, hv⟩; exact ⟨v, ((jointRoutes_reply a).1 v).mpr hv⟩

/-- **Equivalent constraint lists, equally well formed and interpreted outside the slots, are
answered alike**: the joint routes answer one with `v` iff they answer the other with `v`, and when
both refuse, the analyses behind the refusals are of the same kind
(`Form.Joint.JInput.slotAdequacy_repackage`; `jointRoutes_reply` records the analysis in every
refusal). -/
theorem jointRoutes_repackage (J : Form.Joint.JInput) (q : Form.Joint.JQ) {cs : List Form.Joint.JF}
    (h : J.ConsEquiv cs) (hwf : ({ J with constraints := cs } : Form.Joint.JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : Form.Joint.JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    (∀ v, (∃ r, dispatch validateJoint jointRoutes ⟨{ J with constraints := cs }, q⟩ = .answered v r) ↔
      (∃ r, dispatch validateJoint jointRoutes ⟨J, q⟩ = .answered v r)) ∧
    ((({ J with constraints := cs } : Form.Joint.JInput).slotAdequacy q).kind = (J.slotAdequacy q).kind) := by
  have hr := J.slotAdequacy_repackage h q hwf hns
  refine ⟨fun v => ?_, hr.kind⟩
  rw [(jointRoutes_reply ⟨{ J with constraints := cs }, q⟩).1 v, (jointRoutes_reply ⟨J, q⟩).1 v]
  exact hr.adequate v

/-- What is documented of each joint route. -/
def JointRoute.info : JointRoute → RouteInfo
  | .progress =>
    { label := "joint/progress"
      question := "joint question over structure, reference and attributed claims"
      routeDecl := ``Cascade.Answer.jointInquiryRoute
      agreement := ``Cascade.Answer.jointInquiry_agree
      classTest := "joint constraints use no domain slots"
      procedure := "Form.Joint.JInput.progress (no allowance)"
      declines := "missing or defective supplied meaning, named (jointInquiry_declines_supply); domain-slot constraints" }
  | .completionRelative =>
    { label := "joint/completion-relative"
      question := "every validated joint question the slot-free route does not answer: answered exactly when the needed supplies are in place (Form.Joint.JInput.NeededSupplied: well-formedness, the needs from no slot, and a meaning, a contract and type content at every slot instance essential on the potential-admission stratum), the supplied meanings lie within their contracts at those instances, and every completion-relative reading gives one verdict (jointCompletionRelative_exact)"
      routeDecl := ``Cascade.Answer.jointCompletionRelativeRoute
      agreement := ``Cascade.Answer.jointCompletionRelative_agree
      classTest := "every joint question (tried after joint/progress)"
      procedure := "Form.Joint.JInput.slotAdequacy: the needed supplies (instances essential on the potential-admission stratum, decided by the expansion), faithfulness there, then the exact criterion by expansion of the slot instances read under each reference assignment (exponential; no allowance)"
      declines := "malformed input; a missing or unusable needed supply, named; the culprits of an unfaithful meaning; an unresolved meaning with its contested answers and the instances left open (jointCompletionRelative_declines_supply)" }

/-- The label of a route, as printed in replies and tables. -/
def JointRoute.label (r : JointRoute) : String := (JointRoute.info r).label

/-- **The joint setting**: joint questions over structure, reference and attributed claims. -/
@[reducible] def Setting.joint : Setting where
  name := "joint"
  Q := JointAsk
  A := Verdict
  Correct := JointAdequate
  Id := JointRoute
  routes := [.progress, .completionRelative]
  routes_complete := fun r => by cases r <;> decide
  info := JointRoute.info
  Policy := Unit
  default := ()
  validate := validateJoint
  registry := fun _ => jointRoutes
  distinct := fun _ => ids_nodup_of_eq rfl (by decide)

theorem joint_functional : Setting.joint.Functional := jointAdequate_functional

/-- The joint setting asks through the two joint routes. -/
theorem Setting.joint_askWith (a : JointAsk) :
    Setting.joint.askWith () a = dispatch validateJoint jointRoutes a := rfl

theorem validateJoint_none {a : JointAsk} (h : validateJoint a = none) : (a.J.wf && a.J.qOK a.q) = true := by
  by_contra hne
  simp [validateJoint, hne] at h

/-- **The account of the joint setting.** -/
def Setting.Account.joint : Setting.joint.Account where
  Class := Option Bool
  classes := [none, some true, some false]
  complete := fun c => by rcases c with _ | _ | _ <;> decide
  classify := Setting.joint.classifyValid jointSlotFree
  label
    | none => "joint: refused by validation"
    | some true => "joint: slot-free constraints"
    | some false => "joint: constraints with domain slots"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some true => .covers .progress (fun _ q hq => by
      obtain ⟨hv, hs⟩ := Setting.classifyValid_some hq
      refine ⟨hv, jointInquiryRoute, List.mem_cons_self .., rfl, hs, fun d hd => ?_⟩
      exact jointInquiry_declines_supply q (validateJoint_none hv) hs hd) none
    | some false => .covers .completionRelative (fun _ q hq => by
      obtain ⟨hv, -⟩ := Setting.classifyValid_some hq
      refine ⟨hv, jointCompletionRelativeRoute, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl,
        rfl, fun d hd => ?_⟩
      exact jointCompletionRelative_declines_supply q (validateJoint_none hv) hd) none

end Cascade.Answer
