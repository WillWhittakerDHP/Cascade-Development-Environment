import Form.Typed
import Form.Demo

/-!
# Form.TypedDemo — the typed progression on the furnace: hypothesis, role evidence, assessment,
the four explanations, classification evidence, replacement, withdrawal and generalization

Every `example` is decided by the kernel.  The three furnace types below are **supplied**
discriminating interpretations, not an equipment taxonomy or a norm.  No efficiency benefit of
typing is claimed: typing supplies role names and requirement questions, not a faster search.
-/

namespace Form.TypedDemo
open Form Form.Pres Form.Demo

/-- Generic observations: the furnace body `1`, ducts `2`, `3`, flue `4`, wall vent `5`;
nothing recorded about exhaust (= `Form.Demo.PA`). -/
def O : Pres := PA

/-! ## Supplied type interpretation (every type's content lives here, not in a hypothesis) -/

def rCollarFlue : RReq := ⟨"exhaust collar to flue", [.role 0], [.ext 4], 1⟩
def rPipeVent : RReq := ⟨"exhaust pipe to wall vent", [.role 0], [.ext 5], 1⟩
def rExhaustAny : RReq := ⟨"exhaust to flue or wall vent", [.role 0], [.ext 4, .ext 5], 1⟩

/-- Atmospheric: one role (the draft-hood collar); conformance requires it to reach the flue. -/
def atmospheric : TypeSpec := ⟨"atmospheric", [0], [], [rCollarFlue]⟩
/-- Direct-vent: classification criterion — the exhaust terminates at the wall vent. -/
def directVent : TypeSpec := ⟨"direct-vent", [0], [rPipeVent], [rPipeVent]⟩
/-- Generic gas furnace: exhaust reaches the flue or the wall vent. -/
def gasFurnace : TypeSpec := ⟨"gas-furnace", [0], [], [rExhaustAny]⟩

def I : Interp :=
  ⟨[atmospheric, directVent, gasFurnace], [("atmospheric", "direct-vent")],
   [("atmospheric", "gas-furnace", [(0, 0)]), ("direct-vent", "gas-furnace", [(0, 0)])]⟩

/-- The hypothesis: furnace `1` is atmospheric; its collar role is named `12`. -/
def Hatm : Hyp := ⟨1, "atmospheric", [(0, 12)]⟩
/-- The competing hypothesis: direct-vent, the same exhaust component in role `0`. -/
def Hdv : Hyp := ⟨1, "direct-vent", [(0, 12)]⟩
/-- The generic hypothesis. -/
def Hgas : Hyp := ⟨1, "gas-furnace", [(0, 12)]⟩

def A0 : Account := ⟨O, [], []⟩

/-! ## 1. Generic → typed: the role is exposed, not invented -/

def A1 : Account := A0.specialize Hatm

example : (Hatm.viewC I A1.obs).map (fun V => V.unsettled) = some [12] := by decide
-- the view adds no observation (`viewC_fieldA`): observation questions keep their answers
example : (Hatm.viewC I O).map (fun V => V.ask [2] [3] 2) = some (O.ask [2] [3] 2) := by decide
-- before role evidence the requirement on the role cannot be evaluated (inability, not falsity)
example : assessConf I A1.obs Hatm 3 4 rCollarFlue =
    .unassessed "the existence of an endpoint is unsettled: supply existence evidence (establish / normalize)" := by
  decide

/-- **Guard**: the furnace read as a point.  Exposing roles inside an atomic bearer
would be an interior revision, so the view is refused and every view-based assessment is
`unassessed`; role adoption *inside* the bearer is refused; adoption as a fresh top-level referent
(containment not claimed) is allowed. -/
def Opt : Pres := { O with openI := [] }

example : Hatm.viewC I Opt = none := by decide
set_option maxRecDepth 4000 in
example : assessConf I Opt Hatm 3 4 rCollarFlue = .unassessed msgNoView := by decide
-- a hypothesis naming a type outside the interpretation has no view and no classification verdict
example : (Hyp.viewC ⟨1, "direct-vent-lax", [(0, 12)]⟩ I O).isNone = true := by decide
example : (Opt.observeRole Hatm 0 true [.exists_ 12]).isNone = true := by decide
example : (Opt.observeRole Hatm 0 false [.exists_ 12]).map (fun Q => Q.ask [2] [3] 2) =
    some (Opt.ask [2] [3] 2) := by decide

/-! ## 2. Role evidence: the collar is seen on the furnace, leading to the wall vent, not the flue -/

/-- `inside = true`: the inspector observed the collar as part of the furnace (containment is an
observation here, not a consequence of the type). -/
def A2 : Account := (A1.observeRole 0 0 true [.present (12, 5), .absent (12, 4)]).getD A1

example : (A1.observeRole 0 0 true [.present (12, 5), .absent (12, 4)]).isSome = true := by decide
-- with this evidence the role referent is an observed part of the furnace; its existence is
-- entailed by the known connection and recorded by `normalize` (`normalize_iff`)
example : A2.obs.refs = [1, 2, 3, 4, 5, 12] ∧ A2.obs.unsettled = [] := by decide
-- a question about the role is admissible
example : A2.obs.ask [12] [5] 1 = .determined true := by decide
-- the role requirement is an established mismatch; the instance stays represented
example : assessConf I A2.obs Hatm 3 4 rCollarFlue = .mismatch := by decide

/-! ## 3. Is the type warranted?  Classification is a question, not a presupposition -/

example : assessType I A2 Hatm 3 4 = .unresolved := by decide
-- the four explanations.  Misclassification is viable because the supplied competitor has a joint
-- criteria witness and no refuting fact (`explMisclassified_viable`).  The same direct-vent
-- hypothesis is also a viable *conforming alternative* (its own criterion and requirement can hold
-- jointly): the two rows answer different questions — "could the bearer be of a declared-
-- incompatible type?" and "could it be a conforming instance of that type under that type's own
-- requirements?" — so both may be viable at once.  Neither row reads the disputed
-- atmospheric requirement.
example : explain I A2 Hatm rCollarFlue [Hdv] 3 4 =
    [(.unobserved, .excluded), (.conformingAlt "direct-vent", .viable), (.misclassified, .viable),
     (.nonconforming, .viable)] := by decide
-- a generalization is not a competitor: with only the generic hypothesis supplied, misclassification
-- is not witnessed.  The generic hypothesis is a *viable alternative* classification with no
-- supplied incompatibility, and is reported as exactly that
set_option maxRecDepth 4000 in
example : explMisclassified I A2 Hatm [Hgas] 3 4 = .unassessed msgAltOnly := by decide

/-! ## 4. Classification evidence: the nameplate says direct-vent -/

def A3 : Account := A2.addFact ⟨1, "direct-vent", true⟩

example : assessType I A3 Hatm 3 4 = .refuted .facts := by decide
-- once the type is refuted, neither conformance explanation
-- applies to it — "unobserved" is inapplicable like "nonconforming"
set_option maxRecDepth 4000 in
example : explain I A3 Hatm rCollarFlue [Hdv] 3 4 =
    [(.unobserved, .inapplicable "the type hypothesis is refuted: conformance to it does not apply"),
     (.conformingAlt "direct-vent", .viable), (.misclassified, .established .facts),
     (.nonconforming, .inapplicable "the type hypothesis is refuted: conformance to it does not apply")] := by
  decide
-- the same evidence supports the competing hypothesis, whose criterion is satisfied
example : assessType I A3 Hdv 3 4 = .supported := by decide

/-! ## 5. Replace, withdraw, generalize: no observation is erased -/

def A4 : Account := (A3.replace 0 Hdv).getD A3

example : (A3.replace 0 Hdv).isSome = true ∧ (A3.replace 5 Hdv).isNone = true := by decide
example : A4.obs = A3.obs := rfl
example : assessConf I A4.obs Hdv 3 4 rPipeVent = .satisfied := by decide

def A5 : Account := (A4.withdraw 0).getD A4

-- the hypothesis is gone; the role referent and its evidence remain observations
example : A5.hyps.length = 0 := by decide
example : A5.obs.ask [12] [5] 1 = .determined true := by decide
example : A5.obs.ask [12] [4] 1 = .determined false := by decide
-- the furnace still reaches the vent: the collar's containment was *observed* (inside = true)
example : A5.obs.ask [1] [5] 1 = .determined true := by decide

/-- The same evidence recorded with containment **not** claimed: the collar becomes a
fresh top-level referent.  Withdrawing the hypothesis then leaves no type-derived mereology behind. -/
def A2top : Account := (A1.observeRole 0 0 false [.present (12, 5), .absent (12, 4)]).getD A1

example : (((A2top.withdraw 0).getD A2top).obs.ask [1] [5] 1) = .underdetermined := by decide
example : (((A2top.withdraw 0).getD A2top).obs.ask [12] [5] 1) = .determined true := by decide

/-- Generalize the atmospheric hypothesis (before the nameplate) to a generic gas furnace; the
role binding moves through the interpretation's slot map. -/
def A2g : Option Account := A2.generalize I 0 "gas-furnace"

example : (A2g.map (fun A => A.hyps)) = some [Hgas] := by decide
example : assessConf I A2.obs Hgas 3 4 rExhaustAny = .satisfied := by decide
-- generalization is not an inverse of specialization: the role evidence recorded in between stays
example : (A2g.map (fun A => A.obs)) = some A2.obs := by decide

/-! ## 6. A classification criterion can refute a hypothesis structurally; inability is not
"unrefuted" -/

def A6 : Account := (A1.observeRole 0 0 true [.present (12, 4), .absent (12, 5)]).getD A1

example : assessType I A6 Hdv 3 4 = .refuted .failedCriterion := by
  decide
example : assessType I A6 Hatm 3 4 = .unresolved := by decide
example : assessConf I A6.obs Hatm 3 4 rCollarFlue = .satisfied := by decide
-- with no node budget the criterion is not evaluated: the status is unassessed, not unresolved
example : assessType I A6 Hdv 3 0 = .unassessed "node budget exhausted while assessing a criterion" := by
  decide

/-- Contradictory observations: no classification verdict and no explanation is reported. -/
def Ae : Account := ⟨{ O with known := [(2, 1)], excluded := [(2, 1)] }, [Hatm], []⟩

example : assessType I Ae Hatm 3 4 = .emptyFamily := by decide
example : explMisclassified I Ae Hatm [Hdv] 3 4 = .emptyFamily ∧ explConformingAlt I Ae Hdv = .emptyFamily := by
  decide

/-! ## 7. The explanation contract on the furnace

* *Atmospheric* has no classification criterion in this interpretation, so in `A2` (collar observed
  to the wall vent, absent to the flue) its nonconformance has a type-consistent witness: `viable`
  (`explNonconforming_viable`).  Before role evidence (`A1`) it is `unassessed` (the role's
  existence is unsettled), not `viable`.
* *Direct-vent*'s classification criterion **is** its requirement (exhaust to the wall vent), so a
  direct-vent can never be a nonconforming direct-vent here: `excluded`, whether the type is merely
  held (`A2dv`) or supported by the nameplate (`A3`).  In `A6` (collar to the flue) the **raw**
  requirement fails (`reqMayFail`, the marginal question), but the failed criterion refutes the
  classification, so typed nonconformance does not apply: the raw failure is a reason to doubt the
  type, not a nonconforming direct-vent.
* The declared-incompatible *direct-vent* is the competitor that witnesses misclassification (the
  bearer may be a direct-vent: `clsPossible`); the generic *gas-furnace* is a possible alternative
  classification, not a competitor (`Form.Typed`, section "Conformance and the four
  explanations"; `Form.TypedChecks`).
* Before role evidence but with the nameplate (`A1n`): the atmospheric
  hypothesis is refuted and every conformance explanation of it is inapplicable. -/

example : explNonconforming I A2 Hatm rCollarFlue 3 4 = .viable := by decide
-- before role evidence the collar may exist and reach the flue: the discrepancy may be merely
-- unobserved (possibility includes the role's existence), while nonconformance is not assessed
example : explUnobserved I A1 Hatm rCollarFlue 3 4 = .viable := by decide
set_option maxRecDepth 4000 in
example : explNonconforming I A1 Hatm rCollarFlue 3 4 =
    .unassessed "the existence of an endpoint is unsettled: supply existence evidence (establish / normalize)" := by
  decide

/-- The direct-vent hypothesis held on the same observations, before the nameplate. -/
def A2dv : Account := { A2 with hyps := [Hdv] }

example : assessType I A2dv Hdv 3 4 = .unresolved := by decide
example : explNonconforming I A2dv Hdv rPipeVent 3 4 = .excluded := by decide
example : explNonconforming I A3 Hdv rPipeVent 3 4 = .excluded := by decide
example : reqMayFail I A6.obs Hdv rPipeVent 3 4 = .viable := by decide
set_option maxRecDepth 4000 in
example : explNonconforming I A6 Hdv rPipeVent 3 4 =
    .inapplicable "the type hypothesis is refuted: conformance to it does not apply" := by decide
-- the whole explanation table with both supplied hypotheses
example : explain I A2 Hatm rCollarFlue [Hdv, Hgas] 3 4 =
    [(.unobserved, .excluded), (.conformingAlt "direct-vent", .viable), (.conformingAlt "gas-furnace", .viable),
     (.misclassified, .viable), (.nonconforming, .viable)] := by decide
-- the competitor relation: declared incompatibility, not mere difference of type
example : competitors I Hatm [Hdv, Hgas] = [Hdv] ∧ alternatives I Hatm [Hdv, Hgas] = [Hgas] := by decide

/-- The nameplate read before any role evidence. -/
def A1n : Account := A1.addFact ⟨1, "direct-vent", true⟩

set_option maxRecDepth 4000 in
example : explain I A1n Hatm rCollarFlue [Hdv] 3 4 =
    [(.unobserved, .inapplicable "the type hypothesis is refuted: conformance to it does not apply"),
     (.conformingAlt "direct-vent", .viable),
     (.misclassified, .established .facts),
     (.nonconforming, .inapplicable "the type hypothesis is refuted: conformance to it does not apply")] := by
  decide

end Form.TypedDemo
