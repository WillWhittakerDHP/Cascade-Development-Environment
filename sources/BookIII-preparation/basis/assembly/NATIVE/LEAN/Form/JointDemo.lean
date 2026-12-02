import Form.JointLimits
import Form.JointMembership
import Form.Progress
import Form.ContractChecks
import Form.JointBridge
import Cascade.Examples.Inference

/-!
# Form.JointDemo — the joint family, membership, variation, adequacy and the route to an
exact verdict, on examples: a connected path, changes, a second setting, and named supply defects

Every `example` and `theorem` is decided or proved by the kernel during the build.  The examples
are constructed for the purpose: the furnace and plumbing type contents, meanings and contracts
below are **supplied assumptions** chosen to exercise the generic machinery, not equipment
taxonomies, norms or physical laws.

1. Joint open structure, reference and attribution (§1).
2. Independent membership connected to assessment (§2).
3. Legitimate variation relative to the disputed requirement (§3).
4. Adequacy under supplied domain meanings (§4).
5. From an unsupported inquiry to an exact verdict (§5).
6. A connected path with changes (§6) and a second, materially different setting (§7).
7. Missing and malformed supplies are named, never read as verdicts (§8).
8. Supply completeness: what the engine reads is supplied and usable (§9); supplies are attached,
   unambiguous and used whole (§10); report treatments, interpretation relations, supertype
   entries and slot identification (§11).
-/

namespace Form.JointDemo
open Form Form.Pres Form.Joint Form.Joint.JInput

set_option maxRecDepth 100000

/-! ## §1 — Joint open structure, uncertain reference and attributed claims

Pipe A `1` (closed boundary: may connect only to the drain), pipe B `2` (existence unsettled,
open boundary), furnace `3` (open interior), drain `4` (closed boundary).  Pipe B is observed not
to connect to the drain.  Descriptions: `0` "the leaking pipe" ∈ {A, B}; `1` "the drain";
`2` "the furnace"; `3` "the pipe behind the panel" (= B). -/


/-- The inspector (source `0`) reports that the leaking pipe connects to the drain, under policy `p`. -/
def Jl (p : Cascade.Policy) : JInput :=
  { pres := Pl, nDesc := 4, cands := [[some 1, some 2], [some 4], [some 3], [some 2]],
    reports := [⟨0, .link 0 1 true⟩], policy := [(0, p)] }


example : Pl.wellDeclared = true := by decide

/-! ### Correlated reference and structure, inside one joint family

`Pl2` widens the scope: pipe B may also connect to the drain.  A supplied assumption (labeled, a
joint constraint): the pipe behind the panel has one outlet — it does not both drain and reach the
furnace.  The inspector reports, strictly, that the leaking pipe drains. -/


/-- No false possibility: "does the leaking pipe reach the furnace?" is determined **no**, where
pairing the family's own possible reference with its own possible structure would admit yes. -/
example : (Jd .strict).jointAsk qReach = .verdict (.determined .no) := by decide
-- the qualified policy has the same effect (both descriptions always refer); recorded, the
-- report imposes nothing and the answer is open
example : (Jd .ifDenotes).jointAsk qReach = .verdict (.determined .no) ∧
    (Jd .record).jointAsk qReach = .verdict (.underdetermined ⟨true, true, false⟩) := by decide

/-! ### A claim-source change, by the supplied policy (on `Pl`)

In `Pl` pipe B is observed not to connect to the drain. -/

example : (Jl .strict).jointAsk qReach = .verdict (.determined .no) := by decide

-- recorded testimony constrains nothing: pipe B is back, and the answer is open
example : (Jl .record).jointAsk qReach = .verdict (.underdetermined ⟨true, true, false⟩) := by decide
-- a rejected source is reported as rejected and imposes nothing
example : ({ Jl .strict with rejected := [0] } : JInput).treatOf 0 = .rejects ∧
    ({ Jl .strict with rejected := [0] } : JInput).jointAsk qReach =
      .verdict (.underdetermined ⟨true, true, false⟩) := by decide
example : (Jl .strict).treatOf 0 = .constrains ∧ (Jl .ifDenotes).treatOf 0 = .qualifies ∧
    (Jl .record).treatOf 0 = .records := by decide

/-! ### No false certainty from mismatched marginals -/

/-- A second strict source (`1`) says the leaking pipe *is* the pipe behind the panel. -/
def Jid : JInput :=
  { Jl .strict with reports := [⟨0, .link 0 1 true⟩, ⟨1, .ident 0 3 true⟩], policy := [(0, .strict), (1, .strict)] }

-- each source alone yields a definite reading …
example : ({ Jid with reports := [⟨1, .ident 0 3 true⟩] } : JInput).jointAsk ⟨.tt, .refIs 0 2⟩ =
    .verdict (.determined .yes) := by decide
example : (Jl .strict).jointAsk ⟨.tt, .refIs 0 1⟩ = .verdict (.determined .yes) := by decide
-- … but together they leave **no admissible situation** — reported as such, not as an answer
example : Jid.jointAsk qReach = .verdict .noAdmissible := by decide

/-- The empty joint family, semantically. -/
theorem Jid_empty : ¬ ∃ s, Jid.JAdm s := by
  have h : Jid.jointAsk qReach = .verdict .noAdmissible := by decide
  have hv := Jid.jointAsk_eq h
  intro ⟨s, hs⟩
  have : Jid.JPossible qReach (Jid.jAns s qReach) := ⟨s, hs, rfl⟩
  have hn := (Cascade.Verdict.ofPoss_noAdmissible_iff _).1 (hv.symm.trans rfl : Jid.jVerdict qReach = _)
  cases e : Jid.jAns s qReach <;> rw [e] at this <;> simp_all

/-! ### Overlap with the presentation procedure -/

-- a single-candidate reading of the presentation recovers the presentation's own exact answer
def Jform : JInput := { pres := Pl, nDesc := 2, cands := [[some 1], [some 3]] }
example : Jform.jointAsk ⟨.tt, .route [0] [1] 2⟩ = .verdict (.determined .no) ∧
    Pl.ask [1] [3] 2 = .determined false := by decide

/-! ## §2 — Membership as an interpreted component, connected to assessment

The base presentation of `Form.TypedChecks` / `Form.ContractChecks`: two settled points `1`, `2`; type `T`
whose necessary criterion and conformance requirement are both "`1` reaches `2` in one
connection".  A nameplate is classification evidence, under the policy of its source. -/

def qT : RReq := TypedChecks.q

/-! ### The evidence policy is not membership -/

-- the nameplate makes the evidence policy `assessType` return `supported` …
example : assessType TypedChecks.I ContractChecks.Asup TypedChecks.h 2 8 = .supported := by decide
-- … while, with the nameplate merely recorded, modeled membership is **unresolved**: the policy
-- outcome is only a policy outcome
example : (JT .record true).memAssess 0 "T" = .status .unresolved := by decide

theorem policy_supported_membership_open :
    (∃ s, (JT .record true).JAdm s ∧ ∃ b, s.ref 0 = some b ∧ s.v.mem b "T" = true) ∧
    (∃ s, (JT .record true).JAdm s ∧ ∃ b, s.ref 0 = some b ∧ s.v.mem b "T" = false) :=
  (JT .record true).memAssess_unresolved (by decide)

/-! ### Trusted evidence restricts the family, explicitly -/

-- a trusted nameplate establishes membership …
example : (JT .strict true).memAssess 0 "T" = .status .established := by decide
-- … the raw observational family leaves it unresolved …
example : (JT .strict true).rawOf.memAssess 0 "T" = .status .unresolved := by decide
-- … the restriction is warranted by the source's treatment …
example : (JT .strict true).clsWarrant = [(⟨0, .cls 0 "T" true⟩, .constrains)] := by decide
-- … and it is visible: a situation in which the criterion fails is admissible in the recorded
-- (raw) reading and not in the trusted one
example : (JT .strict true).exists_ (.not (.role 0 "T" (rreqSF qT))) = some false ∧
    (JT .record true).exists_ (.not (.role 0 "T" (rreqSF qT))) = some true := by decide

theorem trusted_nameplate_establishes :
    (∃ s, (JT .strict true).JAdm s ∧ ∃ b, s.ref 0 = some b) ∧
      ∀ s, (JT .strict true).JAdm s → ∀ b, s.ref 0 = some b → s.v.mem b "T" = true :=
  (JT .strict true).memAssess_established (by decide)

/-- **Contrary observations are not deleted**: a trusted nameplate against observations under
which the necessary criterion cannot hold leaves no admissible situation — not membership. -/
def Px : Pres := TypedChecks.P.observeAbsent (1, 2)
example : (JT .strict true Px).memAssess 0 "T" = .status .emptyFamily ∧
    (JT .record true Px).memAssess 0 "T" = .status .refuted := by decide

theorem trusted_contradiction_empty : ¬ ∃ s, (JT .strict true Px).JAdm s :=
  (JT .strict true Px).memAssess_empty (d := 0) (t := "T") (by decide)

/-! ### Necessary criteria are not sufficient; sufficient conditions are supplied content -/

-- The criterion holds in every completion (some situation has it without membership:
-- `criteria_hold_without_membership`, in `Form.JointMembership`) …
example : Po.askQ .tt (.atom (.route [1] [2] 1)) = some (.determined .yes) := by decide
-- … yet membership is unresolved (no sufficient condition is supplied) and a recorded negative
-- nameplate changes nothing; a trusted one refutes
example : (JT .record false Po).memAssess 0 "T" = .status .unresolved ∧
    (JT .strict false Po).memAssess 0 "T" = .status .refuted := by decide


/-- A supplied sufficient condition (here: the same link) makes membership follow from the
observations. -/
def JTs : JInput := { JT .record true Po with tdefs := [⟨"T", .tt, .atom (.route [.bearer] [.ext 2] 1)⟩] }
example : JTs.memAssess 0 "T" = .status .established := by decide

/-! ### A member that violates a requirement — decided, where the extremal procedure is not

`P3o` (`Form.TypedChecks`): the criterion `1 → 2` and the requirement `1 → 3` (two connections)
are both uncertain; `viabNoGiven` reports the joint question `unassessed`. -/

def T3 : TypeSpec := ⟨"T3", [], [⟨"1 to 2", [.bearer], [.ext 2], 1⟩], [⟨"1 to 3", [.bearer], [.ext 3], 2⟩]⟩
def J3 : JInput :=
  { pres := TypedChecks.P3o, nDesc := 1, cands := [[some 1]], interp := ⟨[T3], [], []⟩, typing := [(1, "T3", [])] }

example : TypedChecks.P3o.viabNoGiven 2 8 [TypedChecks.c12] TypedChecks.c13 = .unassessed msgJointUnsup := by
  decide

theorem member_violates_requirement :
    ∃ s, J3.JAdm s ∧ J3.jholds s (memberViolates 0 "T3" (.atom (.route [.bearer] [.ext 3] 2))) :=
  J3.exists_true_sound (by decide)

/-! ## §3 — Legitimate variation relative to the disputed requirement

Furnace `1` (open interior), collar `2` (part), draft hood `3` (part, existence unsettled), flue
`4`, wall vent `5`, pipes `6`, `7` (existence unsettled).  The collar is observed not to connect
directly to the wall vent.  Supplied types (assumptions): **atmospheric** — necessary: exhaust
leaves to flue or wall within two connections (criterion) and no direct collar–wall connection;
sufficient: the hood exists and connects to the collar; requirements: "vents to flue" (collar to
flue within two) and "hood to collar".  **Direct-vent** — necessary: collar to wall in one;
incompatible with atmospheric.  **Power-vented** — a declared specialization of atmospheric;
necessary: collar reaches the wall within two. -/

def PF : Pres where
  refs := [1, 2, 3, 4, 5, 6, 7]
  parent := [(2, 1), (3, 1)]
  openI := [1]
  closedB := []
  unsettled := [3, 6, 7]
  known := []
  possible := []
  excluded := [(2, 5)]

def collarTo (x : Nat) (ℓ : Nat) : SF Term := .atom (.route [.role 0] [.ext x] ℓ)
def rFlue : RReq := ⟨"vents to flue", [.role 0], [.ext 4], 2⟩
def rHood : RReq := ⟨"hood to collar", [.role 1], [.role 0], 1⟩
def atm : TypeSpec := ⟨"atmospheric", [0, 1], [⟨"exhaust leaves", [.role 0], [.ext 4, .ext 5], 2⟩], [rFlue, rHood]⟩
def dv : TypeSpec := ⟨"direct-vent", [0], [⟨"sealed to wall", [.role 0], [.ext 5], 1⟩],
  [⟨"vents to wall", [.role 0], [.ext 5], 1⟩]⟩
def pv : TypeSpec := ⟨"power-vented", [0, 1], [], [⟨"vents to wall via inducer", [.role 0], [.ext 5], 2⟩]⟩
def IF : Interp := ⟨[atm, dv, pv], [("atmospheric", "direct-vent")],
  [("power-vented", "atmospheric", [(0, 0), (1, 1)])]⟩
def tdAtm : TypeDef := ⟨"atmospheric", .not (collarTo 5 1),
  .and (.atom (.ex (.role 1))) (.atom (.route [.role 1] [.role 0] 1))⟩
def tdPv : TypeDef := ⟨"power-vented", collarTo 5 2, .ff⟩

/-- Descriptions: `0` the furnace; `1` "the vent connector" ∈ {6, 7}; `2` the collar. -/
def JF : JInput :=
  { pres := PF, nDesc := 3, cands := [[some 1], [some 6, some 7], [some 2]],
    interp := IF, tdefs := [tdAtm, tdPv],
    typing := [(1, "atmospheric", [(0, 2), (1, 3)]), (1, "direct-vent", [(0, 2)]),
      (1, "power-vented", [(0, 2), (1, 3)])] }

/-- The supplied variation: for **"vents to flue"** of an atmospheric furnace, a power-vented
furnace replaces it by venting to the wall within two connections. -/
def V : List Variation := [⟨"atmospheric", "vents to flue", [.replacedBy "power-vented" (collarTo 5 2)]⟩]

example : JF.memAssess 0 "atmospheric" = .status .unresolved := by decide
example : JF.memAssess 0 "direct-vent" = .status .refuted := by decide

-- the disputed requirement "vents to flue": a legitimate departure, an unexcused one and a
-- misclassification are each possible; conforming as direct-vent is excluded
example : JF.varExplain V 0 "atmospheric" rFlue ["direct-vent"] =
    [(.legitimate, .viable), (.unexcused, .viable), (.misclassified, .viable),
     (.conformingElsewhere "direct-vent", .excluded)] := by decide

/-- **Requirement-specific**: disputing "hood to collar" instead — no clause is supplied for it,
so no departure from it is legitimate, though the bearer and its classifications are the same. -/
example : JF.varExplain V 0 "atmospheric" rHood ["direct-vent"] =
    [(.legitimate, .excluded), (.unexcused, .viable), (.misclassified, .viable),
     (.conformingElsewhere "direct-vent", .excluded)] := by decide

/-- **Conforming to another type's own requirements is not legitimate variation**: without the
variation structure, the bearer may conform as power-vented, yet no departure from "vents to
flue" is legitimate. -/
example : JF.varExplain [] 0 "atmospheric" rFlue ["power-vented"] =
    [(.legitimate, .excluded), (.unexcused, .viable), (.misclassified, .viable),
     (.conformingElsewhere "power-vented", .viable)] := by decide

theorem legitimate_departure_witness :
    ∃ s, JF.JAdm s ∧ JF.LegitimateDeparture V s 0 "atmospheric" rFlue :=
  JF.legitimate_viable (by decide)

theorem unexcused_departure_witness :
    ∃ s, JF.JAdm s ∧ JF.UnexcusedDeparture V s 0 "atmospheric" rFlue :=
  JF.unexcused_viable (by decide)

-- an ill-formed clause (a replacing type that is not a declared specialization) is reported
example : JF.varExplain [⟨"atmospheric", "vents to flue", [.replacedBy "direct-vent" (collarTo 5 1)]⟩]
    0 "atmospheric" rFlue [] =
    [(.legitimate, .notDecided (msgMalformed ["the question rests on ill-formed variation records"]))] := by
  decide

/-! ## §4 — Adequacy under supplied domain meanings

Collar `2`, connector pipe `6`, flue `4`, wall vent `5`; the collar is known to connect to the
pipe and the pipe to the flue; no direct collar–flue or collar–wall connection.  The inspector's
word "vents outdoors" is a domain slot. -/

def PA : Pres where
  refs := [2, 4, 5, 6]
  parent := []
  openI := []
  closedB := []
  unsettled := []
  known := [(2, 6), (6, 4)]
  possible := []
  excluded := [(2, 4), (2, 5)]

def mOut (ℓ : Nat) : Meaning := ⟨"vents outdoors", .atom (.route [.arg 0] [.ext 4, .ext 5] ℓ)⟩
def kOut (lo hi : Nat) : Contract :=
  ⟨"vents outdoors", .atom (.route [.arg 0] [.ext 4, .ext 5] lo), .atom (.route [.arg 0] [.ext 4, .ext 5] hi)⟩
def JA (m lo hi : Nat) : JInput :=
  { pres := PA, nDesc := 1, cands := [[some 2]], meanings := [mOut m], contracts := [kOut lo hi] }
def qOut : JQ := ⟨.tt, .slot "vents outdoors" [0]⟩

/-- **Two interpretations of the same slot give different answers.** -/
example : (JA 1 1 3).jointAsk qOut = .verdict (.determined .no) ∧
    (JA 3 1 3).jointAsk qOut = .verdict (.determined .yes) := by decide

-- a contract admitting both: the open meaning is exposed as an obligation
example : (JA 2 1 3).adequacy qOut = .unresolvedMeaning ["vents outdoors"] := by decide
theorem loose_contract_not_invariant : ¬ (JA 2 1 3).MeaningInvariant qOut :=
  (JA 2 1 3).adequacy_unresolved (ns := ["vents outdoors"]) (by decide)

-- supplying the deficient item (a contract that fixes the distinction this inquiry needs)
example : (JA 2 2 2).adequacy qOut = .adequate (.determined .yes) := by decide
-- a contract need not be exact to be adequate: [2, 3] already decides this inquiry
example : (JA 2 2 3).adequacy qOut = .adequate (.determined .yes) := by decide
-- a meaning that is present but violates its contract ("within one" against a contract fixing
-- "within two")
example : (JA 1 2 2).adequacy qOut = .unfaithful ["vents outdoors"] := by decide
theorem violated_contract : ¬ (JA 1 2 2).Faithful qOut :=
  (JA 1 2 2).adequacy_unfaithful (ns := ["vents outdoors"]) (by decide)
-- a missing meaning and a missing contract are different obligations, each named
example : ({ JA 2 2 2 with meanings := [] } : JInput).adequacy qOut = .blocked [.meaning "vents outdoors"] ∧
    ({ JA 2 2 2 with contracts := [] } : JInput).adequacy qOut = .noContract ["vents outdoors"] := by decide
-- inconsistent evidence and genuine underdetermination stay distinct from missing meaning
example : ({ JA 2 2 2 with pres := PA.observeAbsent (2, 6) } : JInput).adequacy qOut =
    .adequate .noAdmissible := by decide
example : ({ JA 2 2 2 with pres := { PA with known := [] } } : JInput).adequacy qOut =
    .adequate (.underdetermined ⟨true, true, false⟩) := by decide

/-- **The preparation contract changes as proved**: before the supply the route stops at the
obligation; after it the entry conditions hold and the route reaches the verdict. -/
theorem supply_changes_contract :
    (JA 2 1 3).progress qOut = .unresolvedMeaning ["vents outdoors"] ∧
      (JA 2 2 2).Entry qOut ∧ (JA 2 2 2).progress qOut = .verdict ((JA 2 2 2).jVerdict qOut) := by
  have he : (JA 2 2 2).Entry qOut := ((JA 2 2 2).progress_verdict_iff qOut).1 ⟨.determined .yes, by decide⟩
  exact ⟨by decide, he, (JA 2 2 2).progress_reaches he⟩

/-- **The entry conditions without running the route**: the exact contract equals the supplied
meaning at every instance the question can use (`entry_of_exact`). -/
theorem JA_entry_exact : (JA 2 2 2).Entry qOut := by
  refine (JA 2 2 2).entry_of_exact (by decide) (by decide) (by decide)
    (fun c hc => by simp [JA] at hc) (by decide) (by decide) ?_
  intro ρ p hp
  rcases h0 : ρ 0 with _ | b
  · simp [JInput.insts, JInput.occs, qOut, JF.slotOccs, h0] at hp
  · simp [JInput.insts, JInput.occs, qOut, JF.slotOccs, h0] at hp
    subst hp
    exact ⟨_, rfl, rfl⟩

/-- **Sufficiency**: every interpretation within the adequate contract — any predicate on
situations — gives the same verdict. -/
theorem any_faithful_meaning_same_verdict (M : JSit → String → List Nat → Prop)
    (hM : ∀ s, (JA 2 2 2).JAdm s → (JA 2 2 2).Within s qOut (M s)) :
    (JA 2 2 2).jVerdictM qOut M = (JA 2 2 2).jVerdict qOut := by
  obtain ⟨hf, hi, -⟩ := (JA 2 2 2).adequacy_sound (q := qOut) (v := .determined .yes) (by decide)
  exact (JA 2 2 2).meaning_independent hf hi M hM

/-! ## §5 — From an unsupported inquiry to an exact verdict

`Form.ContractChecks.Pd`: a settled closed whole `1` whose parts `5`, `6` are both of unsettled
existence, and a settled point `2`.  The question "does `2` reach itself in one connection?" is
**unsupported** for `ask` and for `askAlts` at every fuel and positive budget. -/

open Form.ContractChecks in
example : Pd.ask [2] [2] 1 = .unsupported msgUnresolved := by decide
open Form.ContractChecks in
example (fuel b : Nat) : Pd.askAlts fuel (b + 1) [2] [2] 1 = .unsupported msgAltUnsup :=
  Pd_unsupported_all fuel b

/-- **The preparation splits the existence disjunction exactly** — part `5` or part `6` realizes
the whole — without recording either as observed: two alternatives, each resolved. -/
example : ContractChecks.Pd.resolveAlts = [ContractChecks.Pd.withChoice [] [5], ContractChecks.Pd.withChoice [] [6]] ∧
    ContractChecks.Pd.resolveAlts.length = 2 ∧ ContractChecks.Pd.resolveAlts.all Pres.resolved = true := by decide

theorem Pd_cover (G : Comp) :
    ContractChecks.Pd.Completes G ↔ ∃ A ∈ ContractChecks.Pd.resolveAlts, A.Completes G :=
  ContractChecks.Pd.resolveAlts_exact (by decide) G

/-- **The transition**: through `askQ` the same inquiry receives its exact verdict — underdetermined, a
successful computation — with no existence evidence supplied. -/
example : ContractChecks.Pd.askQ .tt (.atom (.route [2] [2] 1)) = some (.underdetermined ⟨true, true, false⟩) := by
  decide
theorem Pd_exact : ContractChecks.Pd.askQ .tt (.atom (.route [2] [2] 1)) =
    some (ContractChecks.Pd.qVerdict .tt (.atom (.route [2] [2] 1))) :=
  ContractChecks.Pd.askQ_eq (by decide) (by decide) (by decide)
-- the correlation is kept: one of the parts must exist, neither must
example : ContractChecks.Pd.askQ .tt (.or (.atom (.ex 5)) (.atom (.ex 6))) = some (.determined .yes) ∧
    ContractChecks.Pd.askQ .tt (.atom (.ex 5)) = some (.underdetermined ⟨true, true, false⟩) := by decide

/-- The same inquiry through the joint route (a description naming `2`). -/
def JPd : JInput := { pres := ContractChecks.Pd, nDesc := 1, cands := [[some 2]] }
example : JPd.progress ⟨.tt, .route [0] [0] 1⟩ = .verdict (.underdetermined ⟨true, true, false⟩) := by decide

-- afterwards, evidence is a separate, restricting step (`establish_iff`)
example : (ContractChecks.Pd.establish 5).askQ .tt (.atom (.route [2] [2] 1)) =
    some (.underdetermined ⟨true, true, false⟩) := by decide

/-! ## §6 — One connected path, then changes

The furnace of §3 with the uncertain vent connector, attributed claims, membership, the disputed
requirement, the domain slot and the exact evaluation, in one joint input and one question. -/

/-- The inspector (`0`, strict) reports the vent connector attached to the collar; the homeowner
(`1`) reports it reaches the flue. -/
def JP (p1 : Cascade.Policy) (cands1 : List (Option Nat) := [some 6, some 7]) : JInput :=
  { JF with
    cands := [[some 1], cands1, [some 2]]
    reports := [⟨0, .link 2 1 true⟩, ⟨1, .link 1 2 false⟩, ⟨1, .link 1 0 true⟩]
    policy := [(0, .strict), (1, p1)]
    meanings := [⟨"vents outdoors", .atom (.route [.arg 0] [.ext 4, .ext 5] 2)⟩]
    contracts := [⟨"vents outdoors", .atom (.route [.arg 0] [.ext 4, .ext 5] 2),
      .atom (.route [.arg 0] [.ext 4, .ext 5] 2)⟩] }

/-- **The connected question**: given that the vent connector refers, is the furnace's departure
from "vents to flue" a legitimate one (read with the supplied variation) while its collar vents
outdoors?  Reference (the connector), attribution (the reports), the open structure, membership,
the disputed requirement and the domain slot all enter one question. -/
def qAll : JQ := ⟨.denotes 1, .and (legitJF V 0 "atmospheric" rFlue) (.slot "vents outdoors" [2])⟩

-- the parts, for reading: membership unresolved; the variation table for "vents to flue"
example : (JP .record).memAssess 0 "atmospheric" = .status .unresolved := by decide
example : (JP .record).varExplain V 0 "atmospheric" rFlue [] =
    [(.legitimate, .viable), (.unexcused, .viable), (.misclassified, .viable)] := by decide

/-- **The path, in one call**: well-formedness, supply, adequacy, exact evaluation. -/
theorem connected_path :
    (JP .record).progress qAll = .verdict (.underdetermined ⟨true, true, false⟩) := by decide

/-! ### Changes: what survives, what is rechecked, how the result changes

Every change below is re-run through the whole route; nothing is patched. -/

/-- A nameplate saying the furnace is **not** power-vented, from a third source. -/
def JPn (p2 : Cascade.Policy) : JInput :=
  { JP .record with reports := (JP .record).reports ++ [⟨2, .cls 0 "power-vented" false⟩],
                    policy := (JP .record).policy ++ [(2, p2)] }

def qAllH : JQ := ⟨.denotes 1, .and (legitJF V 0 "atmospheric" rHood) (.slot "vents outdoors" [2])⟩

/-- Another reading of the domain word: "vents outdoors" as reaching the flue or wall vent in one
connection (the contract still fixes two). -/
def mOne : Meaning := ⟨"vents outdoors", .atom (.route [.arg 0] [.ext 4, .ext 5] 1)⟩

-- attribution: a trusted nameplate excludes the only clause, so the answer becomes no;
-- recorded, it changes nothing
theorem change_attribution_trusted : (JPn .strict).progress qAll = .verdict (.determined .no) := by decide
theorem change_attribution_recorded :
    (JPn .record).progress qAll = .verdict (.underdetermined ⟨true, true, false⟩) := by decide
-- reference: narrowing the connector to pipe 6 keeps the verdict; a connector that refers to
-- nothing contradicts the inspector's strict report: no admissible situation
theorem change_reference_narrowed :
    (JP .record [some 6]).progress qAll = .verdict (.underdetermined ⟨true, true, false⟩) := by decide
theorem change_reference_none : (JP .record [none]).progress qAll = .verdict .noAdmissible := by decide
-- interpretation: reading the domain word as "within one connection", against the contract that
-- fixes two, is an unfaithful supply — the route stops before answering
theorem change_interpretation :
    ({ JP .record with meanings := [mOne] } : JInput).progress qAll = .unfaithful ["vents outdoors"] := by
  decide
-- requirement: disputing "hood to collar" instead, no departure is legitimate
theorem change_requirement : (JP .record).progress qAllH = .verdict (.determined .no) := by decide

/-- **The changes, together** (each re-run through the whole route). -/
theorem connected_changes :
    (JPn .strict).progress qAll = .verdict (.determined .no) ∧
    (JPn .record).progress qAll = .verdict (.underdetermined ⟨true, true, false⟩) ∧
    (JP .record [some 6]).progress qAll = .verdict (.underdetermined ⟨true, true, false⟩) ∧
    (JP .record [none]).progress qAll = .verdict .noAdmissible ∧
    ({ JP .record with meanings := [mOne] } : JInput).progress qAll = .unfaithful ["vents outdoors"] ∧
    (JP .record).progress qAllH = .verdict (.determined .no) :=
  ⟨change_attribution_trusted, change_attribution_recorded, change_reference_narrowed,
    change_reference_none, change_interpretation, change_requirement⟩

-- attribution, structurally: trusting the homeowner settles the connector's attachment to the
-- furnace, while membership is rechecked and stays unresolved
example : (JP .strict).jointAsk ⟨.tt, .route [1] [0] 1⟩ = .verdict (.determined .yes) ∧
    (JP .record).jointAsk ⟨.tt, .route [1] [0] 1⟩ = .verdict (.underdetermined ⟨true, true, false⟩) := by
  decide
example : (JP .strict).memAssess 0 "atmospheric" = .status .unresolved := by decide

-- evidence (a restricting step): observing the hood attached to the collar makes the supplied
-- sufficient condition hold — membership becomes established — and the connected verdict survives
example : ({ JP .record with pres := (PF.observePresent (3, 2)).establish 3 } : JInput).memAssess 0
    "atmospheric" = .status .established := by decide
example : ({ JP .record with pres := (PF.observePresent (3, 2)).establish 3 } : JInput).progress qAll =
    .verdict (.underdetermined ⟨true, true, false⟩) := by decide

/-! ## §7 — A second setting: a fixture trap

Sink `1`, trap `2`, vent stack `3`, air admittance valve `4` (existence unsettled), branch drain
`5`.  The sink is observed draining into the trap; the trap is observed not connected to the vent
stack.  Supplied types (assumptions): **vented trap** — necessary: the sink reaches the trap in one
connection; requirement "vented": the trap reaches the vent stack within two.  **AAV-vented** — a
declared specialization; necessary: the AAV exists; sufficient: the trap reaches the AAV in one
connection.  The variation for "vented" (supplied): **replaced**, for an AAV-vented trap, by "the
trap reaches the AAV in one connection"; and **not applicable** where the trap does not reach the
drain in one connection (a dry fixture).  The domain word "drains" is a slot with a contract. -/

def PT : Pres where
  refs := [1, 2, 3, 4, 5]
  parent := []
  openI := []
  closedB := []
  unsettled := [4]
  known := [(1, 2)]
  possible := []
  excluded := [(2, 3)]

def trapTo (x ℓ : Nat) : SF Term := .atom (.route [.bearer] [.ext x] ℓ)
def rVent : RReq := ⟨"vented", [.bearer], [.ext 3], 2⟩
def vt : TypeSpec := ⟨"vented trap", [], [⟨"from sink", [.ext 1], [.bearer], 1⟩], [rVent]⟩
def aav : TypeSpec := ⟨"AAV-vented", [], [], [⟨"to AAV", [.bearer], [.ext 4], 1⟩]⟩
def IT : Interp := ⟨[vt, aav], [], [("AAV-vented", "vented trap", [])]⟩

def JT2 (P : Pres := PT) : JInput :=
  { pres := P, nDesc := 2, cands := [[some 2], [some 1]], interp := IT,
    tdefs := [⟨"AAV-vented", .atom (.ex (.ext 4)), trapTo 4 1⟩],
    typing := [(2, "vented trap", []), (2, "AAV-vented", [])],
    meanings := [⟨"drains", .atom (.route [.arg 0] [.ext 5] 2)⟩],
    contracts := [⟨"drains", .atom (.route [.arg 0] [.ext 5] 2), .atom (.route [.arg 0] [.ext 5] 2)⟩] }

def VT : List Variation :=
  [⟨"vented trap", "vented", [.replacedBy "AAV-vented" (trapTo 4 1), .notApplicable (trapTo 5 1)]⟩]

-- the vent stack is excluded, so every member departs from "vented"; a departure may be
-- legitimate (an AAV, or a dry fixture) or unexcused (a draining trap without an AAV)
example : (JT2).varExplain VT 0 "vented trap" rVent [] =
    [(.legitimate, .viable), (.unexcused, .viable), (.misclassified, .viable)] := by decide

/-- With the AAV observed on the trap, its sufficient condition holds: the trap is AAV-vented, hence
(by the declared generalization) a vented trap; **every departure is legitimate** — no unexcused
departure and no misclassification remains. -/
def PT' : Pres := PT.observePresent (2, 4)
example : (JT2 PT').memAssess 0 "AAV-vented" = .status .established ∧
    (JT2 PT').memAssess 0 "vented trap" = .status .established ∧
    (JT2 PT').varExplain VT 0 "vented trap" rVent [] =
      [(.legitimate, .viable), (.unexcused, .excluded), (.misclassified, .excluded)] := by decide
theorem every_trap_departure_legitimate : ∀ s, (JT2 PT').JAdm s → MemberOf s 0 "vented trap" →
    ¬ (JT2 PT').RoleHolds s 0 "vented trap" (rreqSF rVent) →
      ∃ c ∈ clausesFor VT "vented trap" rVent.label, (JT2 PT').ClauseHolds s 0 "vented trap" c :=
  (JT2 PT').every_departure_legitimate (by decide)
-- without any clause for "vented", no departure is legitimate, the AAV notwithstanding
example : (JT2 PT').varExplain [] 0 "vented trap" rVent [] =
    [(.legitimate, .excluded), (.unexcused, .viable), (.misclassified, .excluded)] := by decide
-- the domain slot "drains", under its exact contract: whether the sink drains is open
example : (JT2).progress ⟨.tt, .slot "drains" [1]⟩ = .verdict (.underdetermined ⟨true, true, false⟩) := by
  decide
-- … and observing the trap's connection to the drain settles it
example : (JT2 (PT.observePresent (2, 5))).progress ⟨.tt, .slot "drains" [1]⟩ =
    .verdict (.determined .yes) := by decide

/-- The reasons misfitting role bindings are reported with. -/
def rOutside : String := "a typing entry binds a slot its type does not have"
def rTwice : String := "a typing entry binds a slot twice"
def rDisagree : String := "two bindings of one bearer disagree on a role the interpretation identifies"

/-! ## §8 — Missing and malformed supplies are named, not answered

Each input below is refused with the missing or malformed item named.  None is read as a
verdict. -/

/-- An unbound role: a clause condition reading a role of the type that the typing entry leaves unbound is a
missing binding, not a failure; a role that is not a slot of the type at all is malformed (it could
never be bound). -/
def JF1 : JInput := { JF with typing := [(1, "atmospheric", [(0, 2)]), (1, "direct-vent", [(0, 2)]),
  (1, "power-vented", [(0, 2)])], tdefs := [tdPv] }
def condUnbound : SF Term := .atom (.route [.role 1] [.ext 4] 1)
def Vbad : List Variation := [⟨"atmospheric", "vents to flue", [.notApplicable condUnbound]⟩]
example : JF1.needs ⟨unexcusedJF Vbad 0 "atmospheric" rFlue, .tt⟩ = [.binding 1 "atmospheric"] := by decide
example : (JF1.varExplain Vbad 0 "atmospheric" rFlue []).take 2 =
    [(.legitimate, .blocked [.binding 1 "atmospheric"]), (.unexcused, .blocked [.binding 1 "atmospheric"])] := by
  decide
-- … and a requirement reading an unbound role likewise blocks instead of reading as failure
example : JF1.jointAsk ⟨.member 0 "atmospheric", .not (.role 0 "atmospheric" (rreqSF rHood))⟩ =
    .blocked [.binding 1 "atmospheric"] := by decide
-- a role that is not a slot of the type is malformed, named
def rUnbound : RReq := ⟨"vents to flue", [.role 9], [.ext 4], 2⟩
example : JF.jointAsk ⟨.member 0 "atmospheric", .not (.role 0 "atmospheric" (rreqSF rUnbound))⟩ =
    .malformed (msgMalformed ["the question reads a role that is not a slot of its type"]) := by decide

/-- A domain slot inside a joint constraint is outside the adequacy analysis. -/
example : ({ JA 1 2 2 with constraints := [.slot "vents outdoors" [0]] } : JInput).adequacy qOut =
    .constraintSlots ["vents outdoors"] := by decide

/-- Undeclared referents and descriptions are malformed, not answered. -/
example : Pl.askQ .tt (.atom (.ex 99)) = none ∧ Pl.askQ .tt (.atom (.route [1] [99] 1)) = none := by decide
example : Jform.jointAsk ⟨.tt, .exists_ 99⟩ = .malformed (msgMalformed ["the question names an undeclared referent"]) ∧
    ({ Jl .strict with reports := [⟨0, .link 7 1 true⟩] } : JInput).jointAsk qReach =
      .malformed (msgMalformed ["a report names an undeclared description"]) := by decide

/-- A requirement the focal type does not have is not disputed. -/
def rForeign : RReq := ⟨"vents to chimney", [.role 0], [.ext 4], 3⟩
example : JF.varExplain V 0 "atmospheric" rForeign [] =
    [(.legitimate, .notDecided (msgMalformed ["the question disputes a requirement its type lacks, or whose label is not unique"]))] := by
  decide

/-- Membership read through a slot meaning needs type content like membership asked directly. -/
def IC : Interp := ⟨[⟨"collar", [], [], []⟩], [], []⟩
def Jm : JInput :=
  { pres := PA, nDesc := 1, cands := [[some 2]], interp := IC,
    meanings := [⟨"is a flue collar", .atom (.mem (.arg 0) "collar")⟩],
    contracts := [⟨"is a flue collar", .atom (.mem (.arg 0) "collar"), .atom (.mem (.arg 0) "collar")⟩] }
example : Jm.progress ⟨.tt, .slot "is a flue collar" [0]⟩ = .obligation [.typeContent 2 "collar"] := by decide

/-! ## §9 — Supply completeness: what the engine reads is supplied and usable

Each input below is refused with the unusable or missing item named.  The guarantees behind them
are `JInput.needs_nil_slot`, `needs_nil_role`, `needs_nil_mem`, `adequacy_supplied` and
`contractNeeds_nil_mem`. -/

/-- A meaning naming an argument position the slot instance lacks is unusable supply, not
`false` — in the question and in a constraint. -/
def mBad : Meaning := ⟨"vents outdoors", .atom (.route [.arg 1] [.ext 4, .ext 5] 2)⟩
def JmBad : JInput := { JA 2 2 2 with meanings := [mBad] }
example : JmBad.jointAsk qOut = .blocked [.meaningAt "vents outdoors" [2]] ∧
    JmBad.adequacy qOut = .blocked [.meaningAt "vents outdoors" [2]] := by decide
example : ({ JmBad with contracts := [], constraints := [.not (.slot "vents outdoors" [0])] } : JInput).jointAsk
    ⟨.tt, .denotes 0⟩ = .blocked [.meaningAt "vents outdoors" [2]] := by decide

/-- A contract that does not instantiate at an instance the question uses is unusable supply,
reported as such rather than as unresolved meaning or a vacuous adequacy. -/
def kBad : Contract := ⟨"vents outdoors", .atom (.route [.arg 1] [.ext 4, .ext 5] 2),
  .atom (.route [.arg 1] [.ext 4, .ext 5] 2)⟩
example : ({ JA 2 2 2 with contracts := [kBad] } : JInput).progress qOut =
    .unusableContract [("vents outdoors", [2])] := by decide

/-- Membership read through a classification report, or through a contract bound, needs type
content like membership asked directly. -/
example : ({ JA 2 2 2 with interp := IC, reports := [⟨0, .cls 0 "collar" true⟩], policy := [(0, .strict)] } :
    JInput).progress qOut = .obligation [.typeContent 2 "collar"] := by decide
def kMem : Contract := ⟨"vents outdoors", .and (.atom (.route [.arg 0] [.ext 4, .ext 5] 2)) (.atom (.mem (.arg 0) "collar")),
  .atom (.route [.arg 0] [.ext 4, .ext 5] 2)⟩
example : ({ JA 2 2 2 with interp := IC, contracts := [kMem] } : JInput).progress qOut =
    .obligation [.typeContent 2 "collar"] := by decide

/-- A typing entry for a type outside the interpretation would read
the type's criteria and requirements as an empty default (conforming vacuously); it is malformed. -/
example : ({ JF with typing := JF.typing ++ [(1, "boiler", [(0, 2)])] } : JInput).jointAsk ⟨.tt, .member 0 "boiler"⟩ =
    .malformed (msgMalformed ["a typing entry names a type outside the interpretation",
      "the question names a type outside the interpretation"]) := by decide

/-! ## §10 — Supply completeness: supplies are attached, unambiguous and used whole

Each input below is refused with the defect named, or answered under the full generalization
closure (`JInput.genStar_iff`). -/

/-- The legitimacy formula carries its own checks onto every route — a foreign requirement or a
replacing type that is not a declared specialization is malformed on the connected path, not only
in the variation table. -/
def Vf : List Variation := [⟨"atmospheric", "vents to chimney", [.replacedBy "power-vented" (collarTo 5 2)]⟩]
def Vdv : List Variation := [⟨"atmospheric", "vents to flue", [.replacedBy "direct-vent" (collarTo 5 1)]⟩]
theorem legit_foreign_requirement_malformed :
    (JP .record).progress ⟨.denotes 1, .and (legitJF Vf 0 "atmospheric" rForeign) (.slot "vents outdoors" [2])⟩ =
      .malformed (msgMalformed ["the question disputes a requirement its type lacks, or whose label is not unique",
        "the question rests on ill-formed variation records"]) := by decide
theorem legit_nonspecialization_variant_malformed :
    (JP .record).progress ⟨.denotes 1, .and (legitJF Vdv 0 "atmospheric" rFlue) (.slot "vents outdoors" [2])⟩ =
      .malformed (msgMalformed ["the question rests on ill-formed variation records"]) := by decide

/-- A variation record attached to no requirement (a misspelt label or type) is not silently
dropped. -/
def Vtypo : List Variation := [⟨"atmospheric", "vents to flue ", [.replacedBy "power-vented" (collarTo 5 2)]⟩]
def VtypoT : List Variation := [⟨"Atmospheric", "vents to flue", [.replacedBy "power-vented" (collarTo 5 2)]⟩]
example : JF.varExplain Vtypo 0 "atmospheric" rFlue [] =
      [(.legitimate, .notDecided (msgMalformed ["the question rests on ill-formed variation records"]))] ∧
    JF.varExplain VtypoT 0 "atmospheric" rFlue [] =
      [(.legitimate, .notDecided (msgMalformed ["the question rests on ill-formed variation records"]))] := by decide
theorem legit_misnamed_record_malformed :
    (JP .record).progress ⟨.denotes 1, .and (legitJF Vtypo 0 "atmospheric" rFlue) (.slot "vents outdoors" [2])⟩ =
      .malformed (msgMalformed ["the question rests on ill-formed variation records"]) := by decide

/-- Supplies are never chosen by list order — duplicate meanings, contracts or type content, and
type content for no interpreted type, are malformed, named. -/
example : ({ JA 2 2 2 with contracts := [kOut 2 2, kOut 1 1] } : JInput).adequacy qOut =
      .malformed (msgMalformed ["two contracts have the same name"]) ∧
    ({ JA 2 2 2 with meanings := [mOut 2, mOut 1] } : JInput).progress qOut =
      .malformed (msgMalformed ["two meanings have the same name"]) := by decide
example : ({ JT .record true Po with tdefs := [⟨"T", .tt, .ff⟩, ⟨"T", .tt, .atom (.route [.bearer] [.ext 2] 1)⟩] } :
      JInput).memAssess 0 "T" = .malformed (msgMalformed ["two type contents name the same type"]) ∧
    ({ JT .record true Po with tdefs := [⟨"T ", .tt, .atom (.route [.bearer] [.ext 2] 1)⟩] } : JInput).memAssess 0 "T" =
      .malformed (msgMalformed ["type content names a type outside the interpretation"]) := by decide

/-- Generalization and exclusion apply along the closure, including through an intermediate
type; that type's content is then needed, and once supplied, membership and exclusion are
inherited. -/
def TA : TypeSpec := ⟨"A", [], [], []⟩
def TB : TypeSpec := ⟨"B", [], [], []⟩
def TC : TypeSpec := ⟨"C", [], [], []⟩
def IG : Interp := ⟨[TA, TB, TC], [], [("A", "B", []), ("B", "C", [])]⟩
def IX : Interp := ⟨[TA, TB, TC], [("B", "C")], [("A", "B", [])]⟩
def JG (I : Interp) (typ : List (Nat × String × List (Nat × Nat)) := [(2, "A", []), (2, "C", [])]) : JInput :=
  { pres := PA, nDesc := 1, cands := [[some 2]], interp := I, typing := typ,
    reports := [⟨0, .cls 0 "A" true⟩], policy := [(0, .strict)] }
example : (JG IG).memAssess 0 "C" = .blocked [.typeContent 2 "B"] ∧
    (JG IX).memAssess 0 "C" = .blocked [.typeContent 2 "B"] := by decide
example : (JG IG [(2, "A", []), (2, "B", []), (2, "C", [])]).memAssess 0 "C" = .status .established ∧
    (JG IX [(2, "A", []), (2, "B", []), (2, "C", [])]).memAssess 0 "C" = .status .refuted := by decide

/-- An empty candidate list supplies no reference at all; it is malformed rather than read as
inconsistent evidence. -/
example : ({ JA 2 2 2 with nDesc := 2, cands := [[some 2], []] } : JInput).progress qOut =
    .malformed (msgMalformed ["a candidate list is empty"]) := by decide

/-- A classification claim about a type outside the interpretation is malformed (its type
content could never be supplied); interpreting the type turns it into an ordinary obligation. -/
def Jg : JInput := { JA 2 2 2 with reports := [⟨0, .cls 0 "chimney" true⟩], policy := [(0, .strict)] }
def ICh : Interp := ⟨[⟨"chimney", [], [], []⟩], [], []⟩
example : Jg.progress qOut = .malformed (msgMalformed ["a classification claim names a type outside the interpretation"]) ∧
    ({ Jg with interp := ICh } : JInput).progress qOut = .obligation [.typeContent 2 "chimney"] := by decide

/-- No type content is defaulted: when nothing is missing every typing entry's content
instantiates (`JInput.needs_nil_typing`); content reading a role the entry leaves unbound is a
missing binding. -/
example : ({ JF1 with tdefs := JF.tdefs } : JInput).needs (memQ 0 "atmospheric") = [.binding 1 "atmospheric"] := by
  decide

/-- Role bindings fit the interpretation — two entries of one bearer must agree along a declared
generalization's slot map, a bound slot must be a slot of the type, at most one entry per bearer
and type, and each slot bound once. -/
theorem misfit_bindings_malformed :
    ({ JF with typing := [(1, "atmospheric", [(0, 2), (1, 3)]), (1, "direct-vent", [(0, 2)]),
        (1, "power-vented", [(0, 3), (1, 2)])] } : JInput).jointAsk (memQ 0 "atmospheric") =
      .malformed (msgMalformed [rDisagree]) ∧
    ({ JF with typing := [(1, "atmospheric", [(0, 2), (1, 3), (9, 4)]), (1, "direct-vent", [(0, 2)]),
        (1, "power-vented", [(0, 2), (1, 3)])] } : JInput).jointAsk (memQ 0 "atmospheric") =
      .malformed (msgMalformed [rOutside]) ∧
    ({ JF with typing := JF.typing ++ [(1, "atmospheric", [(0, 6), (1, 3)])] } : JInput).jointAsk
        (memQ 0 "atmospheric") =
      .malformed (msgMalformed ["a bearer has two typing entries for one type", rDisagree]) ∧
    ({ JF with typing := [(1, "atmospheric", [(0, 2), (0, 6), (1, 3)]), (1, "direct-vent", [(0, 2)]),
        (1, "power-vented", [(0, 2), (1, 3)])] } : JInput).jointAsk (memQ 0 "atmospheric") =
      .malformed (msgMalformed [rTwice, rDisagree]) := by decide

-- the furnace, connected-path, adequacy, trap and unbound-role inputs used above are well formed
example : JF.wf = true ∧ (JP .record).wf = true ∧ (JA 2 2 2).wf = true ∧ JT2.wf = true ∧ JF1.wf = true := by decide

/-! ## §11 — Supply completeness: report treatments, interpretation relations, supertype entries
and slot identification

Related checks appear above: bindings that disagree along a generalization's slot map (§10, role
bindings), content needed for an intermediate supertype (§10, generalization closure), the
variation table naming an unbound role (§8), and a role that is not a slot of its type, in a
question (§8).  Every malformed outcome in §8–§11 names its reasons. -/

/-- Every report has its treatment supplied — a strict report filed under a source with no
policy is not silently recorded, and a rejection of a source with no report is not silently
ignored. -/
def JlSrc5 : JInput := { Jl .strict with reports := [⟨5, .link 0 1 true⟩] }
theorem report_treatment_unsupplied_malformed :
    JlSrc5.jointAsk qReach = .malformed (msgMalformed ["a report's source has no policy and is not rejected"]) ∧
    ({ Jl .strict with rejected := [7] } : JInput).jointAsk qReach =
      .malformed (msgMalformed ["a rejected source has no report"]) := by decide

/-- The interpretation's incompatibilities and generalizations relate two different interpreted
types; a misspelt or reflexive one is malformed rather than silently dropped. -/
def SX : TypeSpec := ⟨"X", [], [], []⟩
def SY : TypeSpec := ⟨"Y", [], [], []⟩
def JC (I : Interp) : JInput :=
  { pres := PA, nDesc := 1, cands := [[some 2]], interp := I, typing := [(2, "X", []), (2, "Y", [])],
    reports := [⟨0, .cls 0 "X" true⟩], policy := [(0, .strict)] }
theorem interp_relation_misnamed_malformed :
    (JC ⟨[SX, SY], [("X", "y")], []⟩).memAssess 0 "Y" =
      .malformed (msgMalformed ["an incompatibility names a type outside the interpretation, or a type with itself"]) ∧
    (JC ⟨[SX, SY], [], [("X", "y", [])]⟩).memAssess 0 "Y" =
      .malformed (msgMalformed ["a generalization names a type outside the interpretation, or a type with itself"]) ∧
    (JC ⟨[SX, SY], [("X", "X")], []⟩).memAssess 0 "X" =
      .malformed (msgMalformed ["an incompatibility names a type outside the interpretation, or a type with itself"]) ∧
    (JC ⟨[SX, SY], [("X", "Y")], []⟩).memAssess 0 "Y" = .status .refuted := by decide

/-- A declared supertype's content applies to a bearer that has no entry for it only once that
entry is supplied — until then its absence is named; with it, trusted evidence contradicting the
supertype's criterion empties the family (it is never `established`). -/
def EA : TypeSpec := ⟨"A", [], [], []⟩
def EB : TypeSpec := ⟨"B", [], [⟨"to 4", [.bearer], [.ext 4], 1⟩], []⟩
def JE (typ : List (Nat × String × List (Nat × Nat))) : JInput :=
  { pres := PA, nDesc := 1, cands := [[some 2]], interp := ⟨[EA, EB], [], [("A", "B", [])]⟩, typing := typ,
    reports := [⟨0, .cls 0 "A" true⟩], policy := [(0, .strict)] }
theorem supertype_entry_needed :
    (JE [(2, "A", [])]).memAssess 0 "A" = .blocked [.typeContent 2 "B"] ∧
    (JE [(2, "A", []), (2, "B", [])]).memAssess 0 "A" = .status .emptyFamily := by decide

/-- The variation table names the missing item row by row. -/
example : JF1.varExplain Vbad 0 "atmospheric" rFlue [] =
    [(.legitimate, .blocked [.binding 1 "atmospheric"]), (.unexcused, .blocked [.binding 1 "atmospheric"]),
     (.misclassified, .viable)] := by decide

/-- A generalization's slot map must send slots of the specialization to slots of the
generalization. -/
example : ({ JF with interp := ⟨[atm, dv, pv], [("atmospheric", "direct-vent")],
    [("power-vented", "atmospheric", [(7, 8)])]⟩ } : JInput).jointAsk (memQ 0 "atmospheric") =
    .malformed (msgMalformed ["a generalization's slot map does not fit the slots of its types"]) := by decide

/-- Bindings of one bearer must agree on every pair of slots identified by the slot
maps that apply to it (out of its typed types and their supertypes), through any chain of them —
across a missing intermediate type the disagreement is malformed at once (not an obligation that no
entry could meet); a slot left unbound beside an identified bound slot is a named obligation (not
malformed), and meeting it reaches the verdict. -/
def P4 : Pres where
  refs := [1, 2, 3, 4]
  parent := []
  openI := []
  closedB := []
  unsettled := []
  known := []
  possible := [(1, 2), (1, 3), (1, 4), (2, 1), (2, 4), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3)]
  excluded := [(2, 3)]
def KA : TypeSpec := ⟨"A", [0], [], []⟩
def KB : TypeSpec := ⟨"B", [0], [⟨"b", [.role 0], [.ext 3], 1⟩], []⟩
def KC : TypeSpec := ⟨"C", [0], [], []⟩
def JK (ta tb : List (Nat × Nat)) : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]], interp := ⟨[KA, KB], [], [("A", "B", [(0, 0)])]⟩,
    typing := [(4, "A", ta), (4, "B", tb)], reports := [⟨0, .cls 0 "A" true⟩], policy := [(0, .strict)] }
theorem identified_slot_binding :
    (JK [] []).memAssess 0 "A" = .blocked [.binding 4 "B"] ∧
    (JK [] [(0, 1)]).memAssess 0 "A" = .blocked [.slotBinding 4 "A" 0 1] ∧
    (JK [(0, 1)] [(0, 1)]).memAssess 0 "A" = .status .established ∧
    (JK [(0, 2)] [(0, 2)]).memAssess 0 "A" = .status .emptyFamily ∧
    (JK [(0, 1)] [(0, 2)]).memAssess 0 "A" = .malformed (msgMalformed [rDisagree]) := by decide
def JK2 (typ : List (Nat × String × List (Nat × Nat))) : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]],
    interp := ⟨[KA, ⟨"B", [0], [], []⟩, KC], [], [("A", "B", [(0, 0)]), ("B", "C", [(0, 0)])]⟩, typing := typ }
theorem chain_identified_bindings :
    (JK2 [(4, "A", [(0, 1)]), (4, "C", [(0, 2)])]).memAssess 0 "A" = .malformed (msgMalformed [rDisagree]) ∧
    (JK2 [(4, "A", [(0, 1)]), (4, "C", [(0, 1)])]).memAssess 0 "A" = .blocked [.typeContent 4 "B"] ∧
    (JK2 [(4, "A", [(0, 1)]), (4, "B", [(0, 1)]), (4, "C", [(0, 1)])]).memAssess 0 "A" = .status .unresolved := by
  decide

/-- The obligations of a generalization chain are named at once. -/
example : (JK2 []).memAssess 0 "A" = .blocked [.typeContent 4 "A", .typeContent 4 "B", .typeContent 4 "C"] := by
  decide

/-- The furnace: a power-vented entry binding only the slot its own content reads is not malformed;
the slot the interpretation identifies with the atmospheric entry's bound slot is named. -/
example : ({ JF with typing := [(1, "atmospheric", [(0, 2), (1, 3)]), (1, "direct-vent", [(0, 2)]),
    (1, "power-vented", [(0, 2)])] } : JInput).memAssess 0 "atmospheric" = .blocked [.slotBinding 1 "power-vented" 1 3] := by
  decide

/-- A rejected source whose only report is a nameplate leaves a well-formed raw family, and the
raw family is open where the trusted nameplate establishes membership. -/
def JTr : JInput := { JT .strict true with reports := [⟨0, .cls 0 "T" true⟩, ⟨1, .cls 0 "T" false⟩], rejected := [1] }
theorem rejected_nameplate_raw_family :
    JTr.wf = true ∧ JTr.rawOf.wf = true ∧ JTr.memAssess 0 "T" = .status .established ∧
    JTr.rawOf.memAssess 0 "T" = .status .unresolved := by decide

/-- The variation table names a declaration failure and a record failure together. -/
example : ({ JF with typing := JF.typing ++ [(1, "atmospheric", [(0, 2), (1, 3)])] } : JInput).varExplain
    [⟨"atmospheric", "vents to flue ", []⟩] 0 "atmospheric" rFlue [] =
    [(.legitimate, .notDecided (msgMalformed ["a bearer has two typing entries for one type",
      "the question rests on ill-formed variation records"]))] := by decide

/-- An interpreted type's criteria, or type content, reading a role that is not a slot
of the type is malformed, named. -/
def KR : TypeSpec := ⟨"R", [0], [⟨"r", [.role 1], [.ext 3], 1⟩], []⟩
def JR : JInput := { pres := P4, nDesc := 1, cands := [[some 4]], interp := ⟨[KR], [], []⟩, typing := [(4, "R", [(0, 1)])] }
def JR2 : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]], interp := ⟨[KA], [], []⟩, typing := [(4, "A", [(0, 1)])],
    tdefs := [⟨"A", .atom (.route [.role 2] [.ext 3] 1), .ff⟩] }
example : JR.memAssess 0 "R" =
      .malformed (msgMalformed ["an interpreted type's criteria or requirements read a role that is not one of its slots"]) ∧
    JR2.memAssess 0 "A" = .malformed (msgMalformed ["type content reads a role that is not a slot of its type"]) := by
  decide

/-- A deliberately strict check: an interpreted type naming an undeclared referent makes the input
malformed even when unused — interpretations are presentation-relative. -/
def JU : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]], interp := ⟨[KA, ⟨"U", [], [⟨"u", [.bearer], [.ext 99], 1⟩], []⟩], [], []⟩,
    typing := [(4, "A", [])] }
example : JU.memAssess 0 "A" = .malformed (msgMalformed ["supplied content names an undeclared referent"]) := by decide

/-! ### Slot identification for a bearer

Slots are identified for a bearer only through the slot maps out of its own types and their
declared supertypes — a common *subtype* the bearer is not typed as relates nothing.  The
identification is computed by absorbing edges, not by a path search, and is proved exact
(`JInput.sameSlot_iff`); a library with many unused specializations is decided at once (the last
example below).  A slot obligation names the one referent it may be bound to.  A well-formed
input has a well-formed raw family (`JInput.wf_rawOf`). -/

/-- A two-pipe furnace typed `vented` (vent pipe 2) and `sealed-combustion` (intake pipe 3);
the library also declares `concentric`, one pipe serving as both, which the furnace is not typed
as.  The two slots are not identified, and the truthful bindings are well formed. -/
def KV : TypeSpec := ⟨"vented", [0], [], []⟩
def KS : TypeSpec := ⟨"sealed-combustion", [0], [], []⟩
def KCo : TypeSpec := ⟨"concentric", [0], [], []⟩
def JPipes (gens : List (String × String × List (Nat × Nat))) : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]], interp := ⟨[KV, KS, KCo], [], gens⟩,
    typing := [(4, "vented", [(0, 2)]), (4, "sealed-combustion", [(0, 3)])] }
def gensCo : List (String × String × List (Nat × Nat)) :=
  [("concentric", "vented", [(0, 0)]), ("concentric", "sealed-combustion", [(0, 0)])]
theorem common_subtype_identifies_nothing :
    (JPipes gensCo).wf = true ∧ (JPipes gensCo).memAssess 0 "vented" = .status .unresolved := by decide

/-- Asked whether the two-pipe furnace is concentric, no entry for `concentric`
could agree with its bindings (one pipe would be both its vent and its intake); the impossibility is
named, not posed as an obligation that no entry could meet, and not answered. -/
theorem incoherent_entry_named :
    (JPipes gensCo).memAssess 0 "concentric" = .blocked [.noCoherentEntry 4 "concentric"] := by decide

/-- The same reading through a contract bound is named the same way. -/
def mCo : Meaning := ⟨"vents outdoors", .atom (.route [.arg 0] [.ext 3] 1)⟩
def kCo : Contract := ⟨"vents outdoors", .and (.atom (.route [.arg 0] [.ext 3] 1)) (.atom (.mem (.arg 0) "concentric")),
  .atom (.route [.arg 0] [.ext 3] 1)⟩
example : ({ JPipes gensCo with meanings := [mCo], contracts := [kCo] } : JInput).progress
    ⟨.tt, .slot "vents outdoors" [0]⟩ = .obligation [.noCoherentEntry 4 "concentric"] := by decide

/-- Two sibling types under a common supertype (`A ⊑ B`, `C ⊑ B`, slot 0 to slot
0) whose entries bind the shared role differently.  Identification is a well-formedness condition
over all the bearer's typed types, so the input is malformed, named — no verdict is computed from the
contradicting bindings. -/
def JSib : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]],
    interp := ⟨[KA, ⟨"B", [0], [], []⟩, KC], [], [("A", "B", [(0, 0)]), ("C", "B", [(0, 0)])]⟩,
    typing := [(4, "A", [(0, 1)]), (4, "B", []), (4, "C", [(0, 2)])] }
theorem sibling_bindings_malformed :
    JSib.jointAsk ⟨.tt, .and (.member 0 "A") (.member 0 "C")⟩ = .malformed (msgMalformed [rDisagree]) := by decide

/-- A base type with two slots and eight unused specializations, each identifying both slots;
one bearer typed as the base binds its two slots differently.  Well formed, decided at once. -/
def KBase : TypeSpec := ⟨"base", [0, 1], [], []⟩
def specs8 : List TypeSpec := (List.range 8).map (fun k => ⟨"sub" ++ toString k, [0, 1], [], []⟩)
def JWide : JInput :=
  { pres := P4, nDesc := 1, cands := [[some 4]],
    interp := ⟨KBase :: specs8, [], (List.range 8).map (fun k => ("sub" ++ toString k, "base", [(0, 0), (1, 1)]))⟩,
    typing := [(4, "base", [(0, 1), (1, 2)])] }
def JWide2 : JInput :=
  { JWide with typing := (4, "base", [(0, 1), (1, 2)]) :: (List.range 8).map (fun k => (4, "sub" ++ toString k, [(0, 1), (1, 2)])) }
example : JWide.wf = true ∧ JWide.memAssess 0 "base" = .status .unresolved ∧
    JWide2.wf = true ∧ JWide2.memAssess 0 "sub3" = .status .unresolved := by decide

end Form.JointDemo

namespace Form
namespace Joint

/-! ## The core testimony example, recovered -/

/-- One settled point `0`, the candidate bearer of the core example. -/
def Ptriv : Pres := ⟨[0], [], [], [], [], [], [], []⟩

theorem Ptriv_realizable (p : Cascade.Policy) : Realizable (Cascade.Examples.Inference.Itest p) Ptriv := by
  refine ⟨by decide, by decide, fun d b hb => ?_⟩
  unfold Cascade.Input.candOf at hb
  by_cases hd : d < (Cascade.Examples.Inference.Itest p).nDesc
  · rw [ite_eq_left hd] at hb
    have : d = 0 := by simp [Cascade.Examples.Inference.Itest] at hd; omega
    subst this
    simp [Cascade.Examples.Inference.Itest] at hb; subst hb; decide
  · rw [ite_eq_right hd] at hb; simp at hb

def qT' : JQ := ⟨.denotes 0, .attrIs 0 0 true⟩

/-- **Recovered**: reference + testimony under `record`, `ifDenotes` and `strict` — the joint
procedure, the joint semantics, the core semantics and `Cascade.Reference.run` agree. -/
theorem testimony_recovered (p : Cascade.Policy) :
    (ofCore (Cascade.Examples.Inference.Itest p) Ptriv).jVerdict qT' =
      Cascade.semanticAnswer (Cascade.Examples.Inference.Itest p) Cascade.Examples.Inference.qT ∧
    Cascade.Reference.run (Cascade.Examples.Inference.Itest p) (.polar Cascade.Examples.Inference.qT) none =
      .verdict ((ofCore (Cascade.Examples.Inference.Itest p) Ptriv).jVerdict qT') :=
  ⟨core_bridge _ _ (Ptriv_realizable p) rfl _ _ rfl rfl,
   core_bridge_run _ _ (Ptriv_realizable p) rfl _ _ rfl rfl (by cases p <;> decide) (by cases p <;> decide)⟩

example : (ofCore (Cascade.Examples.Inference.Itest .record) Ptriv).jointAsk qT' = .verdict (.underdetermined ⟨true, true, true⟩) ∧
    (ofCore (Cascade.Examples.Inference.Itest .ifDenotes) Ptriv).jointAsk qT' = .verdict (.underdetermined ⟨true, false, true⟩) ∧
    (ofCore (Cascade.Examples.Inference.Itest .strict) Ptriv).jointAsk qT' = .verdict (.determined .yes) := by decide

end Joint
end Form
