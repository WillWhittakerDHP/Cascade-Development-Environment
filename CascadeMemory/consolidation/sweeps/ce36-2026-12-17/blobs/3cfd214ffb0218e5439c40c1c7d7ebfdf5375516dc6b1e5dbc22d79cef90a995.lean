import Audit
import Cascade.Abstraction
import Cascade.Agreement
import Cascade.Alternatives
import Cascade.Answer.Contract
import Cascade.Answer.Coverage
import Cascade.Answer.Examples
import Cascade.Answer.Field
import Cascade.Answer.Inventory
import Cascade.Answer.Joint
import Cascade.Answer.LeafClaim
import Cascade.Answer.Order
import Cascade.Answer.Organizations
import Cascade.Answer.Polar
import Cascade.Answer.PolarScope
import Cascade.Answer.Presentation
import Cascade.Answer.Readings
import Cascade.Answer.Relational
import Cascade.Answer.RelationalImplication
import Cascade.Answer.RelationalQuestion
import Cascade.Answer.RelationalScope
import Cascade.Answer.Request
import Cascade.Answer.Scope
import Cascade.Answer.Search
import Cascade.Answer.Setting
import Cascade.Answer.Split
import Cascade.Answer.StandinCandidates
import Cascade.Answer.Standins
import Cascade.Answer.Supplied
import Cascade.Answer.SuppliedScope
import Cascade.Answer.Tree
import Cascade.Answer.Unary
import Cascade.Answer.View
import Cascade.Answer.Which
import Cascade.Approximation
import Cascade.Ask
import Cascade.AskScoped
import Cascade.Assembly
import Cascade.Assembly.JoinTree
import Cascade.Bracket
import Cascade.Chain
import Cascade.Checked
import Cascade.Correspondence.Harel
import Cascade.Correspondence.Incomplete
import Cascade.Correspondence.Partition
import Cascade.Cost
import Cascade.Decomposition
import Cascade.DescriptionCount
import Cascade.DescriptionCount.Examples
import Cascade.EndToEndCost
import Cascade.Exact
import Cascade.Examples.Alternatives
import Cascade.Examples.Inference
import Cascade.Examples.Listed
import Cascade.Examples.Organization
import Cascade.Examples.Standin
import Cascade.Examples.StandinCandidates
import Cascade.Examples.Supplied
import Cascade.Examples.SuppliedLanding
import Cascade.Examples.SuppliedOrganization
import Cascade.Examples.SuppliedRoute
import Cascade.Excursion
import Cascade.Excursion.Seal
import Cascade.Extension
import Cascade.Family
import Cascade.Family.Fitting
import Cascade.Family.Hull
import Cascade.FinHigraph
import Cascade.FinHigraph.Meaning
import Cascade.FinHigraph.Separations
import Cascade.Frontier
import Cascade.Ground
import Cascade.Inquire
import Cascade.Invariance
import Cascade.Json
import Cascade.Language.Basic
import Cascade.Language.Canonical
import Cascade.Language.Examples
import Cascade.Language.Explain
import Cascade.Language.Horn
import Cascade.Language.Identifications
import Cascade.Language.Implication
import Cascade.Language.ImplicationExamples
import Cascade.Language.ImplicationTable
import Cascade.Language.LeafClaims
import Cascade.Language.Locality
import Cascade.Language.Polarity
import Cascade.Language.Preservation
import Cascade.Language.Reference
import Cascade.Language.Routes
import Cascade.Language.Sandwich
import Cascade.Language.Table
import Cascade.Listed
import Cascade.Listed.Extension
import Cascade.Observation
import Cascade.Org
import Cascade.Pipeline
import Cascade.PriorArt.Harel
import Cascade.PriorArt.Incomplete
import Cascade.PriorArt.Partition
import Cascade.Reference
import Cascade.Reference.Compile
import Cascade.Reference.Consequences
import Cascade.Reference.Evaluator
import Cascade.Reference.Ground
import Cascade.Reference.Locality
import Cascade.Reference.Search
import Cascade.Reference.Supplier
import Cascade.Reference.Varying
import Cascade.Reference.VaryingEvaluator
import Cascade.Relational
import Cascade.Relations
import Cascade.Reorganization
import Cascade.Reversal
import Cascade.Semantics
import Cascade.Standin
import Cascade.Standin.Abstraction
import Cascade.Standin.Candidates
import Cascade.Standin.Handoff
import Cascade.Standin.HandoffExec
import Cascade.Standin.Presence
import Cascade.Standin.Refine
import Cascade.Standin.Summary
import Cascade.Substitution
import Cascade.Sufficiency
import Cascade.Supply
import Cascade.Support
import Cascade.Syntax
import Cascade.Syntax.Core
import Cascade.TreeFamily
import Cascade.Verdict
import Combined.Admission
import Combined.CostAudit
import Combined.CostP
import Combined.Counted
import Combined.Fitting
import Combined.Op
import Combined.OrgCheck
import Combined.Provenance
import Combined.Public
import Combined.PublicClass
import Combined.Question
import Combined.Reach
import Combined.Request
import Combined.Semantics
import Combined.Summary
import Form.Adequacy
import Form.Assemble
import Form.Check
import Form.ContractChecks
import Form.Demo
import Form.Distance
import Form.Generated
import Form.Glue
import Form.GlueDemo
import Form.Graph
import Form.Identity
import Form.Joint
import Form.JointBridge
import Form.JointDemo
import Form.JointLimits
import Form.JointMembership
import Form.JointPotential
import Form.JointPotentialDemo
import Form.JointSlots
import Form.JointSlotsDemo
import Form.LeafClaim
import Form.LeafClaimCases
import Form.LeafClaimJoint
import Form.LeafClaimJointCases
import Form.LeafClaimUniversal
import Form.LeafClaimWitness
import Form.LicensingCases
import Form.Member
import Form.OpenGlue
import Form.OpenGlue.Excursion
import Form.OpenGlue.Extremal
import Form.OpenGlue.Local
import Form.OpenGlue.LocalCases
import Form.Ops.Alternatives
import Form.Ops.Attach
import Form.Ops.AttachSource
import Form.Ops.Basic
import Form.Ops.Checks
import Form.Ops.Decompose
import Form.Ops.Frame
import Form.Ops.Individuate
import Form.Ops.Revise
import Form.Oracle
import Form.Pres
import Form.Progress
import Form.Public
import Form.StandinBridge
import Form.Typed
import Form.TypedChecks
import Form.TypedDemo
import Form.Types
import Form.Variant
import Form.Witness
import Inquiry.Apparent
import Inquiry.Basic
import Inquiry.Closure
import Inquiry.Countermodels
import Inquiry.Evidence
import Inquiry.Inspect
import Inquiry.Issue
import Inquiry.Locality
import Inquiry.Mention
import Inquiry.Resolution
import Inquiry.Revision
import Inquiry.Schema
import Inquiry.Supply
import Inquiry.Which
import Ops.Bitmap
import Ops.Catalogue
import Ops.Certified
import Ops.Class
import Ops.Costed
import Ops.Counted
import Ops.Direct
import Ops.Gates
import Ops.Link
import Ops.Region
import Ops.Select
import Organization.Atoms
import Organization.CellGen
import Organization.CellIso
import Organization.CellScope
import Organization.Correspondence
import Organization.Grain
import Organization.Incidence
import Organization.Indispensable
import Organization.Integrated
import Organization.IntegratedLaws
import Organization.Language.Connections
import Organization.Language.Incidence
import Organization.Language.Occurrence
import Organization.Language.RivalTranslation
import Organization.Laws
import Organization.Lift
import Organization.Occurrence
import Organization.PerspectiveCells
import Organization.Perspectives
import Organization.ProductMeaning
import Organization.Redescription
import Organization.Redescription.Joint
import Organization.Redescription.WithoutSection
import Organization.Rival
import Organization.Supplier
import Prep.CatalogueRevision
import Prep.DescentOrder
import Prep.Examples
import Prep.Joint
import Prep.Ops
import Prep.Prepare
import Prep.Request
import Prep.Supply
import Prep.Validate
import Reduce.Context
import Reduce.Improve
import Reduce.Plan
import Reduce.Prepare
import Reduce.Request
import Reduce.Settlement
import Reduce.Walk
import Lean
/-! CE-16 Tier 2: bounded unfolding of Cascade-owned definitions in theorem statements.
Unfolds non-recursive, non-instance, non-projection, non-irreducible definitions whose root namespace
is Cascade-owned, one level per round, up to `depth` rounds; stops at Mathlib/core constants. -/
open Lean Meta

namespace CE16

def ownedRoots : List String :=
  ["Audit", "Cascade", "Combined", "Form", "Inquiry", "Ops", "Organization", "Prep", "Reduce", "CascadeResearch"]

def owned (n : Name) : Bool := ownedRoots.contains n.getRoot.toString

def unfoldable (c : Name) : MetaM Bool := do
  if !owned c then return false
  let env ← getEnv
  let some (.defnInfo info) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← isProjectionFn c) then return false
  if (← getReducibilityStatus c) == .irreducible then return false
  if info.value.find? (fun e => match e with
      | .const n _ => n == c || n == ``WellFounded.fix
          || (n.toString.endsWith ".brecOn") || n.toString.endsWith "._unary"
      | _ => false) |>.isSome then return false
  if c.isInternal then return false
  return true

/-- One round: unfold every unfoldable head constant once (not re-visiting the result). -/
def round (e : Expr) : MetaM (Expr × Nat) := do
  let cnt ← IO.mkRef 0
  let e' ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c _ =>
      if ← unfoldable c then
        match ← (try deltaExpand? x catch _ => pure none) with
        | some y => cnt.modify (· + 1); return .done y.headBeta
        | none => return .continue
      else return .continue
    | _ => return .continue)
  return (e', ← cnt.get)
where
  deltaExpand? (x : Expr) : MetaM (Option Expr) := do
    let .const c us := x.getAppFn | return none
    let some info := (← getEnv).find? c | return none
    let some v := info.value? | return none
    return some ((v.instantiateLevelParams info.levelParams us).beta x.getAppArgs)

def unfoldN (e : Expr) (depth : Nat) : MetaM (Expr × Nat × Nat) := do
  let mut e := e; let mut total := 0; let mut used := 0
  for _ in [0:depth] do
    let (e', n) ← round e
    if n == 0 then break
    e := e'; total := total + n; used := used + 1
  return (e, total, used)

def jsonStr (s : String) : String := Json.compress (Json.str s)

/-- Write one JSON line per owned theorem of the given modules (or all owned) to `out`. -/
def extract (out : System.FilePath) (depth : Nat) (onlyNames : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let h ← IO.FS.Handle.mk out .write
  let t0 ← IO.monoMsNow
  let mut n := 0; let mut changed := 0; let mut failed := 0
  let cands : List (Name × ConstantInfo) ← if onlyNames.isEmpty then pure env.constants.toList
    else pure (onlyNames.filterMap fun c => (env.find? c).map (c, ·))
  for (c, ci) in cands do
    let .thmInfo info := ci | continue
    if !owned c || c.isInternal then continue
    if !onlyNames.isEmpty && !onlyNames.contains c then continue
    n := n + 1
    let r : Except String (Nat × String) ← tryCatchRuntimeEx (do
        let (e, k, used) ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 400000 * 1000 }) <|
          withCurrHeartbeats (unfoldN info.type depth)
        let fmt ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.deepTerms true) (ppExpr e)
        let mod := match env.getModuleIdxFor? c with
          | some i => env.header.moduleNames[i.toNat]!.toString | none => "(this file)"
        pure (.ok (k, s!"\{\"name\":{jsonStr c.toString},\"module\":{jsonStr mod},\"unfolds\":{k},\"rounds\":{used},\"type\":{jsonStr ((toString fmt).replace "\n" " ")}}")))
      (fun ex => do pure (.error (← ex.toMessageData.toString)))
    match r with
    | .ok (k, line) => if k > 0 then changed := changed + 1
                        h.putStrLn line
    | .error msg => failed := failed + 1
                    h.putStrLn s!"\{\"name\":{jsonStr c.toString},\"error\":{jsonStr msg}}"
  h.flush
  let t1 ← IO.monoMsNow
  let st ← IO.FS.readFile "/proc/self/status"
  let hwm := (st.splitOn "\n").filter (·.startsWith "VmHWM") |>.headD "VmHWM: ?"
  IO.println s!"theorems {n} changed {changed} failed {failed} ms {t1 - t0} {hwm}"

end CE16

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  CE16.extract "/work/scratch/t2_all_d2b.jsonl" 2
