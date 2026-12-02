import Cascade.Public

/-!
# `cascade-docs` — the generated routing and coverage tables

`cascade-docs SECTION` prints one Markdown table computed from the live registries and the
coverage account (`Cascade.Answer.Coverage`, `Cascade.Answer.Inventory`).  `tools/gen_docs.py`
writes these tables into `GENERATED/` and into the technical reference between `BEGIN GENERATED` /
`END GENERATED` markers; `tools/check_docs.py` fails if a checked-in table differs from the output.
-/

namespace Cascade.Answer
open Cascade

def PolarShape.label : PolarShape → String
  | .single => "one description" | .fragment => "mention fragment" | .withLaw => "with a law call"
  | .withExists => "with exists_" | .quantUnaryTop => "some/every, unary"
  | .quantUnaryQualified => "some/every, qualified" | .quantOther => "other quantified"

def QClass.label : QClass → String
  | .polarInvalid => "polar: refused by validation"
  | .polar f s => s!"polar, {if f then "free" else "coupled"} family: {s.label}"
  | .whichInvalid => "which: refused by validation"
  | .which f u => s!"which, {if f then "free" else "coupled"} family, {if u then "unary reference body" else "other body"}"
  | .requestInvalid => "request: refused by validation"
  | .request d => s!"request: {if d then "direct shape" else "other shape"}"
  | .standinsInvalid => "stand-ins, named endpoints: refused by validation (anonymous slot named, world input malformed or out of scope)"
  | .standins s => s!"stand-ins, named endpoints: {if s then "endpoints known present, ungated" else "endpoint of unsettled existence, or gated edges"}"
  | .standinCandidatesInvalid => "stand-ins, candidate endpoints: refused by validation (anonymous slot named, world input malformed or out of scope)"
  | .standinCandidates => "stand-ins, candidate endpoints"
  | .orgsInvalid => "listed organizations: refused by validation"
  | .orgs => "listed organizations"
  | .presentationInvalid => "presentation: refused by validation"
  | .presentation => "presentation, Boolean"
  | .jointInvalid => "joint: refused by validation"
  | .joint s => s!"joint: {if s then "slot-free constraints" else "constraints with domain slots"}"
  | .relationalInvalid => "relational: refused by validation"
  | .relational .listed => "relational, listed family"
  | .relational .extremal => "relational, interval supply, polarity-consistent, no constraints"
  | .relational .general => "relational, interval supply"

def Setting.label : Setting → String
  | .polar => "polar" | .which => "which" | .request => "request" | .standins => "stand-ins, named endpoints"
  | .standinCandidates => "stand-ins, candidate endpoints"
  | .orgs => "listed organizations" | .presentation => "presentation" | .joint => "joint"
  | .relational => "relational structures"

def GapKind.label : GapKind → String
  | .missingRoute => "missing route" | .unfinished => "unfinished mathematics" | .outOfScope => "out of scope"

def code (s : String) : String := "`" ++ s ++ "`"
def row (cells : List String) : String := "| " ++ " | ".intercalate cells ++ " |"
def header (cells : List String) : String :=
  row cells ++ "\n" ++ row (cells.map fun _ => "---")

def names (ns : List Lean.Name) : String := ", ".intercalate (ns.map fun n => code n.toString)

def idsOf (p : AskPolicy) (s : Setting) : List RouteId :=
  let R := Registries.ofPolicy p
  match s with
  | .polar => R.polar.map (·.id) | .which => R.which.map (·.id) | .request => R.request.map (·.id)
  | .standins => (R.standins 0).map (·.id) | .standinCandidates => (R.standinCandidates 0).map (·.id)
  | .orgs => R.orgs.map (·.id)
  | .presentation => R.presentation.map (·.id) | .joint => R.joint.map (·.id)
  | .relational => R.relational.map (·.id)

def registriesTable : String :=
  header ["setting", "default (`Cascade.ask`)", "strict (`AskPolicy.strict`)", "expert (`Registries.withSeparated`)"] ++ "\n" ++
  "\n".intercalate (Setting.all.map fun s =>
    let expert : List RouteId := match s with
      | .polar => (Registries.withSeparated AskPolicy.default).polar.map (fun r => r.id)
      | _ => idsOf AskPolicy.default s
    row [s.label, " → ".intercalate ((idsOf AskPolicy.default s).map (fun r => code r.label)),
      " → ".intercalate ((idsOf AskPolicy.strict s).map (fun r => code r.label)),
      " → ".intercalate (expert.map (fun r => code r.label))])

def routesTable : String :=
  header ["route", "question", "class test", "procedure", "agreement", "declines"] ++ "\n" ++
  "\n".intercalate (RouteId.all.map fun r =>
    let i := r.info
    row [code r.label, i.question, i.classTest, i.procedure, code i.agreement.toString, i.declines])

def claimCells (c : QClass) : List String :=
  match coverage c with
  | .full r _ => ["**full**", code r.label, "—"]
  | .conditional r _ g => ["conditional", code r.label, s!"{code g.label} ({g.kind.label})"]
  | .gap g => ["gap", "—", s!"{code g.label} ({g.kind.label})"]

def coverageTable : String :=
  header ["class", "status", "question-directed route", "gap", "reference fallback (not coverage)"] ++ "\n" ++
  "\n".intercalate (QClass.all.map fun c =>
    row ([c.label] ++ claimCells c ++ [match fallbackFor c with | some r => code r.label | none => "—"]))

def countsLine : String :=
  let valid := QClass.all.filter (fun c => !isInvalidClass c)
  let full := QClass.all.filter (fun c => isFullB (coverage c))
  let cond := QClass.all.filter (fun c => isConditionalB (coverage c))
  s!"{QClass.all.length} classes, of which {QClass.all.length - valid.length} are validation refusals; of the {valid.length} classes of questions, {full.length} are fully covered by question-directed routes, {cond.length} conditionally, and {valid.length - full.length - cond.length} are named gaps (`Cascade.Answer.coverage_counts`)."

def gapsTable : String :=
  header ["gap", "kind", "why", "rests on"] ++ "\n" ++
  "\n".intercalate (Gap.all.map fun g => row [code g.label, g.kind.label, g.why, names g.leads])

def ProcRole.label : ProcRole → String
  | .route r => s!"route {code r.label}" | .stage => "stage of a route" | .unwired => "not a setting"
  | .inquiry => "inquiry" | .reference => "reference evaluator"

def proceduresTable : String :=
  header ["procedure", "role", "note"] ++ "\n" ++
  "\n".intercalate (procedures.map fun p => row [code p.decl.toString, p.role.label, p.note])

def Reserved.label : Reserved → String
  | .descriptionCount => "how many declared descriptions satisfy φ?"
  | .distinctBearerCount => "how many distinct bearers …?"
  | .unreferredBearers => "questions about bearers no description refers to"

def reservedTable : String :=
  header ["question", "status", "rests on"] ++ "\n" ++
  "\n".intercalate (Reserved.all.map fun r => row [r.label, r.status, names r.leads])

def policyLine : String :=
  let p := AskPolicy.default
  s!"`AskPolicy.default`: state allowance {p.states} frontier states per search, counted-work allowance {p.work} for each of the direct request route, the two searches of the polar relevance closure (together) and the polar reference search, at most {p.alternatives} stand-in alternatives, at most {p.openTuples} open tuples for relational enumeration, reference fallbacks {if p.fallback then "registered" else "not registered"}.  `AskPolicy.strict`: the same allowances, no reference fallback.  A state allowance bounds the frontier states one frontier search holds after one variable step; the counted-work allowance bounds the counted operations of the searches it is given to, separately per route.  Neither bounds validation, grounding and ordering, the step that first exceeds it, the searches of other routes, the total over the routes one question tries, or machine time.  The routes `presentation/boolean`, `joint/progress`, `joint/completion-relative`, `relational/listed` and `relational/extremal` take no allowance."

def sectionText (s : String) : Option String :=
  match s with
  | "registries" => some registriesTable
  | "routes" => some routesTable
  | "coverage" => some (coverageTable ++ "\n\n" ++ countsLine)
  | "gaps" => some gapsTable
  | "procedures" => some proceduresTable
  | "reserved" => some reservedTable
  | "policy" => some policyLine
  | _ => none

end Cascade.Answer

open Cascade.Answer in
def main (args : List String) : IO UInt32 := do
  match args with
  | [s] => match sectionText s with
    | some t => IO.println t; return 0
    | none => IO.eprintln s!"unknown section {s}"; return 1
  | _ => IO.eprintln "usage: cascade-docs registries|routes|coverage|gaps|procedures|reserved|policy"; return 1
