import Cascade.Public

/-!
# `cascade-docs` — the generated routing and coverage tables

`cascade-docs SECTION` prints one Markdown table computed from the settings of `Cascade.ask`
(`Cascade.AskSetting.all`): their registries under the named policies, the `info` of their routes, their
accounts (`Cascade.Answer.Coverage`), and the procedures and reserved topics (`Cascade.Answer.Inventory`).  `tools/gen_docs.py`
writes these tables into `GENERATED/` and into the technical reference between `BEGIN GENERATED` /
`END GENERATED` markers; `tools/check_docs.py` fails if a checked-in table differs from the output.
-/

namespace Cascade.Answer
open Cascade

def GapKind.label : GapKind → String
  | .missingRoute => "missing route" | .unfinished => "unfinished mathematics" | .outOfScope => "out of scope"

def code (s : String) : String := "`" ++ s ++ "`"
def row (cells : List String) : String := "| " ++ " | ".intercalate cells ++ " |"
def header (cells : List String) : String :=
  row cells ++ "\n" ++ row (cells.map fun _ => "---")

def names (ns : List Lean.Name) : String := ", ".intercalate (ns.map fun n => code n.toString)

/-- The labels of the routes a setting registers under a policy, in order. -/
def _root_.Cascade.AskSetting.labelsUnder (e : AskSetting) (p : AskPolicy) : List String :=
  (e.setting.registry (e.policy p)).map fun rt => e.setting.label rt.id

def registriesTable : String :=
  header ["setting", "default (`Cascade.ask`)", "strict (`AskPolicy.strict`)", "with certified locality (`AskPolicy.withSeparated`)"] ++ "\n" ++
  "\n".intercalate (AskSetting.all.map fun e =>
    row [e.setting.name, " → ".intercalate ((e.labelsUnder AskPolicy.default).map code),
      " → ".intercalate ((e.labelsUnder AskPolicy.strict).map code),
      " → ".intercalate ((e.labelsUnder AskPolicy.withSeparated).map code)])

def routesTable : String :=
  header ["route", "question", "class test", "procedure", "agreement", "declines"] ++ "\n" ++
  "\n".intercalate (AskSetting.all.flatMap fun e => e.setting.routes.map fun r =>
    let i := e.setting.info r
    row [code i.label, i.question, i.classTest, i.procedure, code i.agreement.toString, i.declines])

def claimCells (c : ClassRow) : List String :=
  match c.kind with
  | .answers => ["**answers**", code (c.route.getD ""), "—"]
  | .covers =>
    [match c.above with
      | some o => s!"answers or stops at an allowance; answers under every large enough allowance ({o})"
      | none => "answers or stops at an allowance or a missing or defective supply",
     code (c.route.getD ""), "—"]
  | .invalid => ["refused by validation", "—", s!"{code Gap.invalid.label} ({Gap.invalid.kind.label})"]
  | .gap =>
    let g := Gap.all.find? (fun g => some g.label == c.gap)
    ["gap", "—", match g with
      | some g => s!"{code g.label} ({g.kind.label})"
      | none => "named gap"]

def coverageTable : String :=
  header ["class", "status", "question-directed route", "gap", "reference fallback (not coverage)"] ++ "\n" ++
  "\n".intercalate (coverageRows.map fun c =>
    row ([c.label] ++ claimCells c ++ [if c.fallbacks.isEmpty then "—" else ", ".intercalate (c.fallbacks.map code)]))

def countsLine : String :=
  let invalid := claimKinds.filter (· == .invalid)
  let answers := claimKinds.filter (· == .answers)
  let covers := claimKinds.filter (· == .covers)
  let above := claimAboves.filter id
  let gaps := claimKinds.filter (· == .gap)
  s!"{claimKinds.length} classes, of which {invalid.length} are validation refusals; of the {claimKinds.length - invalid.length} classes of questions, {answers.length} are answered by a question-directed route that never declines them, {covers.length} are answered or stopped at an allowance or for a missing or defective supply ({above.length} of them proved answered under every large enough allowance), and {gaps.length} {if gaps.length == 1 then "is a named gap" else "are named gaps"} (`Cascade.Answer.coverage_counts`)."

def gapsTable : String :=
  header ["gap", "kind", "why", "rests on"] ++ "\n" ++
  "\n".intercalate (Gap.all.map fun g => row [code g.label, g.kind.label, g.why, names g.leads])

/-- The label of the route a declaration names. -/
def routeLabelOf (d : Lean.Name) : String :=
  match (AskSetting.all.flatMap fun e => e.setting.routes.map fun r => e.setting.info r).find? (·.routeDecl == d) with
  | some i => i.label
  | none => d.toString

def ProcRole.label : ProcRole → String
  | .route d => s!"route {code (routeLabelOf d)}" | .stage => "stage of a route" | .unwired => "not a setting"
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
  s!"`AskPolicy.default`: state allowance {p.states} frontier states per search, counted-work allowance {p.work} for each of the direct request route, the two searches of the polar relevance closure (together) and the polar reference search, at most {p.alternatives} stand-in alternatives, at most {p.openTuples} open tuples for relational enumeration, at most {p.openEntries} relevant open entries of an interval of suppliers (with the state allowance for each of its searches), reference fallbacks {if p.fallback then "registered" else "not registered"}, certified locality {if p.separated then "registered" else "not registered"}.  `AskPolicy.strict`: the same allowances, no reference fallback.  `AskPolicy.withSeparated`: the default with certified locality registered.  A state allowance bounds the frontier states one frontier search holds after one variable step; the counted-work allowance bounds the counted operations of the searches it is given to, separately per route.  Neither bounds validation, grounding and ordering, the step that first exceeds it, the searches of other routes, the total over the routes one question tries, or machine time.  The routes `presentation/boolean`, `leaf/extremal`, `split/inside`, `split/whole`, `joint/progress`, `joint/completion-relative`, `relational/listed`, `relational/extremal`, `relational/implication` and `tree/local-field` take no allowance."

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
