/-!
CascadeLab candidate comparison, Mode A (Lab-owned; decision sheet B4, Dec 2026). `cascadelab.compare_candidate`
prepends the imports (every library module of the foundation, `Audit`, and the candidate file's own imports), the
candidate file's body and the duplicate instrument's helpers (`CascadeLabDup`), then this file. Jobs come from
`$CASCADELAB_JOBS` (`original`, `candidate`, optional `equiv`: a theorem of the candidate file relating the two);
`$CASCADELAB_BUDGET` (heartbeats) and `$CASCADELAB_DOWN_LIMIT` apply to all.

Mode A compiles the candidate ALONGSIDE the original; it substitutes nothing. Everything said about what would happen
if the candidate replaced the original (downstream axioms, route independence) is a PREDICTION, labelled so; only a
real substitution and rebuild (Mode B) verifies it.

Statement (theorems) or value (definitions, opaques) relationship, four classes never merged:
* `identical`    — alpha-equivalent (after the candidate's universe parameters are renamed to the original's);
* `defeq`        — not identical, but `isDefEq` at default transparency succeeds within the budget;
* `proved`       — a theorem named by the investigator (`EQUIV`) has the type `orig ↔ cand` / `cand ↔ orig`
                   (statements) or `orig = cand` / `cand = orig` (values), up to `isDefEq`;
* `unestablished` — none of these (which is not a proof that they differ).
-/
open Lean Meta Elab Command

namespace CascadeLabCompare

def valOf : ConstantInfo → Option Expr
  | .thmInfo t => some t.value | .defnInfo d => some d.value | .opaqueInfo o => some o.value | _ => none

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"

/-- The served index's auxiliary rule: some component after the first is generated. -/
def auxComponent : Name → Bool
  | .str .anonymous s => s.startsWith "_" || ["match_", "proof_", "eq_"].any fun p =>
      s.startsWith p && ((s.toList.drop p.length).head?.any Char.isDigit)
  | .num .anonymous _ => true
  | _ => false

def isAux (n : Name) : Bool := (((privateToUserName? n).getD n).components.drop 1).any auxComponent

/-- Direct references of `self`'s type and value, looking through generated auxiliaries and, with `local`, through
the declarations of the file being elaborated (the candidate file's helpers, which have no module); the second
component lists those local declarations. `false` if out of fuel. -/
def refsOfL (env : Environment) (self : Name) (useLocal : Bool) (fuel : Nat := 100000) :
    NameSet × NameSet × Bool := Id.run do
  let some ci := env.find? self | return ({}, {}, true)
  let mut out : NameSet := {}
  let mut locals : NameSet := {}
  let mut seen : NameSet := {}
  let mut work : Array Name := ci.type.getUsedConstants ++ ((valOf ci).map (·.getUsedConstants)).getD #[]
  let mut fuel := fuel
  while work.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let c := work.back!
    work := work.pop
    if c == self then continue
    let isLocal := useLocal && (env.getModuleIdxFor? c).isNone && env.contains c
    if isAux c || isLocal then
      if seen.contains c then continue
      seen := seen.insert c
      if isLocal && !isAux c then locals := locals.insert c
      if let some a := env.find? c then
        work := work ++ a.type.getUsedConstants ++ ((valOf a).map (·.getUsedConstants)).getD #[]
    else out := out.insert c
  return (out, locals, work.isEmpty)

def refsOf (env : Environment) (self : Name) (fuel : Nat := 100000) : NameSet × Bool :=
  let (o, _, ok) := refsOfL env self false fuel
  (o, ok)

def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def isLib (env : Environment) (c : Name) : Bool := (moduleOf? env c).any Audit.isLibraryModule

def names (s : NameSet) : List Name := (s.toList.map id).mergeSort (·.toString < ·.toString)
def jn (xs : List Name) : Json := toJson (xs.map Name.toString)
def jstr (s : String) : Json := Json.str s

/-- `isDefEq a b` in a fresh heartbeat budget; `none` when undecided. -/
def defeq? (a b : Expr) (budget : Nat) : TermElabM (Option Bool) := do
  tryCatchRuntimeEx      -- not `try`: running out of heartbeats is a runtime exception, which `try` re-throws
    (withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o budget) <| withTransparency .default do
      return some (← isDefEq a b))
    (fun _ => return none)

/-- Library declarations (non-auxiliary) and, for each library constant, the library declarations whose type or value
refers to it (through their own auxiliaries). Built once per run. -/
def revMap (env : Environment) : Std.HashMap Name (Array Name) × Nat × Nat := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut n := 0
  let mut unfinished := 0
  for i in [:env.header.moduleNames.size] do
    if !Audit.isLibraryModule env.header.moduleNames[i]! then continue
    for c in env.header.moduleData[i]!.constNames do
      if isAux c then continue
      n := n + 1
      let (rs, ok) := refsOf env c
      if !ok then unfinished := unfinished + 1
      for r in names rs do
        if isLib env r then rev := rev.insert r ((rev.getD r #[]).push c)
  return (rev, n, unfinished)

/-- Library declarations that use `root`, transitively, with their distance. -/
def usersOf (rev : Std.HashMap Name (Array Name)) (root : Name) : Std.HashMap Name Nat := Id.run do
  let mut dist : Std.HashMap Name Nat := {}
  let mut frontier : Array Name := #[root]
  let mut d := 0
  while frontier.size > 0 do
    d := d + 1
    let mut next : Array Name := #[]
    for x in frontier do
      for u in rev.getD x #[] do
        if u != root && !dist.contains u then
          dist := dist.insert u d
          next := next.push u
    frontier := next
  return dist

end CascadeLabCompare

open CascadeLabCompare in
def compareOne (rev : Std.HashMap Name (Array Name)) (scanned unfinishedLib : Nat) (orig cand : Name) (equivS : String)
    (budget downLimit : Nat) : CommandElabM Json := do
  let env ← getEnv
  let some oc := env.find? orig | return Json.mkObj [("error", jstr s!"original {orig} not found")]
  let some cc := env.find? cand | return Json.mkObj [("error", jstr s!"candidate {cand} not found")]
  let us := oc.levelParams.map Level.param
  let sameLevels := oc.levelParams.length == cc.levelParams.length
  let oT := oc.instantiateTypeLevelParams us
  let cT := if sameLevels then cc.instantiateTypeLevelParams us else cc.type
  let stmt := oc matches .thmInfo _
  -- the relationship: statements for a theorem, the constants themselves for a definition or opaque
  let (rel, relNote) ← liftTermElabM do
    let isPropO ← isProp oT
    let (lhs, rhs) := if stmt || isPropO then (oT, cT) else (Expr.const orig us, Expr.const cand us)
    let identical :=
      if stmt || isPropO then oT == cT
      else sameLevels && oT == cT && (valOf oc).isSome &&
        (valOf oc).map (·.instantiateLevelParams oc.levelParams us) ==
        (valOf cc).map (·.instantiateLevelParams cc.levelParams us)
    -- also identical when the two are alike once each one's own name and the constants under it are renamed
    -- (`CascadeLabDup.exactly`, the duplicate instrument's tier-1 test: auxiliaries checked recursively)
    let identical := identical || (sameLevels && CascadeLabDup.exactly env orig cand [] (!(stmt || isPropO)))
    if identical then return ("identical", "")
    if !sameLevels then return ("unestablished", "different numbers of universe parameters")
    match ← defeq? lhs rhs budget with
    | some true => return ("defeq", "")
    | r =>
      let undecided := r.isNone
      if equivS != "" then
        match env.find? equivS.toName with
        | none => return ("unestablished", s!"equivalence theorem {equivS} not found")
        | some ec =>
          let eT := if ec.levelParams.length == oc.levelParams.length then ec.instantiateTypeLevelParams us else ec.type
          let targets ← if stmt || isPropO then pure [mkIff oT cT, mkIff cT oT]
            else do pure [← mkEq lhs rhs, ← mkEq rhs lhs]
          for t in targets do
            if (← defeq? eT t budget) == some true then
              let eAx ← collectAxioms equivS.toName
              if eAx.contains ``sorryAx then
                return ("unestablished", s!"{equivS} has the right type but depends on sorryAx")
              return ("proved", s!"by {equivS} (axioms: {eAx.toList})")
          return ("unestablished", s!"{equivS} does not have the type orig ↔ cand or orig = cand (either order)")
      return ("unestablished", if undecided then "isDefEq undecided within the budget" else
        "isDefEq returned false; it is incomplete (two recursive definitions compiled with different auxiliaries can be equal without it), so name a proved equality with --equiv")
  -- axioms
  let ax (n : Name) : CommandElabM (List Name) := do
    return ((← liftCoreM (collectAxioms n)).toList.map id).mergeSort (·.toString < ·.toString)
  let oA ← ax orig
  let cA ← ax cand
  let added := cA.filter (!oA.contains ·)
  let removed := oA.filter (!cA.contains ·)
  -- direct references
  let (oR, oOk) := refsOf env orig
  let (cR, cLocals, cOk) := refsOfL env cand true
  let oL := names oR
  let cL := (names cR).filter (· != orig)
  let refAdded := cL.filter (!oR.contains ·)
  let refRemoved := oL.filter (!cR.contains ·)
  let modOf (c : Name) : Json := match moduleOf? env c with | some m => jstr m.toString | none => Json.null
  -- route independence (Audit.reach logic): predicted for a replacement in place of the original
  let thms := Audit.agreementTheorems
  let watched := thms ++ Audit.genericTheorems
  let (cReach, cFin) := Audit.reach env cand
  let reaches := watched.map fun t => (t, Audit.reach env t)
  let watchedUnfinished := (reaches.filter fun (_, r) => !r.2).map (·.1)
  let affected := (reaches.filter fun (t, r) => t == orig || r.1.contains orig).map (·.1)
  let mut indep : Array Json := #[]
  for t in affected do
    let hits := thms.filter fun b => b != t && b != orig && (cReach.contains b || cand == b)
    let hits := if Audit.genericTheorems.contains t then thms.filter (fun b => b != orig && cReach.contains b) else hits
    indep := indep.push (Json.mkObj [("theorem", jstr t.toString), ("would_reach", jn hits)])
  -- downstream: library declarations using the original, with their axioms (predicted effect of the added ones)
  let users := usersOf rev orig
  let sorted := (users.toList.map id).mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)
  let mut down : Array Json := #[]
  let mut newly : Std.HashMap Name Nat := {}
  for (d, dist) in sorted.take downLimit do
    let dA ← ax d
    let gains := added.filter (!dA.contains ·)
    for a in gains do newly := newly.insert a (newly.getD a 0 + 1)
    down := down.push (Json.mkObj [("name", jstr d.toString), ("distance", toJson dist), ("module", modOf d),
      ("already_has", jn (added.filter dA.contains)), ("would_gain", jn gains),
      ("may_lose", jn (removed.filter dA.contains))])
  -- definitions: compiler substitutions and the body comparison
  let compiler := Json.mkObj [
    ("implemented_by", match Compiler.implementedByAttr.getParam? env orig with | some n => jstr n.toString | none => Json.null),
    ("candidate_implemented_by", match Compiler.implementedByAttr.getParam? env cand with | some n => jstr n.toString | none => Json.null),
    ("extern", toJson (isExtern env orig)), ("unsafe", toJson oc.isUnsafe),
    -- Cascade's own audit rule (`Audit.substitutionReport`): an opaque with a generated `_unsafe_rec`
    ("partial", toJson ((oc matches .opaqueInfo _) && env.contains (orig ++ `_unsafe_rec)))]
  -- `@[csimp]` replacements of or by the original (Cascade's audit reads the same extension)
  let csimp := ((Compiler.CSimp.ext.getState env).map.toList.filter fun e =>
      e.2.fromDeclName == orig || e.2.toDeclName == orig).map (·.2.thmName)
  return Json.mkObj [
    ("original", Json.mkObj [("name", jstr orig.toString), ("kind", jstr (kindOf oc)), ("module", modOf orig),
      ("universe_params", toJson (oc.levelParams.map Name.toString))]),
    ("candidate", Json.mkObj [("name", jstr cand.toString), ("kind", jstr (kindOf cc)),
      ("universe_params", toJson (cc.levelParams.map Name.toString))]),
    ("relationship", Json.mkObj [("class", jstr rel), ("compares", jstr (if stmt then "statements" else "the constants (type and value)")),
      ("note", jstr relNote)]),
    ("axioms", Json.mkObj [("original", jn oA), ("candidate", jn cA), ("added", jn added), ("removed", jn removed)]),
    ("references", Json.mkObj [("complete", toJson (oOk && cOk)), ("added", toJson (refAdded.map fun r =>
        Json.mkObj [("name", jstr r.toString), ("module", modOf r), ("library", toJson (isLib env r))])),
      ("removed", jn refRemoved), ("original_count", toJson oL.length), ("candidate_count", toJson cL.length)]),
    ("independence", Json.mkObj [("watched", toJson watched.length), ("affected", toJson indep),
      ("candidate_traversal_finished", toJson cFin), ("watched_unfinished", jn watchedUnfinished)]),
    ("candidate_local_declarations", jn (names cLocals)),
    ("downstream", Json.mkObj [("users", toJson users.size), ("scanned", toJson scanned),
      ("scan_unfinished", toJson unfinishedLib),
      ("listed", toJson down.size), ("declarations", toJson down),
      ("would_newly_gain", toJson ((newly.toList.map fun (a, k) => Json.mkObj [("axiom", jstr a.toString), ("declarations", toJson k)])))]),
    ("compiler", compiler), ("csimp_lemmas_mentioning_original", jn csimp)]

/-- Reads `$CASCADELAB_JOBS` (one JSON object per line: `original`, `candidate`, optional `equiv`) and writes one JSON
object per job to `$CASCADELAB_OUT`, in order. The reverse-reference map is built once. -/
elab "#cascadelab_compare" : command => do
  let getv (k : String) : IO String := return ((← IO.getEnv k).getD "")
  let budget := (← getv "CASCADELAB_BUDGET").toNat?.getD 400000
  let downLimit := (← getv "CASCADELAB_DOWN_LIMIT").toNat?.getD 400
  let (rev, scanned, unfinishedLib) := CascadeLabCompare.revMap (← getEnv)
  let h ← IO.FS.Handle.mk (← getv "CASCADELAB_OUT") IO.FS.Mode.write
  for line in (← IO.FS.lines (← getv "CASCADELAB_JOBS")) do
    if line.all Char.isWhitespace then continue
    let j ← IO.ofExcept (Json.parse line)
    let g (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
    let res : Json ← compareOne rev scanned unfinishedLib (g "original").toName (g "candidate").toName (g "equiv")
      budget downLimit
    h.putStrLn res.compress
  h.flush
