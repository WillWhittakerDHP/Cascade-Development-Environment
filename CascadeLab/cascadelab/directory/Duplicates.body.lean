/-!
CascadeLab duplicate check (Lab-owned; decision sheet B3, Dec 2026). Imports are prepended by
`cascadelab.directory.duplicates` from the source's module list. Reads candidate pairs from `$CASCADELAB_PAIRS` (one
JSON object per line: `a`, `b`, `mode` = "statement" | "definition", optional `rename`: [[from, to], ...]) and writes
one JSON line per pair to `$CASCADELAB_OUT`.

Kinds of agreement, never merged:
* `exact` — alpha-equivalent once each declaration's own name is replaced by a neutral one, and every constant under
  that name (its generated auxiliaries `T.match_1`, `T._f`, `T._sparseCasesOn_1`, ..., and any declaration in the
  `T.` namespace it mentions) is replaced in the same way and is itself checked, recursively, to be alpha-equivalent
  to its counterpart. Constants outside the two names are never identified.
  For theorems the statement is compared (`same_proof` says whether the proofs are also identical in this sense).
* `defeq` — not exact, but `isDefEq` at default transparency succeeds within a heartbeat budget: a verified
  equivalence of a weaker kind.
* `renamed` — exact only after an investigator-named renaming of constants (`rename`): a heuristic correspondence,
  never an identity, reported only when the investigator named the renaming.
* `different` / `undecided` (budget exhausted or an error).
-/
open Lean Meta Elab Command

namespace CascadeLabDup

def valOf : ConstantInfo → Option Expr
  | .thmInfo t => some t.value | .defnInfo d => some d.value | .opaqueInfo o => some o.value | _ => none

def canon (self : Name) (ren : List (Name × Name)) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const c us =>
      if c == self then some (.const `_self us)
      else if self.isPrefixOf c then some (.const (c.replacePrefix self `_self) us)
      else match ren.lookup c with
        | some d => some (.const d us)
        | none => none
    | _ => none

/-- Structural identity of `a` and `b` (and of their own auxiliaries, recursively). `withValue := false` compares
types only, for the top declaration; auxiliaries are always compared whole. -/
partial def same (env : Environment) (a b : Name) (ren : List (Name × Name)) (withValue : Bool) :
    Name → StateM NameSet Bool
  | s => do
    if (← get).contains s then return true
    modify (·.insert s)
    let x := if s == `_self then a else s.replacePrefix `_self a
    let y := if s == `_self then b else s.replacePrefix `_self b
    match env.find? x, env.find? y with
    | some cx, some cy =>
      if cx.levelParams.length != cy.levelParams.length then return false
      let tx := canon a ren cx.type; let ty := canon b [] cy.type
      if tx != ty then return false
      let whole := withValue || s != `_self
      let vx := if whole then (valOf cx).map (canon a ren) else none
      let vy := if whole then (valOf cy).map (canon b []) else none
      if vx != vy then return false
      let subs := (tx.getUsedConstants ++ ((vx.map (·.getUsedConstants)).getD #[])).filter
        (fun c => (`_self).isPrefixOf c && c != `_self)
      for c in subs do
        unless (← same env a b ren withValue c) do return false
      return true
    | _, _ => return false

def exactly (env : Environment) (a b : Name) (ren : List (Name × Name)) (withValue : Bool) : Bool :=
  ((same env a b ren withValue `_self).run {}).1

/-- `isDefEq` of the two constants (definition) or of their statements (theorem), at default transparency, in a
fresh heartbeat budget. `none` when undecided. -/
def defeq (a b : Name) (stmt : Bool) (budget : Nat) : TermElabM (Option Bool) := do
  let env ← getEnv
  let some ca := env.find? a | return none
  let some cb := env.find? b | return none
  if ca.levelParams.length != cb.levelParams.length then return some false
  let us := ca.levelParams.map Level.param
  -- `tryCatchRuntimeEx`, not `try`: exhausting heartbeats or recursion depth is a runtime exception, which `try`
  -- re-throws (it aborted the whole run before the archivist's review of 1.10.0)
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o budget) <| withTransparency .default do
      let r ← if stmt then isDefEq (ca.instantiateTypeLevelParams us) (cb.instantiateTypeLevelParams us)
              else isDefEq (.const a us) (.const b us)
      return some r)
    (fun _ => return none)

end CascadeLabDup

open CascadeLabDup in
elab "#cascadelab_duplicates" : command => do
  let some inp ← IO.getEnv "CASCADELAB_PAIRS" | throwError "CASCADELAB_PAIRS unset"
  let some out ← IO.getEnv "CASCADELAB_OUT" | throwError "CASCADELAB_OUT unset"
  let budget := ((← IO.getEnv "CASCADELAB_BUDGET").bind String.toNat?).getD 200000
  let h ← IO.FS.Handle.mk out IO.FS.Mode.write
  let env ← getEnv
  let mut n := (0 : Nat)
  for line in (← IO.FS.lines inp) do
    if line.all Char.isWhitespace then continue
    let j ← IO.ofExcept (Json.parse line)
    let a := (j.getObjValAs? String "a").toOption.getD "" |>.toName
    let b := (j.getObjValAs? String "b").toOption.getD "" |>.toName
    let mode := (j.getObjValAs? String "mode").toOption.getD "statement"
    let ren : List (Name × Name) := match j.getObjValAs? (Array (Array String)) "rename" with
      | .ok xs => xs.toList.filterMap fun p => if p.size == 2 then some (p[0]!.toName, p[1]!.toName) else none
      | .error _ => []
    let stmt := mode == "statement"
    let found := (env.find? a).isSome && (env.find? b).isSome
    let mut verdict := "different"
    let mut sameProof := false
    if !found then
      verdict := "missing"
    else if exactly env a b [] (!stmt) then
      verdict := "exact"
      if stmt then sameProof := exactly env a b [] true
    else
      match ← liftTermElabM (defeq a b stmt budget) with
      | some true => verdict := "defeq"
      | r =>
        if !ren.isEmpty && exactly env a b ren (!stmt) then verdict := "renamed"
        else verdict := if r.isNone then "undecided" else "different"
    h.putStrLn (Json.mkObj [("a", toJson a.toString), ("b", toJson b.toString), ("mode", toJson mode),
      ("verdict", toJson verdict), ("same_proof", toJson sameProof),
      ("renamed", toJson (ren.map fun (x, y) => #[x.toString, y.toString]))]).compress
    n := n + 1
  h.flush
  logInfo m!"cascadelab duplicates: {n} pairs"

#cascadelab_duplicates
