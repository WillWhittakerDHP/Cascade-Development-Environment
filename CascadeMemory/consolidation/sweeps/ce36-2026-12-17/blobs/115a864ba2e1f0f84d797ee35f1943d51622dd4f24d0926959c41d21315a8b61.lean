import Research.CE17Lex.Sweep

open Lean Meta CE17Lex

/-- G. cross-scope shape matches: in-scope theorem/def vs out-of-scope own declaration -/
#eval show CoreM Unit from do
  let env ← getEnv
  let ins := collect env true
  let outs := collect env false
  let mut sm : Std.HashMap Expr (Array Name) := {}
  for (n, _, ci) in outs do
    let body := if isThm ci then ci.type else mkApp ci.type ci.value!
    if esize body ≥ 40 then
      let k := shapeOf env body
      sm := sm.insert k ((sm.getD k #[]).push n)
  IO.println "== G cross-scope shape matches (size>=40)"
  for (n, _, ci) in ins do
    let body := if isThm ci then ci.type else mkApp ci.type ci.value!
    if esize body ≥ 40 then
      match sm.get? (shapeOf env body) with
      | some v => IO.println s!"  {n} ~ {v.toList.take 6}"
      | none => pure ()

/-- H. short-name collisions among non-theorem declarations (defs, structures, inductives),
in scope, and in scope vs out of scope own. -/
#eval show CoreM Unit from do
  let env ← getEnv
  let mut m : Std.HashMap String (Array (Name × Bool)) := {}
  for (n, ci) in env.constants.toList do
    if skipName n then continue
    let some md := modOf env n | continue
    if isLibMod md then continue
    let ok := match ci with
      | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true
      | _ => false
    if !ok then continue
    let s := toString (n.componentsRev.headD Name.anonymous)
    if ["recOn", "casesOn", "rec", "below", "brecOn", "binductionOn", "noConfusionType",
        "ctorElim", "ctorElimType", "toCtorIdx", "ofNat", "elim", "mk", "val", "proof_1"].contains s then continue
    m := m.insert s ((m.getD s #[]).push (n, scopeMods.contains md))
  IO.println "== H short-name collisions with at least one in-scope declaration"
  for (s, v) in m.toList do
    if v.size > 1 && v.any (·.2) then
      IO.println s!"  {s}: {(v.map (·.1)).toList.take 8}{if v.size > 8 then s!" (+{v.size - 8})" else ""}"
