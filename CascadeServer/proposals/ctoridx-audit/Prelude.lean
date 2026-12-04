import Lean
open Lean Meta Elab Command

/-- The reverted 1.0.1-rc.1 exemption, verbatim apart from the library filter. -/
def oldExempt (env : Environment) (c : Name) : Bool :=
  let isInduct (t : Name) : Bool := match env.find? t with
    | some (.inductInfo _) => true
    | _ => false
  match c with
  | .str (.str t "ctorIdx") "_impl" =>
    isInduct t && Lean.Compiler.implementedByAttr.getParam? env (.str t "ctorIdx") == some c &&
      (Lean.Compiler.implementedByAttr.getParam? env c).isNone && !Lean.isExtern env c
  | .str t "ctorIdx" =>
    isInduct t && Lean.Compiler.implementedByAttr.getParam? env c == some (.str c "_impl") &&
      !Lean.isExtern env c && !(env.find? c |>.map (·.isUnsafe) |>.getD true)
  | _ => false

/-- What Lean 4.36's `mkCtorIdx` and `mkCtorIdxImpl` build for `t` (same construction, same conditions):
universe parameters, type, `ctorIdx` value, `_impl` value; `none` where Lean generates no `_impl`. -/
def expectedPair (t : Name) : MetaM (Option (List Name × Expr × Expr × Expr)) := do
  let some (.inductInfo info) := (← getEnv).find? t | return none
  if info.numCtors < 2 || info.isUnsafe || Compiler.LCNF.isRuntimeBuiltinType t then return none
  if (← isPropFormerType info.type) then return none
  let casesOnName := mkCasesOnName t
  let casesOnInfo ← getConstInfo casesOnName
  unless casesOnInfo.levelParams.length > info.levelParams.length do return none
  let us := info.levelParams.map mkLevelParam
  forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
  withImplicitBinderInfos xs do
    let params : Array Expr := xs[:info.numParams]
    let indices : Array Expr := xs[info.numParams:]
    let indType := mkAppN (mkConst t us) xs
    let natType := mkConst ``Nat
    let declType ← mkForallFVars xs (← mkArrow indType natType)
    let declValue ← withLocalDeclD `x indType fun x => do
      let motive ← mkLambdaFVars (indices.push x) natType
      let mut v := mkAppN (mkConst casesOnName (Level.one :: us)) params
      v := mkAppN (mkApp v motive) indices
      v := mkApp v x
      for c in info.ctors do
        let cInfo ← getConstInfoCtor c
        let cType ← instantiateForall cInfo.type params
        let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ => mkLambdaFVars ys (mkRawNatLit cInfo.cidx)
        v := mkApp v alt
      mkLambdaFVars (xs.push x) v
    let implValue ← forallTelescope declType fun args _ => do
      let discr := args[args.size - 1]!
      let it ← inferType discr
      mkLambdaFVars args (mkApp2 (mkConst ``getObjTagNat [← getLevel it]) it discr)
    return some (info.levelParams, declType, declValue, implValue)

/-- `none` if `t.ctorIdx` / `t.ctorIdx._impl` are exactly what Lean generates; otherwise why not. -/
def pairDefect (t : Name) : MetaM (Option String) := do
  let env ← getEnv
  let idx := mkCtorIdxName t
  let impl := idx ++ `_impl
  let some (lps, ty, v, iv) ← expectedPair t | return some s!"Lean generates no implementation pair for {t}"
  let some (.defnInfo d) := env.find? idx | return some "ctorIdx is not a definition"
  let some (.defnInfo i) := env.find? impl | return some "_impl is not a definition"
  if d.safety != .safe || i.safety != .unsafe then return some "safety"
  if d.levelParams != lps || i.levelParams != lps then return some "universe parameters"
  if Compiler.implementedByAttr.getParam? env idx != some impl then return some "ctorIdx not implemented_by its _impl"
  if (Compiler.implementedByAttr.getParam? env impl).isSome || isExtern env idx || isExtern env impl then
    return some "a further substitution"
  if !(d.type == ty && i.type == ty) then return some "type differs from Lean's"
  if !(d.value == v) then return some "ctorIdx value differs from Lean's"
  if !(i.value == iv) then return some "_impl value differs from Lean's tag read"
  return none

def newExempt (c : Name) : MetaM Bool := do
  match c with
  | .str (.str t "ctorIdx") "_impl" => return (← pairDefect t).isNone
  | .str t "ctorIdx" => return (← pairDefect t).isNone
  | _ => return false

def runAudit (label : String) (exempt : Name → CommandElabM Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut n : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if (← exempt c) then n := n + 1; continue
    if (Compiler.implementedByAttr.getParam? env c).isSome || isExtern env c then bad := bad.push c
    else if ci.isUnsafe && !(c.toString.endsWith "._unsafe_rec") then bad := bad.push c
  if bad.isEmpty then logInfo m!"{label}: PASSES (exempt {n})"
  else logInfo m!"{label}: REJECTS {bad.toList}"

elab "#audit_old" : command => do runAudit "old" fun c => do return oldExempt (← getEnv) c
elab "#audit_new" : command => do
  runAudit "new" fun c => liftTermElabM (newExempt c)
