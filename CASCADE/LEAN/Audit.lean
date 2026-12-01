import Cascade.Cases
import Lean.Util.CollectAxioms

/-!
# Audit — mechanical checks run by the build

Building this module (`lake build Audit`, part of the default build) runs four checks; a
violation is a build error.

* `#check_route_links` — for every route identifier of every setting of `Cascade.ask`
  (`Cascade.AskSetting.all`), the declaration named in the setting's `info` is a route whose `id`
  field is that identifier and whose `agree` field is the named agreement theorem; and every route
  that `Cascade.askWith` can register, under any policy, is one of these declarations.  A theorem that
  merely elaborates is not enough: it must be the route's own field.
* `#check_route_independence` — no agreement theorem of a route (nor of a description-count
  procedure) is reachable from another's, following the types and values — theorem proofs,
  definition bodies and opaque values included — of every constant of this library.  Shared lemmas
  are allowed.  The generic dispatcher theorems reach no agreement theorem.  A traversal that does
  not finish fails.  Two deliberately dependent theorems, one through an opaque constant, are
  detected (`expect_violation`).
* `#audit_axioms` — every constant of this library depends only on `propext`, `Classical.choice`
  and `Quot.sound`.
* `#audit_compiler_substitutions` — every compiler substitution in this library: no
  `implemented_by`, `extern` or `unsafe` declaration; the `partial` definitions (compiled from the
  unsafe recursive implementation Lean generates) are listed; every `@[csimp]` replacement is listed
  (each is a theorem `f = g`, checked by the kernel).
-/

namespace Audit
open Lean Elab Command Meta

def libraryRoots : List Name := [`Cascade, `Inquiry, `Prep, `Reduce, `Ops, `Combined, `Form, `Organization,
  `BookI, `BookII, `Audit]

def isLibraryModule (m : Name) : Bool := libraryRoots.any (·.isPrefixOf m)

def ownModule? (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some idx => some env.header.moduleNames[idx.toNat]!
  | none => if env.contains c then some `Audit else none

def valueOf? : ConstantInfo → Option Expr
  | .thmInfo t => some t.value
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- Constants reachable from `root` through types and values, following constants of this
library.  The flag is `false` if the traversal ran out of fuel. -/
def reach (env : Environment) (root : Name) (fuel : Nat := 2000000) : NameSet × Bool := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut fuel := fuel
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let c := stack.back!
    stack := stack.pop
    match env.find? c with
    | none => pure ()
    | some ci =>
      let used := ci.type.getUsedConstants ++ ((valueOf? ci).map (·.getUsedConstants)).getD #[]
      for u in used do
        if !seen.contains u then
          seen := seen.insert u
          if (ownModule? env u).any isLibraryModule then stack := stack.push u
  return (seen, stack.isEmpty)

/-- Every route identifier of every setting of `Cascade.ask`, printed, with what its setting documents
of it. -/
def routeEntries : List (String × Cascade.Answer.RouteInfo) :=
  Cascade.AskSetting.all.flatMap fun e => e.setting.routes.map fun r => (reprStr r, e.setting.info r)

/-- The agreement theorems of the routes and of the description-count procedures. -/
def agreementTheorems : List Name :=
  (routeEntries.map fun e => e.2.agreement) ++
  [``Cascade.DescriptionCount.intervalCounts_exact, ``Cascade.DescriptionCount.familyCounts_exact]

def genericTheorems : List Name :=
  [``Cascade.Answer.dispatch_sound, ``Cascade.Answer.dispatch_inherits, ``Cascade.Answer.answers_agree,
   ``Cascade.Answer.dispatch_append, ``Cascade.Answer.dispatch_refused_tried,
   ``Cascade.Answer.dispatch_refused_reasons, ``Cascade.Answer.Setting.askWith_sound, ``Cascade.askIn_sound,
   ``Cascade.Answer.Setting.CoversAt.reply, ``Cascade.Answer.Setting.Account.reply]

syntax (name := checkIndep) "#check_route_independence" (" expect_violation " ident)? : command

@[command_elab checkIndep] def elabCheckIndep : CommandElab := fun stx => do
  let env ← getEnv
  let extra : List Name := if stx[1].getNumArgs > 0 then [stx[1][1].getId] else []
  let thms := agreementTheorems ++ extra
  let unfinished := (thms ++ genericTheorems).filter fun t => !(reach env t).2
  if !unfinished.isEmpty then
    throwError m!"dependency traversal did not finish for {unfinished}: independence not established"
  let vs := thms.flatMap fun a =>
    let ds := (reach env a).1
    (thms.filter fun b => b != a && ds.contains b).map fun b => (a, b)
  let genericBad := genericTheorems.filter fun g => thms.any fun t => (reach env g).1.contains t
  if !extra.isEmpty then
    if vs.isEmpty then throwError "negative control failed: the dependent theorem was not detected"
    else logInfo m!"negative control: detected {vs}"
  else
    if !vs.isEmpty then throwError m!"route independence violated: {vs}"
    if !genericBad.isEmpty then throwError m!"generic dispatcher theorems depend on a route: {genericBad}"
    logInfo m!"route independence: {thms.length} agreement theorems; no agreement theorem reaches another (proof bodies, definition bodies and opaque values traversed); {genericTheorems.length} generic dispatcher theorems reach none"

/-- The head constant of an expression, under applications. -/
def headConst? (e : Expr) : Option Name := e.getAppFn.constName?

def routeFields (env : Environment) (decl : Name) : MetaM (Option (Expr × Expr)) := do
  let some ci := env.find? decl | return none
  let some v := valueOf? ci | return none
  lambdaTelescope v fun _ body => do
    let body ← whnfR body
    if body.getAppFn.constName? == some ``Cascade.Answer.Route.mk then
      let args := body.getAppArgs
      -- Route.mk ι Q α Correct id Pre cls cls_sound exec agree
      return some (args[4]!, args[9]!)
    else return none

syntax (name := checkLinks) "#check_route_links" (" expect_failure " ident ident)? : command

@[command_elab checkLinks] def elabCheckLinks : CommandElab := fun stx => do
  let env ← getEnv
  let override : Option (Name × Name) :=
    if stx[1].getNumArgs > 0 then some (stx[1][1].getId, stx[1][2].getId) else none
  let mut bad : Array MessageData := #[]
  for (idStr, info) in routeEntries do
    let agreement := match override with
      | some (d, t) => if d == info.routeDecl then t else info.agreement
      | none => info.agreement
    let expectedId := idStr.toName
    match ← liftTermElabM (routeFields env info.routeDecl) with
    | none => bad := bad.push m!"{info.routeDecl}: not a route declaration"
    | some (idE, agreeE) =>
      if headConst? idE != some expectedId then
        bad := bad.push m!"{info.routeDecl}: id field is {idE}, expected {expectedId}"
      if headConst? agreeE != some agreement then
        bad := bad.push m!"{info.routeDecl}: agree field is {agreeE}, not {agreement}"
  -- every route that the entry can register, under any policy, is a declared route
  let declared : List Name := routeEntries.map fun e => e.2.routeDecl
  let regConsts := (reach env ``Cascade.askWith).1.toList
  let routeTyped := regConsts.filter fun c => c != ``Cascade.Answer.Route.mk && match env.find? c with
    | some (.defnInfo d) => d.type.getForallBody.getAppFn.constName? == some ``Cascade.Answer.Route
    | _ => false
  for c in routeTyped do
    if !declared.contains c then bad := bad.push m!"registry uses route {c}, which no setting's info names"
  match override with
  | some _ =>
    if bad.isEmpty then throwError "negative control failed: the false link was not detected"
    else logInfo m!"negative control: detected {bad.toList}"
  | none =>
    if !bad.isEmpty then throwError m!"route links: {bad.toList}"
    logInfo m!"route links: {routeEntries.length} routes of {Cascade.AskSetting.all.length} settings; each named agreement theorem is the agree field of the named route, each id field is its identifier; every registrable route is named ({routeTyped.length} route declarations in the registries)"

syntax (name := auditAxioms) "#audit_axioms" : command

@[command_elab auditAxioms] def elabAuditAxioms : CommandElab := fun _ => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut mods : NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.toList do
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if isLibraryModule m && m != `Audit then
        n := n + 1
        mods := mods.insert m
        let axs ← liftCoreM (collectAxioms c)
        let extra := axs.filter (fun a => !std.contains a)
        if !extra.isEmpty then bad := bad.push (c, extra)
    | none => pure ()
  if !bad.isEmpty then throwError m!"non-standard axioms: {bad.toList.take 20}"
  logInfo m!"axiom audit: {mods.size} modules, {n} constants; every constant depends only on propext, Classical.choice, Quot.sound"

syntax (name := auditSubst) "#audit_compiler_substitutions" : command

@[command_elab auditSubst] def elabAuditSubst : CommandElab := fun _ => do
  let env ← getEnv
  let inLib (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some idx => isLibraryModule env.header.moduleNames[idx.toNat]!
    | none => false
  let csimps := ((Lean.Compiler.CSimp.ext.getState env).map.toList.filter (fun e => inLib e.1)).map
    (fun e => m!"{e.2.fromDeclName} ↦ {e.2.toDeclName} ({e.2.thmName})")
  let mut partials : Array Name := #[]
  let mut bad : Array Name := #[]
  for (c, ci) in env.constants.toList do
    if inLib c then
      if ci matches .opaqueInfo _ then
        if env.contains (c ++ `_unsafe_rec) then partials := partials.push c
      if (Lean.Compiler.implementedByAttr.getParam? env c).isSome || Lean.isExtern env c then
        bad := bad.push c
      if ci.isUnsafe && !(c.toString.endsWith "._unsafe_rec") then bad := bad.push c
  if !bad.isEmpty then throwError m!"implemented_by, extern or unsafe in the library: {bad.toList}"
  logInfo m!"compiler substitutions: no implemented_by, extern or unsafe declaration in the library; partial definitions (compiled from their own unsafe recursive implementation, no theorem about them): {partials.toList}; @[csimp] replacements, each a kernel-checked equality: {csimps}"

end Audit

open Cascade Cascade.Answer

/-- Negative control: an agreement proof that reuses another route's agreement theorem. -/
theorem Audit.aliasAgree (n : Nat) (a : PolarAsk) (v : Verdict)
    (hp : freeFamily a.I = true ∧ qfQ a.q = true) (h : mentionedExec n a = .answer v) :
    PolarCorrect a v :=
  mentioned_agree n a v hp h

/-- Negative control: the same dependency hidden in the value of an opaque constant. -/
opaque Audit.hidden : ∀ (n : Nat) (a : PolarAsk) (v : Verdict),
    freeFamily a.I = true ∧ qfQ a.q = true → mentionedExec n a = .answer v → PolarCorrect a v :=
  mentioned_agree

theorem Audit.opaqueAgree (n : Nat) (a : PolarAsk) (v : Verdict)
    (hp : freeFamily a.I = true ∧ qfQ a.q = true) (h : mentionedExec n a = .answer v) :
    PolarCorrect a v :=
  Audit.hidden n a v hp h

#check_route_links
#check_route_links expect_failure Cascade.Answer.oneDescriptionRoute Cascade.Answer.unaryQuantifier_agree
#check_route_independence
#check_route_independence expect_violation Audit.aliasAgree
#check_route_independence expect_violation Audit.opaqueAgree
#audit_axioms
#audit_compiler_substitutions
