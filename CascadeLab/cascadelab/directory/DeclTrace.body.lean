/-!
CascadeLab directory supplement (Lab-owned; never placed in N).  Imports are prepended by
`cascadelab.directory.build` from the source's module list.  For every non-internal declaration
whose module lies under one of `$CASCADELAB_ROOTS`, write one JSON line to `$CASCADELAB_OUT`:
declaration range, first docstring line, and the DIRECT constant references of its type and of its
value (definition body / proof term / opaque value).  Generated auxiliary constants (any name with a
component after the first that starts with `_`, is `match_<n>`, `proof_<n>` or `eq_<n>`, or is a number:
matchers, `_proof_n`, `_f`, `_sparseCasesOn_n`, `_unary`, ...) are expanded through to the declarations
they reference, the same rule the served reference index and `trace_dependencies` use (issue #245).
Private declarations are recorded under their own constant names (`_private.<Module>.0.<name>`) with
`"private": true` and their `user_name`, and references to them use the same constant names.  Coverage, per declaration: `value_refs` is
`null` when no value is available (axioms, inductives, constructors, recursors).  Also writes one
line per module with its direct imports.  This is a reference map, not a proof-body audit of axioms.
-/
open Lean Meta Elab Command

def rootsFromEnv : IO (List Name) := do
  let s := (← IO.getEnv "CASCADELAB_ROOTS").getD ""
  pure ((s.splitOn ",").filter (· ≠ "") |>.map String.toName)

def jstr (s : String) : String := (Json.str s).compress

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- A generated component: `_…`, `match_<digit>…`, `proof_<digit>…`, `eq_<digit>…`, or a number. -/
def auxComponent : Name → Bool
  | .str .anonymous s => s.startsWith "_" || ["match_", "proof_", "eq_"].any fun p =>
      s.startsWith p && ((s.toList.drop p.length).head?.any Char.isDigit)
  | .num .anonymous _ => true
  | _ => false

/-- A generated auxiliary: some component after the first (of the user name, for a private constant) is generated. -/
def isAuxName (n : Name) : Bool := (((privateToUserName? n).getD n).components.drop 1).any auxComponent

partial def expandRefs (env : Environment) (seen : IO.Ref (Std.HashSet Name)) (n : Name) : IO (Array Name) := do
  -- a declaration (public or private) is reported as itself; a generated auxiliary is expanded
  if !isAuxName n then return #[n]
  if (← seen.get).contains n then return #[]
  seen.modify (·.insert n)
  match env.find? n with
  | none => return #[n]
  | some ci =>
    let mut out := #[]
    let cs := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    for c in cs do
      out := out ++ (← expandRefs env seen c)
    return out

def refsOf (env : Environment) (e : Expr) (self : Name) : IO (Array Name) := do
  let seen ← IO.mkRef ({} : Std.HashSet Name)
  let mut acc : Std.HashSet Name := {}
  for c in e.getUsedConstants do
    for d in (← expandRefs env seen c) do
      if d != self then acc := acc.insert d
  return acc.toArray.qsort (·.toString < ·.toString)

def nameJ (n : Name) : String := jstr n.toString

elab "#cascadelab_trace" : command => do
  let env ← getEnv
  let roots ← rootsFromEnv
  let some out ← IO.getEnv "CASCADELAB_OUT" | throwError "CASCADELAB_OUT unset"
  let inRoots (m : Name) := roots.any (·.isPrefixOf m)
  let h ← IO.FS.Handle.mk out IO.FS.Mode.write
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if inRoots m then
      let imps := env.header.moduleData[i]!.imports.map (·.module.toString)
      h.putStrLn ("{\"record\":\"module\",\"module\":" ++ jstr m.toString ++ ",\"imports\":[" ++
        ",".intercalate (imps.toList.map jstr) ++ "]}")
  for (c, ci) in env.constants.toList do
    -- every declaration, private ones included; generated auxiliaries with an internal (`_`) component are not
    -- declarations of their own (matchers and equation lemmas stay recorded, as before, and are marked `aux` later)
    let user := (privateToUserName? c).getD c
    if user.isInternal then continue
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if !inRoots m then continue
      let rng ← liftCoreM (findDeclarationRanges? c)
      let (l0, l1) := match rng with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      let doc ← liftCoreM (findDocString? env c)
      let d := ((doc.getD "").splitOn "\n").head!
      let ty ← liftTermElabM (do
        let fmt ← withOptions (fun o => (o.set `format.width (100 : Nat)).set `pp.fullNames true) (ppExpr ci.type)
        pure (toString fmt))
      let isProp ← liftTermElabM (do
        try pure (← isProp ci.type) catch _ => pure false)
      let tr ← refsOf env ci.type c
      let vr ← match ci.value? (allowOpaque := true) with
        | some v => do pure (some (← refsOf env v c))
        | none => pure none
      let arr (xs : Array Name) := "[" ++ ",".intercalate (xs.toList.map nameJ) ++ "]"
      let vj := match vr with | some xs => arr xs | none => "null"
      h.putStrLn ("{\"record\":\"decl\",\"name\":" ++ jstr c.toString ++ ",\"kind\":" ++ jstr (kindOf ci) ++
        ",\"module\":" ++ jstr m.toString ++ ",\"line\":" ++ toString l0 ++ ",\"end_line\":" ++ toString l1 ++
        ",\"prop\":" ++ toString isProp ++ ",\"typeHash\":" ++ jstr (toString (hash ci.type)) ++
        ",\"type\":" ++ jstr ty ++ ",\"doc\":" ++ jstr d ++ ",\"type_refs\":" ++ arr tr ++ ",\"value_refs\":" ++ vj ++
        ",\"unsafe\":" ++ toString ci.isUnsafe ++ ",\"partial\":" ++ toString ci.isPartial ++
        (if isPrivateName c then ",\"private\":true,\"user_name\":" ++ jstr user.toString else "") ++ "}")
      n := n + 1
  h.flush
  logInfo m!"cascadelab trace: {n} declarations"

#cascadelab_trace
