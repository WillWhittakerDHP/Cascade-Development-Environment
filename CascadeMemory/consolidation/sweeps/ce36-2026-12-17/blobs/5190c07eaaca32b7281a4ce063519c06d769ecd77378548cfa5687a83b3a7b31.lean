/-!
CascadeLab directory supplement (test copy).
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

def auxComponent : Name → Bool
  | .str .anonymous s => s.startsWith "_" || ["match_", "proof_", "eq_"].any fun p =>
      s.startsWith p && ((s.toList.drop p.length).head?.any Char.isDigit)
  | .num .anonymous _ => true
  | _ => false

def isAuxName (n : Name) : Bool := (((privateToUserName? n).getD n).components.drop 1).any auxComponent

partial def expandRefs (env : Environment) (seen : IO.Ref (Std.HashSet Name)) (n : Name) : IO (Array Name) := do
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

partial def piInfos (e : Expr) (acc : Array BinderInfo := #[]) : Array BinderInfo :=
  match e with
  | .forallE _ _ b bi => piInfos b (acc.push bi)
  | .mdata _ b => piInfos b acc
  | _ => acc

def biTag : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

partial def stree (env : Environment) (cache : IO.Ref (Std.HashMap Name (Array BinderInfo)))
    (budget : IO.Ref Nat) (e : Expr) : IO Json := do
  let k ← budget.get
  if k == 0 then return Json.arr #[Json.str "…"]
  budget.set (k - 1)
  let go := stree env cache budget
  match e with
  | .bvar i => return toJson i
  | .fvar _ => return Json.arr #[Json.str "?"]
  | .mvar _ => return Json.arr #[Json.str "?"]
  | .sort l => return Json.arr #[Json.str (if l.isZero then "P" else "T")]
  | .const c _ => return Json.str c.toString
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let infos ← match f with
      | .const c _ => do
        match (← cache.get)[c]? with
        | some v => pure v
        | none =>
          let v := match env.find? c with | some ci => piInfos ci.type | none => #[]
          cache.modify (·.insert c v)
          pure v
      | _ => pure #[]
    let mut out := #[Json.str "@", ← go f]
    for i in [0:args.size] do
      if (infos[i]?.map (·.isInstImplicit)).getD false then out := out.push (Json.arr #[Json.str "*"])
      else out := out.push (← go args[i]!)
    return Json.arr out
  | .forallE _ d b bi => return Json.arr #[Json.str "A", Json.str (biTag bi), ← go d, ← go b]
  | .lam _ d b bi => return Json.arr #[Json.str "L", Json.str (biTag bi), ← go d, ← go b]
  | .letE _ t v b _ => return Json.arr #[Json.str "Z", ← go t, ← go v, ← go b]
  | .lit (.natVal n) => return Json.arr #[Json.str "n", Json.str (toString n)]
  | .lit (.strVal s) => return Json.arr #[Json.str "s", Json.str s]
  | .mdata _ b => go b
  | .proj s i b => return Json.arr #[Json.str "p", Json.str s.toString, toJson i, ← go b]

partial def peel (lam : Bool) (e : Expr) (n : Nat) (acc : Array (Name × BinderInfo × Expr) := #[]) :
    Array (Name × BinderInfo × Expr) × Expr :=
  if n == 0 then (acc, e) else
  match e.consumeMData, lam with
  | .forallE x d b bi, false => peel lam b (n - 1) (acc.push (x, bi, d))
  | .lam x d b bi, true => peel lam b (n - 1) (acc.push (x, bi, d))
  | _, _ => (acc, e)

def mentioned (bs : Array (Name × BinderInfo × Expr)) (rest : Expr) (k : Nat) : Bool := Id.run do
  let m := bs.size
  for j in [k+1:m] do
    if bs[j]!.2.2.hasLooseBVar (j - 1 - k) then return true
  return rest.hasLooseBVar (m - 1 - k)

def unusedBinders (ty val : Expr) : Array Json := Id.run do
  let (tb, _) := peel false ty 10000
  let (vb, vrest) := peel true val tb.size
  let (tb, trest) := peel false ty vb.size
  let mut out := #[]
  for k in [0:vb.size] do
    if !mentioned vb vrest k && !mentioned tb trest k then
      out := out.push (Json.arr #[toJson k, Json.str tb[k]!.1.toString, Json.str (biTag tb[k]!.2.1)])
  return out

elab "#cascadelab_trace" : command => do
  let env ← getEnv
  let roots ← rootsFromEnv
  let some out ← IO.getEnv "CASCADELAB_OUT" | throwError "CASCADELAB_OUT unset"
  let inRoots (m : Name) := roots.any (·.isPrefixOf m)
  let h ← IO.FS.Handle.mk out IO.FS.Mode.write
  let withTree := ((← IO.getEnv "CASCADELAB_STREE").getD "") == "1"
  let piCache ← IO.mkRef ({} : Std.HashMap Name (Array BinderInfo))
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if inRoots m then
      let imps := env.header.moduleData[i]!.imports.map (·.module.toString)
      h.putStrLn ("{\"record\":\"module\",\"module\":" ++ jstr m.toString ++ ",\"imports\":[" ++
        ",".intercalate (imps.toList.map jstr) ++ "]}")
  for (c, ci) in env.constants.toList do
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
        (if isPrivateName c then ",\"private\":true,\"user_name\":" ++ jstr user.toString else "") ++
        (← if withTree then do
              let budget ← IO.mkRef 4000
              let t ← stree env piCache budget ci.type
              let trunc := (← budget.get) == 0
              let un := match ci with
                | .thmInfo v => unusedBinders v.type v.value
                | _ => #[]
              pure (",\"stree\":" ++ t.compress ++ (if trunc then ",\"stree_truncated\":true" else "") ++
                ",\"unused\":" ++ (Json.arr un).compress)
            else pure "") ++ "}")
      n := n + 1
  h.flush
  logInfo m!"cascadelab trace: {n} declarations"

#cascadelab_trace
