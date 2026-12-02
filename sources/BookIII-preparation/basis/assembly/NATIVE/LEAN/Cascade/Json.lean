import Cascade.Pipeline
import Lean.Data.Json

/-!
# Cascade.Json — reading the compact JSON encoding of `Input` and `Query`

Unverified adapter (syntax only): it builds the `Input` and the question that the verified
procedures receive.  Every correctness theorem is about the parsed values; the driver prints the
parsed sizes so that the parse can be audited.  Schema (also summarized in `README.md`):

* term: a natural number `d` (description literal) or `{"v": k}` (bound variable);
* formula: `"tt"`, `"ff"`, `["not",f]`, `["and",f,g]`, `["or",f,g]`, `["imp",f,g]`,
  `["denotes",t]`, `["exists",b]`, `["refIs",t,b]`, `["coref",t,u]`, `["attrIs",a,t,bool]`,
  `["constituent",X,t]`, `["member",X,t]`, `["inComponent",X,c,t]`, `["reaches",t,Y,l]`,
  `["law",i,[t,…]]`, `["allQ",κ,p]`, `["someQ",κ,p]`.
-/

namespace Cascade.Json
open Lean

def getNat (j : Json) : Except String Nat := do
  match j.getNat? with
  | .ok n => pure n
  | .error e => throw s!"expected natural number: {e} in {j.compress}"

def getArr (j : Json) : Except String (List Json) := do
  match j.getArr? with
  | .ok a => pure a.toList
  | .error e => throw s!"expected array: {e} in {j.compress.take 80}"

def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"missing field {k}"

def fieldD (j : Json) (k : String) (d : Json) : Json :=
  match j.getObjVal? k with
  | .ok v => v
  | .error _ => d

/-- Every field of the object `j` is one of `allowed`: an unknown field is an error, never ignored. -/
def checkKeys (what : String) (j : Json) (allowed : List String) : Except String Unit :=
  match j.getObj? with
  | .ok kvs =>
    match kvs.keys.find? (fun k => !allowed.contains k) with
    | some k => throw s!"{what}: unknown field '{k}' (the fields are {", ".intercalate allowed})"
    | none => pure ()
  | .error _ => throw s!"{what}: expected an object"

def parseTm (j : Json) : Except String Tm :=
  match j.getNat? with
  | .ok n => pure (.d n)
  | .error _ => do pure (.v (← getNat (← field j "v")))

partial def parseFml (j : Json) : Except String Fml := do
  match j.getStr? with
  | .ok "tt" => return .tt
  | .ok "ff" => return .ff
  | .ok s => throw s!"unknown formula {s}"
  | .error _ => pure ()
  let a ← getArr j
  match a with
  | [] => throw "empty formula"
  | h :: args =>
    let op ← match h.getStr? with | .ok s => pure s | .error e => throw e
    match op, args with
    | "not", [f] => return .not (← parseFml f)
    | "and", [f, g] => return .and (← parseFml f) (← parseFml g)
    | "or", [f, g] => return .or (← parseFml f) (← parseFml g)
    | "imp", [f, g] => return .or (.not (← parseFml f)) (← parseFml g)
    | "denotes", [t] => return .denotes (← parseTm t)
    | "exists", [b] => return .exists_ (← getNat b)
    | "refIs", [t, b] => return .refIs (← parseTm t) (← getNat b)
    | "coref", [t, u] => return .coref (← parseTm t) (← parseTm u)
    | "attrIs", [x, t, v] =>
      let vb ← match v.getBool? with | .ok b => pure b | .error e => throw e
      return .attrIs (← getNat x) (← parseTm t) vb
    | "constituent", [x, t] => return .constituent (← getNat x) (← parseTm t)
    | "member", [x, t] => return .member (← getNat x) (← parseTm t)
    | "inComponent", [x, c, t] => return .inComponent (← getNat x) (← getNat c) (← parseTm t)
    | "reaches", [t, y, l] => return .reaches (← parseTm t) (← getNat y) (← getNat l)
    | "law", [i, ts] => return .law (← getNat i) (← (← getArr ts).mapM parseTm)
    | "allQ", [k, p] => return .allQ (← parseFml k) (← parseFml p)
    | "someQ", [k, p] => return .someQ (← parseFml k) (← parseFml p)
    | _, _ => throw s!"bad formula {j.compress.take 80}"

def parseOpt (j : Json) : Except String (Option Nat) :=
  if j.isNull then pure none else do pure (some (← getNat j))

def parseOrg (j : Json) : Except String Org := do
  checkKeys "org" j ["n", "sub", "mu", "comp", "edges"]
  let n ← getNat (← field j "n")
  let subL ← (← getArr (← field j "sub")).mapM (fun x => do (← getArr x).mapM getNat)
  let muL ← (← getArr (← field j "mu")).mapM (fun x => do (← getArr x).mapM getNat)
  let compL ← (← getArr (fieldD j "comp" (Json.arr #[]))).mapM (fun x => do
    match ← getArr x with
    | [a, b, c] => pure (← getNat a, ← getNat b, ← getNat c)
    | _ => throw "comp entry must be [x,y,label]")
  let edgeL ← (← getArr (fieldD j "edges" (Json.arr #[]))).mapM (fun x => do
    match ← getArr x with
    | [a, b] => pure (← getNat a, ← getNat b)
    | _ => throw "edge must be [x,y]")
  if subL.length != n || muL.length != n then throw "sub/mu length must equal n"
  let toFin (k : Nat) : Except String (Fin n) :=
    if h : k < n then pure ⟨k, h⟩ else throw s!"blob index {k} out of range"
  let subA ← (subL.mapM (fun ys => ys.mapM toFin))
  let edges ← edgeL.mapM (fun (a, b) => do pure (← toFin a, ← toFin b))
  let subArr := subA.toArray
  let muArr := muL.toArray
  let compMap : Std.HashMap (Nat × Nat) Nat :=
    compL.foldl (fun m (a, b, c) => m.insert (a, b) c) {}
  pure { n := n
         H := { sub := fun x => subArr.getD x.val []
                comp := fun x y => compMap.getD (x.val, y.val) 0
                edge := edges }
         μ := fun x => muArr.getD x.val [] }

def parsePolicy (j : Json) : Except String (Nat × Policy) := do
  match ← getArr j with
  | [s, p] =>
    let pol ← match p.getStr? with
      | .ok "record" => pure Policy.record
      | .ok "ifDenotes" => pure Policy.ifDenotes
      | .ok "strict" => pure Policy.strict
      | _ => throw "policy must be record|ifDenotes|strict"
    pure (← getNat s, pol)
  | _ => throw "policy entry must be [source, policy]"

def parseReport (j : Json) : Except String Report := do
  checkKeys "report" j ["source", "desc", "attr", "claim"]
  let c ← match (← field j "claim").getBool? with | .ok b => pure b | .error e => throw e
  pure ⟨← getNat (fieldD j "source" (Json.num 0)), ← getNat (← field j "desc"),
    ← getNat (← field j "attr"), c⟩

def parseInput (j : Json) : Except String Input := do
  checkKeys "input" j ["nDesc", "cands", "org", "reports", "policy", "constraints", "laws"]
  let nDesc ← getNat (← field j "nDesc")
  let cands ← (← getArr (← field j "cands")).mapM (fun x => do (← getArr x).mapM parseOpt)
  let org ← parseOrg (← field j "org")
  let reports ← (← getArr (fieldD j "reports" (Json.arr #[]))).mapM parseReport
  let policy ← (← getArr (fieldD j "policy" (Json.arr #[]))).mapM parsePolicy
  let constraints ← (← getArr (fieldD j "constraints" (Json.arr #[]))).mapM parseFml
  let laws ← (← getArr (fieldD j "laws" (Json.arr #[]))).mapM (fun l => do
    checkKeys "law" l ["arity", "body"]
    pure (⟨← getNat (fieldD l "arity" (Json.num 1)), ← parseFml (← field l "body")⟩ : Law))
  pure ⟨nDesc, cands, org, reports, policy, constraints, laws⟩

/-- The settings the JSON adapter expresses: polar questions (`"kind"` absent or `"polar"`) and
`which` questions (`"kind": "which"`).  Any other kind is rejected here, at the parser boundary:
requests, stand-ins, listed organizations, presentations and joint questions are asked through
the Lean entry `Cascade.ask`.  A field the kind does not have is an error. -/
def parseQuery (j : Json) : Except String Query := do
  match (fieldD j "kind" (Json.str "polar")).getStr? with
  | .ok "polar" =>
    checkKeys "polar query" j ["name", "kind", "presup", "body"]
    pure (.polar ⟨← parseFml (fieldD j "presup" (Json.str "tt")), ← parseFml (← field j "body")⟩)
  | .ok "which" =>
    checkKeys "which query" j ["name", "kind", "qual", "body"]
    pure (.which (← parseFml (← field j "qual")) (← parseFml (← field j "body")))
  | .ok k => throw s!"the JSON adapter expresses polar and which questions only; '{k}' questions are asked through the Lean entry Cascade.ask"
  | .error e => throw s!"kind must be a string: {e}"

def ansStr : Ans → String
  | .yes => "yes" | .no => "no" | .inapplicable => "inapplicable"

def possJson (p : Poss) : Json :=
  Json.arr ((([(p.yes, Ans.yes), (p.no, .no), (p.inap, .inapplicable)].filter (·.1)).map
    (fun x => Json.str (ansStr x.2))).toArray)

def outcomeJson : Outcome → Json
  | .verdict .noAdmissible => Json.mkObj [("outcome", "noAdmissible")]
  | .verdict (.determined a) => Json.mkObj [("outcome", "determined"), ("answer", ansStr a)]
  | .verdict (.underdetermined p) =>
      Json.mkObj [("outcome", "underdetermined"), ("possible", possJson p)]
  | .unsupported r => Json.mkObj [("outcome", "unsupported"), ("reason", toString (repr r))]
  | .exhausted b i => Json.mkObj [("outcome", "exhausted"), ("stateBudget", b), ("atStep", i)]

end Cascade.Json
