import Cascade.Cases
import Lean

/-!
# `scripts/DeclMap.lean` — the declarations of the compiled library

Elaborating this file writes `.lake/DECLS.jsonl`: one JSON object per
declaration of the library (modules under `Cascade`, `Inquiry`, `Prep`, `Reduce`, `Ops`,
`Combined`, `Form`, `Organization`, `BookI`, `BookII`), with its name, kind, module, whether its type is a proposition, the hash of its
type and the pretty-printed type.  Internal names (auxiliary definitions, equation lemmas, matchers)
are skipped.  Axioms and `sorry` are checked by `Audit`, not here.  Run from `LEAN/` after `lake build`:
`lake env lean scripts/DeclMap.lean`.
-/

open Lean Meta Elab Command

def roots : List Name := [`Cascade, `Inquiry, `Prep, `Reduce, `Ops, `Combined, `Form, `Organization, `BookI, `BookII]

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

def jsonStr (s : String) : String := (Json.str s).compress

elab "#write_decls" : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if !(roots.any (·.isPrefixOf m)) then continue
      let ty ← liftTermElabM (do
        let fmt ← withOptions (fun o => (o.set `format.width (100 : Nat)).set `pp.fullNames true) (ppExpr ci.type)
        pure (toString fmt))
      let isProp ← liftTermElabM (do
        try pure (← isProp ci.type) catch _ => pure false)
      let line := "{" ++ s!"\"name\":{jsonStr c.toString},\"kind\":{jsonStr (kindOf ci)},\"module\":{jsonStr m.toString}," ++
        s!"\"prop\":{isProp},\"typeHash\":{jsonStr (toString (hash ci.type))},\"type\":{jsonStr ty}" ++ "}"
      lines := lines.push line
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile ".lake/DECLS.jsonl" ("\n".intercalate sorted.toList ++ "\n")
  logInfo m!"wrote {sorted.size} declarations"

#write_decls
