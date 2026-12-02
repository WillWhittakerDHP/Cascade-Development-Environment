import Cascade.Cases
open Lean Elab Command

/-! Print every declaration of the candidate library (module, name, kind), one per line, for comparisons of
declaration sets between builds.
Run: `lake env lean scripts/DeclNames.lean > decls.tsv` -/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [`Cascade, `Inquiry, `Prep, `Reduce, `Ops, `Combined, `Form, `Organization, `BookI, `BookII]
  let mut out : Array String := #[]
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if roots.any (·.isPrefixOf m) then
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
          | .ctorInfo _ => "ctor" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
          | .recInfo _ => "rec" | .quotInfo _ => "quot"
        out := out.push s!"{m}\t{c}\t{kind}"
    | none => pure ()
  IO.println (String.intercalate "\n" (out.qsort (· < ·)).toList)
