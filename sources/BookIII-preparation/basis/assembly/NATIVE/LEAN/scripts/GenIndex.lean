import BookII
open Lean Elab Command

/-! Generate the declaration index of the two books: for every library module that `BookII` reaches
(this includes everything `BookI` reaches), every theorem, definition, inductive type and opaque
constant, with its module and the first line of its docstring.

`lake env lean scripts/GenIndex.lean > index.tsv` -/

def libraryRoots : List Name := [`Cascade, `Inquiry, `Prep, `Reduce, `Ops, `Combined, `Form, `Organization,
  `BookI, `BookII]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if libraryRoots.any (·.isPrefixOf m) then
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
          | .ctorInfo _ => "ctor" | .opaqueInfo _ => "opaque" | _ => "other"
        if kind == "ctor" || kind == "other" then continue
        let doc ← findDocString? env c
        let d := ((doc.getD "").splitOn "\n").head!.replace "\t" " "
        out := out.push s!"{m}\t{kind}\t{c}\t{d}"
    | none => pure ()
  IO.println (String.intercalate "\n" (out.qsort (· < ·)).toList)
