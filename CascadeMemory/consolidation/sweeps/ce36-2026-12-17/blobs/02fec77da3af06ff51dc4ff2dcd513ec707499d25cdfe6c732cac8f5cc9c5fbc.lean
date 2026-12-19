import CE22.WhichApp
import Cascade.Ask

/-! Declaration closure counter (experimenter-2): constants of the repository's own modules
(roots Cascade, Inquiry, Form, Combined, Organization, Prep, Reduce, Ops, BookI) reachable from a
start set through types and values.  `raw` counts every constant; `named` drops Lean-internal
auxiliaries (names with an internal component such as `_proof_1`, `match_1`, `_sunfold`, `eq_1`). -/

open Lean

namespace CE22.Closure

def repoRoots : List Name := [`Cascade, `Inquiry, `Form, `Combined, `Organization, `Prep, `Reduce, `Ops, `BookI]

def inRepo (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => repoRoots.contains (env.header.moduleNames[idx.toNat]!).getRoot
  | none => false

def isAux (n : Name) : Bool :=
  n.isInternal || n.components.any fun c =>
    let s := c.toString
    s.startsWith "match_" || s.startsWith "proof_" || s == "eq_1" || s == "eq_2" || s.startsWith "eq_" ||
      s == "_sunfold" || s == "_unsafe_rec"

partial def closure (env : Environment) (start : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let refs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
        for r in refs do
          if !seen.contains r then todo := r :: todo
  return seen

def report (start : List Name) : CoreM Unit := do
  let env ← getEnv
  let s := closure env start
  let repo := s.toList.filter (inRepo env)
  let named := repo.filter (fun n => !isAux n)
  let mods := (repo.filterMap fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).eraseDups
  IO.println s!"{start}: repo constants raw={repo.length} named={named.length} modules touched={mods.length}"

#eval report [`Cascade.Answer.whichExec]
#eval report [`Cascade.Answer.whichStatus_agree]
#eval report [`Cascade.Answer.Setting.which]
#eval report [`Cascade.ask_sound_which]
#eval report [`CE22.appWhich]
#eval report [`CE22.appWhich, `CE22.appWhich_sound]
#eval report [`CE22.appWhich, `CE22.appWhich_sound, `CE22.appWhich_total]
#eval report [`Cascade.askIn, `Cascade.Answer.Setting.which, `Cascade.askIn_sound]
#eval report [`Cascade.ask, `Cascade.ask_sound_which]
#eval report [`Inquiry.whichStatus, `Inquiry.whichStatus_sound]
#eval report [`Cascade.Answer.WhichCorrect]

end CE22.Closure
