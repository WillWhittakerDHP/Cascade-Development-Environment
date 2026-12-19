import Cascade.Answer.Which
/-! CE-22 VC2: measured import closure of `Cascade.Answer.Which` (module names in the environment
whose root is a Cascade-package root, i.e. not Mathlib / Lean / Init / Std / Batteries / Aesop etc.). -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := env.header.moduleNames
  let roots := #[`Cascade, `Inquiry, `Prep, `Reduce, `Ops, `Organization, `Form, `Combined, `BookI, `BookII]
  let own := ns.filter fun m => roots.contains m.getRoot
  IO.println s!"all modules: {ns.size}; Cascade-package modules: {own.size}"
  IO.println s!"{own.toList}"
