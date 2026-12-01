import Lean
open Lean

/-!
# `scripts/ModGraph.lean` — the import graph Lean loads

For the root modules given on the command line (default: the entry points of the books and of the
library, and the verification target), follows the compiled module headers (`.olean`) found on the search path and
prints every reachable module — the library's, Mathlib's and Lean's alike — with its direct
imports, as tab-separated lines `module<TAB>import1,import2,…`.  The graph is the one Lean itself
loads, read from the compiled artifacts, not from the source text.

Run from `LEAN/` after `lake build`:
`lake env lean --run scripts/ModGraph.lean [Root.Module …] > graph.tsv`
-/

def defaultRoots : List Name :=
  [`BookI.Families, `BookI, `BookII, `Cascade.Public, `Cascade.Technical, `Cascade.Cases, `Audit]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := if args.isEmpty then defaultRoots else args.map String.toName
  let mut seen : NameSet := {}
  let mut rows : Array (String × String) := #[]
  let mut stack := roots.toArray
  while h : stack.size > 0 do
    let m := stack.back
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    let f ← findOLean m
    let (md, _) ← readModuleData f
    let imps := md.imports.map (·.module)
    rows := rows.push (m.toString, ",".intercalate (imps.map toString).toList)
    for i in imps do
      if !seen.contains i then stack := stack.push i
  for (m, is) in rows.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{m}\t{is}"
