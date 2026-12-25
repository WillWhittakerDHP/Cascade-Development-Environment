import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map fun s => ({module := s.toName} : Import)
  let env ← importModules mods {} (trustLevel := 1024) (loadExts := false)
  for m in env.header.moduleNames do IO.println m
