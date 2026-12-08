#!/usr/bin/env python3
"""Per-declaration axioms of a Cascade build (Mode B, decision sheet D2; #251).

One line per theorem, definition, opaque constant and axiom of the build's own library modules:
`name<TAB>axioms`, the axioms sorted and comma-joined (empty when there are none). Each line is exactly what
`#print axioms name` reports (Lean's `collectAxioms`). The same extractor runs in two places, so its outputs compare:

  * deploy step 55, on each verified foundation build: the adopted build's baseline,
    $CASCADE_ROOT/shared/directory/<build_id>/axioms/{axioms.tsv,META.json};
  * release_check (sandbox/elab.py), on a release or probe checkout after a successful build. The gateway compares
    that map with the baseline of the adopted ordinary build, declaration by declaration.

usage: axiom_map.py prepare PROJECT_DIR WORK_DIR    write WORK_DIR/AxiomMap.lean and WORK_DIR/modules.txt
       axiom_map.py meta AXIOMS.tsv IDENTITY.json    print the baseline's META.json

Nothing here interprets mathematics. It lists what the kernel terms depend on.
"""
import hashlib
import json
import os
import sys
import time
from pathlib import Path

SCHEMA = "CASCADE-AXIOM-MAP-1"
EXCLUDED_ROOTS = ("Main", "Docs", "bench")          # executable roots define `main`; not library modules

BODY = r'''
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := ((← IO.FS.readFile (System.FilePath.mk (← IO.getEnv "CASCADE_AXMAP_MODULES").get!)).splitOn "\n").filter (· ≠ "")
  let own : Std.HashSet Name := mods.foldl (fun s m => s.insert m.toName) {}
  let h ← IO.FS.Handle.mk (System.FilePath.mk (← IO.getEnv "CASCADE_AXMAP_OUT").get!) IO.FS.Mode.write
  let mut n := 0
  for (c, ci) in env.constants.map₁.toList do
    if c.isInternalDetail then continue
    match ci with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ => pure ()
    | _ => continue
    let some idx := env.getModuleIdxFor? c | continue
    unless own.contains env.header.moduleNames[idx.toNat]! do continue
    let axs ← liftCoreM (collectAxioms c)
    let s := (axs.map (·.toString)).qsort (· < ·)
    h.putStrLn s!"{c}\t{",".intercalate s.toList}"
    n := n + 1
  logInfo s!"axiom map: {n} declarations"
'''


def extractor_sha256() -> str:
    return hashlib.sha256(BODY.encode()).hexdigest()


def own_modules(project: Path) -> list[str]:
    """Every module the build compiled for its own libraries (exactly the .olean files under .lake/build)."""
    lib = Path(project) / ".lake" / "build" / "lib" / "lean"
    mods = []
    for d, _, names in os.walk(lib):
        for n in names:
            if n.endswith(".olean"):
                rel = (Path(d) / n).relative_to(lib).with_suffix("")
                if rel.parts[0] not in EXCLUDED_ROOTS:
                    mods.append(".".join(rel.parts))
    return sorted(mods)


def lean_source(mods: list[str]) -> str:
    return "\n".join(["import Lean"] + [f"import {m}" for m in mods]) + "\n" + BODY


def prepare(project, work):
    mods = own_modules(Path(project))
    if not mods:
        raise SystemExit(f"no compiled modules under {project}/.lake/build/lib/lean")
    Path(work, "modules.txt").write_text("\n".join(mods) + "\n")
    Path(work, "AxiomMap.lean").write_text(lean_source(mods))
    return mods


def parse(text: str) -> dict[str, tuple[str, ...]]:
    out = {}
    for ln in text.splitlines():
        if ln:
            name, _, axs = ln.partition("\t")
            out[name] = tuple(a for a in axs.split(",") if a)
    return out


def meta(tsv, identity) -> dict:
    ident = json.loads(Path(identity).read_text())
    data = Path(tsv).read_bytes()
    return {"schema": SCHEMA, "build_id": ident.get("build_id"), "release": ident.get("release"),
            "lean": ident.get("lean_version"), "declarations": len(parse(data.decode())),
            "axioms_sha256": hashlib.sha256(data).hexdigest(), "extractor_sha256": extractor_sha256(),
            "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "scope": "theorems, definitions, opaque constants and axioms of the build's own library modules; "
                     "each line is `#print axioms` (collectAxioms) for that declaration"}


if __name__ == "__main__":
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == "prepare":
        print(len(prepare(a[1], a[2])))
    elif len(a) == 3 and a[0] == "meta":
        print(json.dumps(meta(a[1], a[2]), indent=1))
    else:
        raise SystemExit(__doc__)
