#!/usr/bin/env python3
"""Assemble the served reference index of one foundation build (deploy step 55; decision sheet D1, Dec 2026).

usage: ref_index.py --prepare PROJECT_DIR WORK_DIR      write WORK_DIR/Trace.lean and WORK_DIR/roots.txt
       ref_index.py TRACE.jsonl IDENTITY.json PROJECT_DIR BODY.lean OUT_DIR

TRACE.jsonl is the output of CascadeLab's DeclTrace (`CascadeLab/cascadelab/directory/DeclTrace.body.lean`) run on the
build's own modules: one record per declaration (kind, module, range, first docstring line, pretty type, type hash,
direct references of the type and of the value with internal auxiliaries expanded) and one per module (imports).
This adds the module classification from the build's own `META/modules.toml` and writes:

  references.jsonl  one declaration per line, as DeclTrace wrote it, plus `aux` (a generated auxiliary the gateway
                    expands through) and the module's layer/book
  modules.json      module → imports, layer, role, book
  structure.jsonl   per declaration, its statement tree and unused theorem binders (CASCADE-STREE-1), when the
                    extractor ran with CASCADELAB_STREE=1: the input of structural search and the sweep
  META.json         schema, build and source identity, toolchain, extractor digest, counts, generated_at

Nothing here interprets mathematics; the gateway reads these files (inspect.RefIndex) and says when it did.
"""
import hashlib
import json
import re
import sys
import time
import tomllib
from pathlib import Path

SCHEMA = "CASCADE-REF-INDEX-1"
# Lean's Name.isInternalDetail, per component: generated auxiliaries the probe expands through as well.
AUX_COMPONENT = re.compile(r"^(_|match_\d|proof_\d|eq_\d)")


def is_aux(name: str) -> bool:
    m = re.match(r"^_private\.(.+?)\.0\.(.+)$", name)
    parts = (m.group(2) if m else name).split(".")
    return any(AUX_COMPONENT.match(p) or p.isdigit() for p in parts[1:])


def sha(path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main(trace, identity, project, body, out):
    ident = json.loads(Path(identity).read_text())
    out = Path(out)
    meta_toml = Path(project) / "META" / "modules.toml"
    classes = tomllib.loads(meta_toml.read_text()) if meta_toml.exists() else {}
    decls, modules, structure = [], {}, []
    for line in Path(trace).read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        kind = r.pop("record")
        if kind == "module":
            c = classes.get(r["module"], {})
            modules[r["module"]] = {"imports": r["imports"], "layer": c.get("layer"), "role": c.get("role"),
                                    "book": c.get("book")}
        else:
            r["aux"] = is_aux(r["name"])
            if "stree" in r:
                structure.append({"name": r["name"], "stree": r.pop("stree"), "unused": r.pop("unused", []),
                                  **({"truncated": True} if r.pop("stree_truncated", False) else {})})
            decls.append(r)
    for d in decls:
        m = modules.get(d["module"], {})
        d["layer"], d["book"] = m.get("layer"), m.get("book")
    decls.sort(key=lambda d: d["name"])
    with open(out / "references.jsonl", "w", encoding="utf-8") as f:
        for d in decls:
            f.write(json.dumps(d, ensure_ascii=False) + "\n")
    (out / "modules.json").write_text(json.dumps(modules, indent=1, sort_keys=True) + "\n")
    structure.sort(key=lambda d: d["name"])
    with open(out / "structure.jsonl", "w", encoding="utf-8") as f:
        for d in structure:
            f.write(json.dumps(d, ensure_ascii=False, separators=(",", ":")) + "\n")
    meta = {
        "schema": SCHEMA,
        "build_id": ident["build_id"], "release": ident.get("release"),
        "source": {k: ident.get("source", {}).get(k) for k in ("id", "archive_sha256", "native_manifest_sha256")},
        "lean_tree_sha256": (ident.get("lean_files") or {}).get("tree_sha256"),
        "lean": ident.get("lean_version"),
        "extractor": {"file": "CascadeLab/cascadelab/directory/DeclTrace.body.lean", "sha256": sha(body),
                      "assembler": "CascadeServer/deploy/ref_index.py", "assembler_sha256": sha(__file__)},
        "modules_toml_sha256": sha(meta_toml) if meta_toml.exists() else None,
        "declarations": len(decls), "auxiliaries": sum(d["aux"] for d in decls), "modules": len(modules),
        "references_sha256": sha(out / "references.jsonl"),
        # CASCADE-STREE-1 statement trees and unused theorem binders (structure.py, sweep.py); empty when the
        # extractor ran without CASCADELAB_STREE=1
        "structure": {"schema": "CASCADE-STREE-1", "records": len(structure),
                      "truncated": sum(1 for d in structure if d.get("truncated")),
                      "sha256": sha(out / "structure.jsonl")},
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "scope": "every declaration of the build's own library modules: statement, docstring, direct references of "
                 "the type and of the value (theorem proofs, definition bodies, opaque values) with internal "
                 "auxiliaries expanded, and the compiled import graph. Mathlib declarations are referenced, not indexed.",
    }
    (out / "META.json").write_text(json.dumps(meta, indent=1) + "\n")
    print(json.dumps({k: meta[k] for k in ("declarations", "auxiliaries", "modules")}))


def prepare(project, work):
    """The build's own library modules, exactly as compiled (the executables' Main/Docs and bench define `main` and
    are excluded, as in the declaration index above), imported ahead of DeclTrace's body; and their roots."""
    lib, work = Path(project) / ".lake" / "build" / "lib" / "lean", Path(work)
    rels = [p.relative_to(lib).with_suffix("") for p in lib.rglob("*.olean")]
    mods = sorted(".".join(r.parts) for r in rels if r.parts[0] not in ("Main", "Docs", "bench"))
    if not mods:
        raise SystemExit(f"no compiled modules under {lib}")
    (work / "Trace.lean").write_text("".join(f"import {m}\n" for m in mods) + "import Lean\n" +
                                     (work / "DeclTrace.body.lean").read_text())
    (work / "roots.txt").write_text(",".join(sorted({m.split(".")[0] for m in mods})))


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--prepare":
        prepare(*sys.argv[2:])
        sys.exit(0)
    if len(sys.argv) != 6:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
