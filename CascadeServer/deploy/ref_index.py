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
    decls, modules = [], {}
    for line in Path(trace).read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        kind = r.pop("record")
        if kind == "module":
            c = classes.get(r["module"], {})
            modules[r["module"]] = {"imports": r["imports"], "layer": c.get("layer"), "role": c.get("role"),
                                    "book": c.get("book")}
        else:
            r["aux"] = is_aux(r["name"])
            decls.append(r)
    for d in decls:
        m = modules.get(d["module"], {})
        d["layer"], d["book"] = m.get("layer"), m.get("book")
    decls.sort(key=lambda d: d["name"])
    with open(out / "references.jsonl", "w", encoding="utf-8") as f:
        for d in decls:
            f.write(json.dumps(d, ensure_ascii=False) + "\n")
    (out / "modules.json").write_text(json.dumps(modules, indent=1, sort_keys=True) + "\n")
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
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "scope": "every declaration of the build's own library modules: statement, docstring, direct references of "
                 "the type and of the value (theorem proofs, definition bodies, opaque values) with internal "
                 "auxiliaries expanded, and the compiled import graph. Mathlib declarations are referenced, not indexed.",
    }
    (out / "META.json").write_text(json.dumps(meta, indent=1) + "\n")
    print(json.dumps({k: meta[k] for k in ("declarations", "auxiliaries", "modules")}))


# DeclTrace (CascadeLab 1.9.0) skips every name with an internal component, which drops private declarations although
# other declarations' proofs refer to them ("private:<name>"). Without them a used_by answer would stop at a private
# lemma. This supplement runs after DeclTrace's own command, with DeclTrace's own `refsOf`, `kindOf` and `jstr`, and
# appends a record for each private constant of the library (private auxiliaries included; the gateway looks
# through those). Remove it once DeclTrace itself records private declarations.
PRIVATE_SUPPLEMENT = r"""

elab "#cascade_private_trace" : command => do
  let env ← getEnv
  let roots ← rootsFromEnv
  let some out ← IO.getEnv "CASCADELAB_OUT" | throwError "CASCADELAB_OUT unset"
  let h ← IO.FS.Handle.mk out IO.FS.Mode.append
  let mut n : Nat := 0
  for (c, ci) in env.constants.toList do
    if !isPrivateName c then continue
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if !roots.any (·.isPrefixOf m) then continue
      let doc ← liftCoreM (findDocString? env c)
      let d := ((doc.getD "").splitOn "\n").head!
      let ty ← liftTermElabM (do
        let fmt ← withOptions (fun o => (o.set `format.width (100 : Nat)).set `pp.fullNames true) (ppExpr ci.type)
        pure (toString fmt))
      let tr ← refsOf env ci.type c
      let vr ← match ci.value? (allowOpaque := true) with
        | some v => do pure (some (← refsOf env v c))
        | none => pure none
      let arr (xs : Array Name) := "[" ++ ",".intercalate (xs.toList.map nameJ) ++ "]"
      let vj := match vr with | some xs => arr xs | none => "null"
      h.putStrLn ("{\"record\":\"decl\",\"name\":" ++ jstr c.toString ++ ",\"kind\":" ++ jstr (kindOf ci) ++
        ",\"module\":" ++ jstr m.toString ++ ",\"private\":true,\"type\":" ++ jstr ty ++ ",\"doc\":" ++ jstr d ++
        ",\"type_refs\":" ++ arr tr ++ ",\"value_refs\":" ++ vj ++ "}")
      n := n + 1
  h.flush
  logInfo m!"cascade private trace: {n} declarations"

#cascade_private_trace
"""


def prepare(project, work):
    """The build's own library modules, exactly as compiled (the executables' Main/Docs and bench define `main` and
    are excluded, as in the declaration index above), imported ahead of DeclTrace's body; and their roots."""
    lib, work = Path(project) / ".lake" / "build" / "lib" / "lean", Path(work)
    rels = [p.relative_to(lib).with_suffix("") for p in lib.rglob("*.olean")]
    mods = sorted(".".join(r.parts) for r in rels if r.parts[0] not in ("Main", "Docs", "bench"))
    if not mods:
        raise SystemExit(f"no compiled modules under {lib}")
    (work / "Trace.lean").write_text("".join(f"import {m}\n" for m in mods) + "import Lean\n" +
                                     (work / "DeclTrace.body.lean").read_text() + PRIVATE_SUPPLEMENT)
    (work / "roots.txt").write_text(",".join(sorted({m.split(".")[0] for m in mods})))


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--prepare":
        prepare(*sys.argv[2:])
        sys.exit(0)
    if len(sys.argv) != 6:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
