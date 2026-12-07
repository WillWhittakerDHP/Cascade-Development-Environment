"""Generate a source-bound directory of an assembly's mathematics (default: the selected foundation, e.g. N-r2).

What is generated, and from what (nothing is inferred or proposed here):
  decls.jsonl     one line per non-internal declaration under the assembly's library roots:
                  name, kind, module, prop, typeHash, pretty type   — N's own `LEAN/scripts/DeclMap.lean` (for N)
                  line, end_line, first docstring line, DIRECT constant references of the type and of the value
                  (definition body / proof term / opaque value; internal auxiliaries expanded through)
                                                                    — the Lab's `DeclTrace` (same compiled env)
                  source path and its manifest SHA-256; module layer/role/book from `META/modules.toml`
  modules.json    layer, role, book tag, compiled imports, declaration count, chapters citing it (N's own rule)
  citations.jsonl every backticked qualified library name in the book text, with file, line, section, and what
                  it resolves to (declaration | module | unresolved) — N's own `tools/docslib.qualified_tokens`
  entrypoints.json executables from `lakefile.toml`; Lab instruments that call N
  META.json       the identity the index is bound to: native manifest digest, archive identity (if the manifest
                  is N's), Lean version+commit, package pins, digests of every generator input and output file,
                  coverage notes, and the check of N's own `BOOK/INDEX.md` against a recomputation by N's rule.

Kinds of relationship kept apart: a string match is only a search hit; a book citation is what the text names; a
reference in `type_refs`/`value_refs` is a mechanical fact about the compiled term (the proof of X mentions Y);
a formal theorem relating X and Y is a declaration you must open; a conceptual relationship is a human proposal
(an inheritance trace with a status).  An import or a similar name is never an inheritance.

The index lives OUTSIDE the canonical source tree (`$CASCADELAB_WORK/directory/<assembly>-<digest16>/`).  A
foundation's own index is a `native` assembly named by its foundation id (N, N-r2, ...): indexes of different
foundations never share a directory, and queries read the selected foundation's index only.  ("N" in the helper
names below denotes whichever native foundation is selected.)
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import types
from pathlib import Path

from .. import LAB_ID, LEAN_COMMIT
from .. import env, foundation

SCHEMA = "CASCADELAB-DIRECTORY-1"
N_ROOTS = ["Cascade", "Inquiry", "Prep", "Reduce", "Ops", "Combined", "Form", "Organization", "BookI", "BookII", "Audit"]
EXE_ROOTS_EXCLUDED = ["Main", "Docs"]     # executables: both define `main`, cannot be imported together
BODY = Path(__file__).resolve().parent / "DeclTrace.body.lean"
import re as _re
AUX_LIKE = _re.compile(r"\.(eq_\d+|eq_def|match_\d+(_\d+)?|proof_\d+|injEq|inj|sizeOf_spec|noConfusion\w*|rec|recOn|casesOn|below|brecOn|ibelow|binductionOn|mk\.inj\w*)$")


def sha_file(p):
    return env.sha256_file(p)


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def meta_digest(meta):
    """Digest over every META field (status, identities, coverage, file digests).  Like the ledger chain, this
    detects edits; a consistently re-hashed forgery is caught only by `dir check --deep` (regeneration)."""
    return sha_bytes(json.dumps({k: v for k, v in meta.items() if k != "meta_sha256"}, sort_keys=True).encode())


def native_ids():
    """Assembly ids reserved for foundations' own (native) indexes: every registered foundation and the selected one."""
    ids = {foundation.current()["id"], "N"}
    fnd = foundation.resolver()
    if fnd:
        ids |= set(fnd.load(foundation.REPO)["foundations"])
    return ids


def is_native(meta):
    """A foundation's own index (CascadeLab 1.1.0 marks it; a 1.0.0 index of id N is native too)."""
    a = meta.get("assembly", {})
    return a.get("kind") == "native" or (a.get("kind") is None and a.get("id") == "N")


def directory_root():
    return env.work_dir() / "directory"


def manifest_map(n_root):
    """{relative path under NATIVE: sha256} from N's own manifest."""
    out = {}
    for line in (Path(n_root) / "NATIVE_MANIFEST.sha256").read_text().splitlines():
        if line.strip():
            h, p = line.split(None, 1)
            out[p.strip().lstrip("*").removeprefix("./")] = h
    return out


def compiler_identity():
    b = env.lean_bin_dir()
    if not b:
        raise SystemExit(f"no pinned Lean {env.expected_lean()['version']} found (run `bin/cascadelab up`)")
    v = subprocess.run([str(b / "lean"), "--version"], capture_output=True, text=True).stdout.strip()
    g = subprocess.run([str(b / "lean"), "--githash"], capture_output=True, text=True).stdout.strip()
    return {"lean_version": v, "lean_commit": g}


def pins(lean_dir):
    lm = json.loads((Path(lean_dir) / "lake-manifest.json").read_text())
    return [{"name": p["name"], "url": p.get("url"), "rev": p.get("rev")} for p in lm.get("packages", [])]


def lean_path(lean_dir, extra=()):
    p = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=str(lean_dir), capture_output=True, text=True,
                       env=env.tool_env(), timeout=600)
    if p.returncode != 0:
        raise SystemExit("cannot obtain LEAN_PATH from lake: " + p.stderr[-300:])
    return os.pathsep.join([*map(str, extra), p.stdout.strip()])


def run_lean(file, cwd, lp, extra_env=None, timeout=1800):
    e = env.tool_env()
    e["LEAN_PATH"] = lp
    e.update(extra_env or {})
    p = subprocess.run([str(env.lean_bin_dir() / "lean"), str(file)], cwd=str(cwd), capture_output=True, text=True,
                       env=e, timeout=timeout)
    if p.returncode != 0:
        raise SystemExit(f"lean {Path(file).name} failed (exit {p.returncode}): {(p.stdout + p.stderr)[-800:]}")
    return p.stdout


def run_trace(modules, roots, lp, workdir):
    src = "".join(f"import {m}\n" for m in modules) + "import Lean\n" + BODY.read_text()
    f = Path(workdir) / "CascadeLabDeclTrace.lean"
    f.write_text(src)
    out = Path(workdir) / "trace.jsonl"
    run_lean(f, workdir, lp, {"CASCADELAB_ROOTS": ",".join(roots), "CASCADELAB_OUT": str(out)})
    decls, mods = {}, {}
    for line in out.read_text().splitlines():
        r = json.loads(line)
        if r.pop("record") == "decl":
            decls[r["name"]] = r
        else:
            mods[r["module"]] = r["imports"]
    return decls, mods, sha_bytes(src.encode())


def exec_verified(path, want_sha, name, preload=None):
    """Execute a verified Python source file in memory (no import machinery, so no pycache is read or written)."""
    raw = Path(path).read_bytes()
    if sha_bytes(raw) != want_sha:
        raise SystemExit(f"{path} does not match N's manifest")
    m = types.ModuleType(name)
    m.__file__ = str(path)
    saved = dict(sys.modules)
    sys.modules.update(preload or {})
    old_path = list(sys.path)
    try:
        exec(compile(raw, str(path), "exec"), m.__dict__)
    finally:
        sys.path[:] = old_path
        for k in list(sys.modules):
            if k not in saved:
                del sys.modules[k]
    return m


def book_label(rel):
    return {"BOOK/BookI.md": "I", "BOOK/BookII.md": "II"}.get(rel)


def citations(n_native, decls, modules, docslib):
    """Every backticked qualified library name in N's Markdown, located and resolved."""
    import re
    out, unresolved = [], {}
    head = re.compile(r"^(#{1,4})\s+(.*)$")
    secno = re.compile(r"^(\d+(?:\.\d+)?)\.?\s")
    for f in sorted(Path(n_native).rglob("*.md")):
        rel = str(f.relative_to(n_native))
        book = book_label(rel)
        h2 = h3 = None
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            m = head.match(line)
            if m:
                lvl, title = len(m.group(1)), m.group(2).strip()
                if lvl <= 2:
                    h2, h3 = title, None
                elif lvl == 3:
                    h3 = title
            for tok in docslib.qualified_tokens(line):
                if tok in decls:
                    what, mod = "declaration", decls[tok]["module"]
                elif tok in modules:
                    what, mod = "module", tok
                else:
                    what, mod = "unresolved", None
                    unresolved.setdefault(tok, []).append(f"{rel}:{i}")
                n2, n3 = secno.match(h2 or ""), secno.match(h3 or "")
                chapter = f"{book} §{n2.group(1)}" if book and n2 else (f"{book}: {h2}" if book else f"{rel}: {h2}")
                pos = f"{book} §{n3.group(1)}" if book and n3 else None
                out.append({"file": "NATIVE/" + rel, "line": i, "section": chapter, "token": tok, "resolves_to": what,
                            "module": mod, "subsection_by_position": pos,
                            "label_note": "section = chapter (N's own citation rule); subsection_by_position is only the "
                                          "nearest preceding ### heading (chapter-end lists fall under the last one)"})
    return out, unresolved


def index_md_check(n_native, gen_docs, decls_declmap, graph, docslib):
    """Recompute N's INDEX.md 'cited in' and declaration-count columns by N's own functions and compare with the
    shipped INDEX.md (a source-vs-generated mismatch check)."""
    import re
    R = types.SimpleNamespace(root=Path(n_native), graph=lambda: graph)
    where, _ = gen_docs.citations(R, decls_declmap)
    count = {}
    for n, d in decls_declmap.items():
        if not docslib.is_aux(n):
            count[d["module"]] = count.get(d["module"], 0) + 1
    shipped = {}
    for line in (Path(n_native) / "BOOK" / "INDEX.md").read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\| `([^`]+)` \| .* \| (\d+) \| ([^|]*) \|$", line)
        if m:
            shipped[m.group(1)] = (int(m.group(2)), m.group(3).strip())
    mism = []
    for mod, (cnt, cited) in shipped.items():
        mine = (count.get(mod, 0), ", ".join(where.get(mod, [])))
        if (cnt, cited) != mine:
            mism.append({"module": mod, "INDEX.md": [cnt, cited], "recomputed": list(mine)})
    return {"rule": "N tools/gen_docs.py citations() + docslib.is_aux, executed from verified source",
            "modules_compared": len(shipped), "agrees": not mism, "mismatches": mism[:50]}, where


def build_n(n_root=None, out=None, force=False, register=True):
    """Build the directory of the selected foundation.  Refuses if its bytes do not verify as that foundation."""
    fc = foundation.current()
    n_root = Path(n_root) if n_root else env.n_root()
    v = env.verify_n(n_root)
    if not v["ok"]:
        raise SystemExit(f"{fc['id']} at {n_root} does not verify against its exact manifest; no index is built from it")
    man_sha = sha_file(n_root / "NATIVE_MANIFEST.sha256")
    mm = manifest_map(n_root)
    native, lean_dir = n_root / "NATIVE", n_root / "NATIVE" / "LEAN"
    out = Path(out) if out else directory_root() / f"{fc['id']}-{man_sha[:16]}"
    if out.exists() and (out / "META.json").exists() and not force:
        return {"index": str(out), "status": "exists (use --force to regenerate)"}
    comp = compiler_identity()
    # Source text comes from the verified scratch copy; compiled modules from where they were built: the scratch
    # project, or (inside a research-server job) the server's compiled build of this same foundation.
    compiled = env.server_build() or lean_dir
    lp = lean_path(compiled)
    mods_toml = tomllib.loads((lean_dir / "META" / "modules.toml").read_text())
    built = [m for m in mods_toml if Path(compiled, ".lake", "build", "lib", "lean", *m.split(".")).with_suffix(".olean").exists()]
    not_built = [m for m in mods_toml if m not in built]
    importable = [m for m in built if m not in EXE_ROOTS_EXCLUDED]
    docslib = exec_verified(native / "tools" / "docslib.py", mm["tools/docslib.py"], "n_docslib")
    gen_docs = exec_verified(native / "tools" / "gen_docs.py", mm["tools/gen_docs.py"], "n_gen_docs",
                             preload={"docslib": docslib})
    with tempfile.TemporaryDirectory() as td:
        (Path(td) / ".lake").mkdir()
        run_lean(lean_dir / "scripts" / "DeclMap.lean", td, lp)              # N's own script, writes ./.lake/DECLS.jsonl
        dm = {json.loads(x)["name"]: json.loads(x) for x in (Path(td) / ".lake" / "DECLS.jsonl").read_text().splitlines() if x}
        tr, graph, trace_src_sha = run_trace(importable, N_ROOTS, lp, td)
    idx_check, where = index_md_check(native, gen_docs, dm, graph, docslib)
    decls, disagree = {}, []
    for name, t in tr.items():
        d = dm.get(name)
        if d and (d["typeHash"] != t["typeHash"] or d["kind"] != t["kind"] or d["module"] != t["module"]):
            disagree.append(name)
        rel = "LEAN/" + t["module"].replace(".", "/") + ".lean"
        meta = mods_toml.get(t["module"], {})
        decls[name] = {"name": name, "kind": t["kind"], "module": t["module"], "prop": t["prop"],
                       "typeHash": t["typeHash"], "type": (d or t)["type"], "line": t["line"], "end_line": t["end_line"],
                       "path": "NATIVE/" + rel, "source_sha256": mm.get(rel), "doc": t["doc"],
                       "type_refs": t["type_refs"], "value_refs": t["value_refs"],
                       "value_available": t["value_refs"] is not None, "in_declmap": d is not None,
                       "layer": meta.get("layer"), "book": meta.get("book"),
                       "typeSha256": sha_bytes(t["type"].encode()),
                       # N's is_aux on the user name: a private constant's `.0.` would otherwise count as generated
                       "aux": bool(docslib.is_aux(t.get("user_name") or name)),
                       **({"private": True, "user_name": t["user_name"]} if t.get("private") else {})}
    cites, unresolved = citations(native, decls, set(mods_toml) | set(graph), docslib)
    modules = {}
    for m, meta in mods_toml.items():
        modules[m] = {"layer": meta.get("layer"), "role": meta.get("role"), "book": meta.get("book"),
                      "imports": graph.get(m), "compiled": m in built, "indexed": m in graph,
                      "declarations": sum(1 for d in decls.values() if d["module"] == m),
                      "cited_in": where.get(m, []), "path": "NATIVE/LEAN/" + m.replace(".", "/") + ".lean",
                      "source_sha256": mm.get("LEAN/" + m.replace(".", "/") + ".lean")}
    lake = tomllib.loads((lean_dir / "lakefile.toml").read_text())
    from ..registry import CAPABILITIES
    entry = {"executables": [{"name": x["name"], "root": x.get("root"), "kind": "lean_exe (lakefile.toml)"} for x in lake.get("lean_exe", [])],
             "libraries": [{"name": x["name"], "roots": x.get("roots"), "globs": x.get("globs")} for x in lake.get("lean_lib", [])],
             "lab_instruments": [{"name": c["name"], "entry": c["entry"], "lean_boundary": c["lean_boundary"]}
                                 for c in CAPABILITIES if c["lean_boundary"] not in ("-", "none")]}
    meta = {"schema": SCHEMA, "assembly": {"id": fc["id"], "kind": "native",
                                           "status": "adopted" if fc.get("is_adopted") else "canonical",
                                           "standing": fc.get("standing"), "label": fc["label"]},
            "source": {"foundation": fc["id"], "native_manifest_sha256": man_sha, "files": v["checked"],
                       "archive_sha256": fc["archive_sha256"], "receipt": fc.get("receipt")},
            "compiler": comp, "compiler_matches_lab_pin": comp["lean_commit"] == env.expected_lean()["commit"],
            "packages": pins(lean_dir), "lake_manifest_sha256": sha_file(lean_dir / "lake-manifest.json"),
            "generators": {"declmap": {"path": "NATIVE/LEAN/scripts/DeclMap.lean", "sha256": mm["LEAN/scripts/DeclMap.lean"]},
                           "modules_toml": {"path": "NATIVE/LEAN/META/modules.toml", "sha256": mm["LEAN/META/modules.toml"]},
                           "docslib": mm["tools/docslib.py"], "gen_docs": mm["tools/gen_docs.py"],
                           "lab_trace_lean_sha256": trace_src_sha, "lab_trace_body_sha256": sha_file(BODY), "lab": LAB_ID},
            "coverage": {"declarations": len(decls), "declmap_declarations": len(dm),
                         "declmap_missing_from_trace": sorted(set(dm) - set(tr))[:20],
                         "trace_only_modules": sorted({tr[n]["module"] for n in set(tr) - set(dm)}),
                         "declmap_trace_disagreements": disagree[:20],
                         "modules_toml": len(mods_toml), "modules_not_compiled": not_built,
                         "executable_roots_not_imported": EXE_ROOTS_EXCLUDED,
                         "without_value": sum(1 for d in decls.values() if not d["value_available"]),
                         "references": "DIRECT constants of the type and of the value/proof term (opaque values "
                                       "included); generated auxiliaries (matchers, _proof_n, _f, ...) expanded; "
                                       "private declarations recorded under their constant names; not transitive; not an axiom audit (use the Lab `lean` runner "
                                       "or N's Audit)",
                         "citations": len(cites), "book_tokens_unresolved": dict(list(unresolved.items())[:50])},
            "index_md_check": idx_check}
    out.mkdir(parents=True, exist_ok=True)
    files = {"decls.jsonl": "".join(json.dumps(decls[n], ensure_ascii=False) + "\n" for n in sorted(decls)),
             "modules.json": json.dumps(modules, indent=0, ensure_ascii=False),
             "citations.jsonl": "".join(json.dumps(c, ensure_ascii=False) + "\n" for c in cites),
             "entrypoints.json": json.dumps(entry, indent=1)}
    for k, s in files.items():
        (out / k).write_text(s, encoding="utf-8")
    meta["files"] = {k: sha_file(out / k) for k in files}
    meta["index_sha256"] = sha_bytes(json.dumps(meta["files"], sort_keys=True).encode())
    meta["meta_sha256"] = meta_digest(meta)
    (out / "META.json").write_text(json.dumps(meta, indent=1, ensure_ascii=False))
    if register:
        _register(out, meta)
    return {"index": str(out), "declarations": len(decls), "modules": len(modules), "citations": len(cites),
            "index_md_check_agrees": idx_check["agrees"], "declmap_trace_disagreements": len(disagree)}


def tree_identity(root, files):
    """A later assembly's source identity: SHA-256 over (relative path, file SHA-256) of its listed sources."""
    rows = sorted((str(Path(f).relative_to(root)), sha_file(f)) for f in files)
    return sha_bytes(json.dumps(rows).encode()), rows


def build_assembly(assembly_id, status, source_root, modules, roots, olean_dir, out=None, label=None, force=False,
                   register=True):
    """Index a LATER, separately identified assembly (e.g. a provisional Book III draft) compiled against N.
    `modules`: its module names; `olean_dir`: where their .olean files are; sources: `source_root/<Module>.lean`."""
    if status not in ("canonical", "provisional"):
        raise SystemExit("status must be canonical or provisional")
    if assembly_id in native_ids():
        raise SystemExit(f"assembly id {assembly_id} is reserved for a foundation's own index")
    source_root = Path(source_root).resolve()
    files = [source_root / (m.replace(".", "/") + ".lean") for m in modules]
    missing = [str(f) for f in files if not f.exists()]
    if missing:
        raise SystemExit(f"sources missing: {missing}")
    sid, rows = tree_identity(source_root, files)
    n_root = env.n_root()
    nv = env.verify_n(n_root)
    if not nv["ok"]:
        raise SystemExit(f"the foundation this assembly builds on ({foundation.current()['id']}) does not verify")
    out = Path(out) if out else directory_root() / f"{assembly_id}-{sid[:16]}"
    if out.exists() and (out / "META.json").exists() and not force:
        return {"index": str(out), "status": "exists (use --force to regenerate)"}
    lp = lean_path(env.server_build() or n_root / "NATIVE" / "LEAN", extra=[olean_dir])
    with tempfile.TemporaryDirectory() as td:
        tr, graph, trace_src_sha = run_trace(modules, roots, lp, td)
    rowsha = dict(rows)
    decls = {}
    for name, t in tr.items():
        rel = t["module"].replace(".", "/") + ".lean"
        decls[name] = dict(t, path=rel, source_sha256=rowsha.get(rel), value_available=t["value_refs"] is not None,
                           in_declmap=False, layer=None, book=assembly_id, typeSha256=sha_bytes(t["type"].encode()),
                           aux=bool(AUX_LIKE.search(name)))
    modules_out = {m: {"layer": None, "role": None, "book": assembly_id, "imports": graph.get(m), "compiled": True,
                       "indexed": m in graph, "declarations": sum(1 for d in decls.values() if d["module"] == m),
                       "cited_in": [], "path": m.replace(".", "/") + ".lean",
                       "source_sha256": rowsha.get(m.replace(".", "/") + ".lean")} for m in modules}
    meta = {"schema": SCHEMA, "assembly": {"id": assembly_id, "status": status, "label": label or assembly_id},
            "source": {"tree_sha256": sid, "root_hint": source_root.name, "files": rows, "modules": modules},
            "builds_on": {"foundation": foundation.current()["id"],
                          "native_manifest_sha256": sha_file(n_root / "NATIVE_MANIFEST.sha256")},
            "compiler": compiler_identity(), "packages": pins(n_root / "NATIVE" / "LEAN"),
            "lake_manifest_sha256": sha_file(n_root / "NATIVE" / "LEAN" / "lake-manifest.json"),
            "generators": {"lab_trace_lean_sha256": trace_src_sha, "lab_trace_body_sha256": sha_file(BODY), "lab": LAB_ID},
            "coverage": {"declarations": len(decls), "roots": roots,
                         "references": "DIRECT constants of type and value/proof term; see the foundation index META"}}
    out.mkdir(parents=True, exist_ok=True)
    files = {"decls.jsonl": "".join(json.dumps(decls[n], ensure_ascii=False) + "\n" for n in sorted(decls)),
             "modules.json": json.dumps(modules_out, indent=0), "citations.jsonl": "", "entrypoints.json": "{}"}
    for k, s in files.items():
        (out / k).write_text(s, encoding="utf-8")
    meta["files"] = {k: sha_file(out / k) for k in files}
    meta["index_sha256"] = sha_bytes(json.dumps(meta["files"], sort_keys=True).encode())
    meta["meta_sha256"] = meta_digest(meta)
    (out / "META.json").write_text(json.dumps(meta, indent=1))
    if register:
        _register(out, meta, source_root)
    return {"index": str(out), "assembly": assembly_id, "status": status, "declarations": len(decls)}


def _register(out, meta, source_root=None):
    reg = directory_root() / "ASSEMBLIES.json"
    reg.parent.mkdir(parents=True, exist_ok=True)
    R = json.loads(reg.read_text()) if reg.exists() else {"assemblies": []}
    R["assemblies"] = [a for a in R["assemblies"] if a["index"] != str(out)]
    R["assemblies"].append({"id": meta["assembly"]["id"], "status": meta["assembly"]["status"], "index": str(out),
                            "source_root": str(source_root) if source_root else None,
                            "index_sha256": meta["index_sha256"]})
    reg.write_text(json.dumps(R, indent=1))
