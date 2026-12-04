"""Bounded lookups over source-bound directory indexes: find, show, module, uses, used-by, cites, check.

Every query first checks that each index it reads is bound to the CURRENT source (native manifest digest and its
bytes for N; the source tree digest for a later assembly), the current compiler commit and package pins, and that
the index files are unchanged.  A stale index is refused (exit 3) unless `--allow-stale`, which labels every hit.
Hits from different assemblies are never merged: the same name with a different type in two assemblies is
reported as a CONFLICT.  A search miss is only a miss of these strings in these fields — never evidence that a
notion is absent from the mathematics.
"""
import json
from pathlib import Path

from .. import env, foundation
from . import build

MATCH_RANK = {"name-exact": 0, "name-last-component": 1, "name-substring": 2, "doc-string": 3, "type-string": 4}
NOTE_FIND = ("string matches only (name/doc/type text): a hit is a lead to open, not a relationship; a miss is not "
             "evidence of absence")


class Stale(SystemExit):
    pass


class Index:
    def __init__(self, d):
        self.dir = Path(d)
        self.meta = json.loads((self.dir / "META.json").read_text())
        self.id = self.meta["assembly"]["id"]
        self.status = self.meta["assembly"]["status"]
        self.native = build.is_native(self.meta)
        self._decls = self._mods = self._cites = None

    @property
    def decls(self):
        if self._decls is None:
            self._decls = {}
            with open(self.dir / "decls.jsonl", encoding="utf-8") as f:
                for line in f:
                    d = json.loads(line)
                    self._decls[d["name"]] = d
        return self._decls

    @property
    def modules(self):
        if self._mods is None:
            self._mods = json.loads((self.dir / "modules.json").read_text())
        return self._mods

    @property
    def cites(self):
        if self._cites is None:
            with open(self.dir / "citations.jsonl", encoding="utf-8") as f:
                self._cites = [json.loads(x) for x in f if x.strip()]
        return self._cites


def check(index, n_root=None, source_root=None, deep=False):
    """Is this index bound to the source and toolchain present now?  Returns {fresh, problems}.
    `deep` (N only): regenerate the index from the verified source in a scratch directory and compare every file —
    the only check that also catches a consistently re-hashed forgery of the index."""
    ix = index if isinstance(index, Index) else Index(index)
    m, probs = ix.meta, []
    if m.get("schema") != build.SCHEMA:
        probs.append(f"index schema {m.get('schema')} is not {build.SCHEMA}")
    if m.get("meta_sha256") != build.meta_digest(m):
        probs.append("META.json was edited (its own digest does not match)")
    for k, want in m.get("files", {}).items():
        p = ix.dir / k
        if not p.exists() or build.sha_file(p) != want:
            probs.append(f"index file {k} changed or missing")
    try:
        comp = build.compiler_identity()
        if comp["lean_commit"] != m["compiler"]["lean_commit"]:
            probs.append(f"compiler commit {comp['lean_commit'][:12]} ≠ index {m['compiler']['lean_commit'][:12]}")
    except SystemExit as e:
        probs.append(f"compiler unavailable: {e}")
    n_root = Path(n_root) if n_root else env.n_root()
    lean_dir = n_root / "NATIVE" / "LEAN"
    fid = foundation.current()["id"]
    if ix.native:
        man = n_root / "NATIVE_MANIFEST.sha256"
        if ix.id != fid:
            probs.append(f"index of foundation {ix.id}, but {fid} is selected (select --foundation {ix.id} to use it)")
        if not man.exists():
            probs.append(f"no {fid} source present")
        else:
            got = build.sha_file(man)
            if got != m["source"]["native_manifest_sha256"]:
                probs.append(f"native manifest {got[:16]}… ≠ index {m['source']['native_manifest_sha256'][:16]}… "
                             "(a different source: select its foundation, or regenerate with `dir build`)")
            elif not env.verify_n(n_root)["ok"]:
                probs.append(f"{fid} source bytes do not match its exact manifest")
    else:
        bo = m.get("builds_on", {}).get("native_manifest_sha256")
        if (n_root / "NATIVE_MANIFEST.sha256").exists() and bo != build.sha_file(n_root / "NATIVE_MANIFEST.sha256"):
            probs.append(f"this assembly was indexed against a different foundation than the selected {fid}")
        reg = _registry().get(str(ix.dir), {})
        sr = Path(source_root or getattr(ix, "source_root", None) or reg.get("source_root") or "")
        files = [sr / r for r, _ in m["source"]["files"]] if sr.name else []
        if not sr.name or not all(f.exists() for f in files):
            probs.append("assembly sources not found (cannot confirm identity)")
        elif build.tree_identity(sr, files)[0] != m["source"]["tree_sha256"]:
            probs.append("assembly sources changed since indexing")
    if lean_dir.exists() and build.sha_file(lean_dir / "lake-manifest.json") != m.get("lake_manifest_sha256"):
        probs.append("package pins (lake-manifest.json) differ from the index")
    if deep and ix.native and not probs:
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            r = build.build_n(n_root, Path(td) / "regen", force=True, register=False)
            regen = json.loads((Path(r["index"]) / "META.json").read_text())["files"]
        diff = [k for k in m.get("files", {}) if regen.get(k) != m["files"][k]]
        if diff:
            probs.append(f"regenerated index differs in {diff} (index forged or generator changed)")
    return {"assembly": ix.id, "native": ix.native, "deep": bool(deep and ix.native), "status": ix.status, "index": str(ix.dir), "fresh": not probs, "problems": probs}


def _registry():
    reg = build.directory_root() / "ASSEMBLIES.json"
    if not reg.exists():
        return {}
    return {a["index"]: a for a in json.loads(reg.read_text())["assemblies"]}


def default_indexes():
    """The selected foundation's index, plus every registered later assembly that was built on that foundation."""
    n_root = env.n_root()
    man = n_root / "NATIVE_MANIFEST.sha256"
    out = []
    if man.exists():
        d = build.directory_root() / f"{foundation.current()['id']}-{build.sha_file(man)[:16]}"
        if (d / "META.json").exists():
            out.append(d)
    nm = build.sha_file(man) if man.exists() else None
    for a in _registry().values():
        d = Path(a["index"])
        if a["id"] not in build.native_ids() and (d / "META.json").exists() and \
                json.loads((d / "META.json").read_text()).get("builds_on", {}).get("native_manifest_sha256") == nm:
            out.append(d)
    return out


def open_indexes(dirs=None, allow_stale=False):
    dirs = [Path(d) for d in dirs] if dirs else default_indexes()
    if not dirs:
        raise Stale("no directory index for the current N: run `bin/cascadelab dir build`")
    ixs, stale = [], []
    for d in dirs:
        ix = Index(d)
        c = check(ix)
        ix.stale = not c["fresh"]
        if ix.stale:
            stale.append(c)
        ixs.append(ix)
    if stale and not allow_stale:
        raise Stale("stale or mismatched index refused: " + json.dumps(stale))
    return ixs


def _label(ix):
    return ix.id + ("" if ix.status == "canonical" else f" ({ix.status})") + (" STALE" if getattr(ix, "stale", False) else "")


def _brief(ix, d, how=None):
    out = {"assembly": _label(ix), "name": d["name"], "kind": d["kind"], "module": d["module"],
           "at": f"{d['path']}:{d['line']}", "doc": (d.get("doc") or "")[:110]}
    if how:
        out["match"] = how
    return out


def _conflicts(ixs, name):
    seen = {ix.id: ix.decls[name]["typeHash"] for ix in ixs if name in ix.decls}
    return sorted(seen) if len(set(seen.values())) > 1 else None


def find(term, ixs, kind=None, module=None, limit=10, fields=("name", "doc", "type"), include_aux=False):
    t = term.lower()
    hits = []
    for ix in ixs:
        for d in ix.decls.values():
            if kind and d["kind"] != kind:
                continue
            if d.get("aux") and not include_aux:
                continue
            if module and not d["module"].startswith(module):
                continue
            n = d["name"]
            how = None
            if "name" in fields:
                if n == term:
                    how = "name-exact"
                elif n.rsplit(".", 1)[-1].lower() == t:
                    how = "name-last-component"
                elif t in n.lower():
                    how = "name-substring"
            if how is None and "doc" in fields and t in (d.get("doc") or "").lower():
                how = "doc-string"
            if how is None and "type" in fields and t in (d.get("type") or "").lower():
                how = "type-string"
            if how:
                hits.append((MATCH_RANK[how], len(n), n, ix, d, how))
    hits.sort(key=lambda x: x[:3])
    names = [h[2] for h in hits]
    out = [_brief(h[3], h[4], h[5]) | ({"CONFLICT_same_name_different_type": _conflicts(ixs, h[2])}
                                       if names.count(h[2]) > 1 and _conflicts(ixs, h[2]) else {})
           for h in hits[:limit]]
    return {"term": term, "total": len(hits), "shown": len(out), "hits": out, "note": NOTE_FIND,
            **({} if include_aux else {"aux_hidden": "generated auxiliaries (N's is_aux rule) hidden; --include-aux shows them"})}


def resolve(name, ixs):
    """Exact name, else unique last-component match; ambiguity is reported, never guessed."""
    exact = [(ix, ix.decls[name]) for ix in ixs if name in ix.decls]
    if exact:
        return exact, None
    cands = [(ix, d) for ix in ixs for n, d in ix.decls.items() if n.rsplit(".", 1)[-1] == name or n.endswith("." + name)]
    if len({d["name"] for _, d in cands}) == 1:
        return cands, None
    return [], sorted({f"{ix.id}:{d['name']}" for ix, d in cands})[:30]


def _source(ix, d, n_root, max_lines):
    if ix.native:
        p = Path(n_root) / d["path"]
    else:
        reg = _registry().get(str(ix.dir), {})
        p = Path(getattr(ix, "source_root", None) or reg.get("source_root") or "") / d["path"]
    if not p.exists():
        return {"unavailable": str(p)}
    raw = p.read_bytes()
    if d.get("source_sha256") and build.sha_bytes(raw) != d["source_sha256"]:
        return {"refused": "source file does not match the digest recorded in the index"}
    lines = raw.decode("utf-8").splitlines()
    a = d["line"]
    for k in range(d["line"] - 1, max(0, d["line"] - 25), -1):     # back to the start of its docstring, if any
        t = lines[k - 1].strip()
        if t.startswith("/--"):
            a = k
            break
        if not t or t.startswith(("theorem", "def ", "lemma", "/-!")) or t.endswith(":= by") or t.startswith("--"):
            break
    b = min(len(lines), max(d["end_line"], d["line"]))
    b = min(b, a + max_lines - 1)
    return {"file": d["path"], "lines": [a, b], "truncated": d["end_line"] > b,
            "text": "\n".join(f"{i:5d}  {lines[i - 1]}" for i in range(a, b + 1))}


def show(name, ixs, source_lines=30, n_root=None):
    hits, amb = resolve(name, ixs)
    if amb is not None:
        return {"name": name, "status": "not found" if not amb else "ambiguous", "candidates": amb}
    out = []
    for ix, d in hits:
        cites = [c for c in ix.cites if c["token"] == d["name"]][:15]
        out.append({"assembly": _label(ix), **{k: d[k] for k in ("name", "kind", "module", "prop", "typeHash", "type",
                                                                   "path", "line", "end_line", "doc", "layer")},
                    "module_book_tag": d.get("book"),
                    "module_role": ix.modules.get(d["module"], {}).get("role"),
                    "book_citations_of_this_name": [f"{c['section']} ({c['file']}:{c['line']})" for c in cites],
                    "source": _source(ix, d, n_root or env.n_root(), source_lines) if source_lines else None})
    c = _conflicts(ixs, hits[0][1]["name"])
    return {"name": hits[0][1]["name"], "records": out, **({"CONFLICT_same_name_different_type": c} if c else {})}


def module(mod, ixs, limit=40, include_aux=False):
    for ix in ixs:
        if mod in ix.modules:
            m = ix.modules[mod]
            ds = sorted((d for d in ix.decls.values() if d["module"] == mod and (include_aux or not d.get("aux"))),
                        key=lambda d: d["line"])
            return {"assembly": _label(ix), "module": mod, **{k: m.get(k) for k in ("layer", "role", "book", "path",
                                                                                     "imports", "cited_in", "declarations")},
                    "imported_by": sorted(k for k, v in ix.modules.items() if mod in (v.get("imports") or []))[:limit],
                    "decls_shown": min(limit, len(ds)),
                    "decls": [f"{d['line']:5d} {d['kind']:<11} {d['name']}" for d in ds[:limit]],
                    "note": "imports are build dependencies, not mathematical inheritance"}
    cands = sorted({m for ix in ixs for m in ix.modules if mod.lower() in m.lower()})[:20]
    return {"module": mod, "status": "not found", "candidates": cands}


def uses(name, ixs, limit=60, library_only=True):
    hits, amb = resolve(name, ixs)
    if amb is not None:
        return {"name": name, "status": "not found" if not amb else "ambiguous", "candidates": amb}
    if len({d["typeHash"] for _, d in hits}) > 1:      # CL-03 recheck I6: never answer for one silently
        return {"name": hits[0][1]["name"], "CONFLICT_same_name_different_type": sorted(ix.id for ix, _ in hits),
                "per_assembly": [_uses_one(ix, d, ixs, limit, library_only) for ix, d in hits]}
    ix, d = hits[0]
    return _uses_one(ix, d, ixs, limit, library_only)


def _uses_one(ix, d, ixs, limit, library_only):
    known = lambda x: any(x in j.decls for j in ixs)  # noqa: E731  (library = any loaded assembly, not only this one)
    lib = lambda xs: [x for x in xs if known(x) or x.startswith("private:")]  # noqa: E731
    tr, vr = d["type_refs"], d["value_refs"]
    clash = sorted({x for x in tr + (vr or []) if _conflicts(ixs, x)})
    return {"assembly": _label(ix), "name": d["name"], "kind": d["kind"],
            **({"CONFLICT_refs_with_same_name_in_other_assemblies": clash,
                "denotes": f"each reference denotes the declaration of {ix.id}" +
                           ("" if ix.native else f" or else of its foundation {foundation.current()['id']}")}
               if clash else {}),
            "type_refs": (lib(tr) if library_only else tr)[:limit],
            "value_refs": None if vr is None else (lib(vr) if library_only else vr)[:limit],
            "external_refs_omitted": None if not library_only else
            len([x for x in tr + (vr or []) if not known(x) and not x.startswith("private:")]),
            "coverage": ("DIRECT references of the compiled type and " +
                         ("value/proof term" if vr is not None else "no value (none available for this kind)") +
                         "; internal auxiliaries expanded; not transitive. A reference means the term mentions the "
                         "constant — not that a theorem about their relationship exists.")}


def used_by(name, ixs, limit=40):
    hits, amb = resolve(name, ixs)
    if amb is not None:
        return {"name": name, "status": "not found" if not amb else "ambiguous", "candidates": amb}
    tix, tdec = hits[0]
    target = tdec["name"]
    out = []
    for ix in ixs:
        if target in ix.decls and ix.decls[target]["typeHash"] != tdec["typeHash"]:
            continue                       # in this assembly the name denotes ANOTHER declaration (CONFLICT)
        for d in ix.decls.values():
            where = [w for w, xs in (("type", d["type_refs"]), ("value", d["value_refs"] or [])) if target in xs]
            if where:
                out.append({"assembly": _label(ix), "name": d["name"], "kind": d["kind"], "module": d["module"],
                            "in": where})
    out.sort(key=lambda x: (x["in"] != ["type", "value"] and "type" not in x["in"], x["module"], x["name"]))
    c = _conflicts(ixs, target)
    return {"name": target, "of_assembly": _label(tix), "total": len(out), "shown": min(limit, len(out)), "used_by": out[:limit],
            **({"CONFLICT_same_name_different_type": c, "note": "assemblies where the name denotes a different "
                "declaration are excluded"} if c else {}),
            "coverage": "direct references in compiled types/values of indexed declarations only"}


def cites(token, ixs, limit=30):
    if not any(c["token"] == token or c.get("module") == token for ix in ixs for c in ix.cites):
        hits, amb = resolve(token, ixs)                     # a short name resolves first, or is reported
        if amb:
            return {"token": token, "status": "ambiguous", "candidates": amb}
        if hits:
            token = hits[0][1]["name"]
    out = []
    for ix in ixs:
        for c in ix.cites:
            if c["token"] == token or c.get("module") == token:
                out.append(c)
    return {"token": token, "total": len(out), "citations": out[:limit],
            **({} if out else {"status": "not cited", "why": "the books' text names neither this declaration nor (for a module) it"}),
            "note": "where the book text names this declaration/module (or a declaration of this module)"}


def same_type(name, ixs, limit=20):
    """Declarations whose pretty-printed type is IDENTICAL (typeSha256) — e.g. a later re-proof of an earlier
    statement.  Equal statements are a lead for a reuse/translation trace, not a proof that one uses the other."""
    hits, amb = resolve(name, ixs)
    if amb is not None:
        return {"name": name, "status": "not found" if not amb else "ambiguous", "candidates": amb}
    d0 = hits[0][1]
    out = [_brief(ix, d) for ix in ixs for d in ix.decls.values()
           if d.get("typeSha256") == d0.get("typeSha256") and d["name"] != d0["name"]]
    return {"name": d0["name"], "type": d0["type"], "same_statement": out[:limit], "total": len(out),
            "note": "identical pretty-printed type in the same environment family; check the binders and the "
                    "surrounding namespace — a lead, not inheritance"}


def passage(spec, n_root=None, find_text=None, limit=20):
    """`FILE:A-B` (relative to N's root) → the lines and the SHA-256 a trace's source_passage pins; or
    `FILE --find TEXT` → matching line numbers."""
    import hashlib
    n_root = Path(n_root or env.n_root())
    f, _, rng = spec.partition(":")
    p = (n_root / f).resolve()
    if Path(f).is_absolute() or ".." in Path(f).parts or not str(p).startswith(str(n_root.resolve()) + "/") or not p.exists():
        return {"status": "not found", "why": f"{f} is not a file of the N source (relative to {n_root})"}
    lines = p.read_text(encoding="utf-8").splitlines()
    if find_text:
        m = [i for i, x in enumerate(lines, 1) if find_text.lower() in x.lower()]
        return {"file": f, "find": find_text, "lines": m[:limit], "total": len(m)}
    a, b = (int(x) for x in rng.split("-"))
    txt = "\n".join(lines[a - 1:b])
    return {"file": f, "lines": [a, b], "sha256": hashlib.sha256(txt.encode()).hexdigest(),
            "text": "\n".join(f"{i:5d}  {lines[i - 1]}" for i in range(a, min(b, len(lines)) + 1))}
