"""Where the consolidation index says a declaration stands.

`CascadeMemory/consolidation/index.py build` generates an index of the consolidated population (canonical digests,
families of equal and proved-equivalent declarations with their standing, coverage) and
commits it under CascadeMemory/consolidation/index/. Investigators read it in a workspace with
`python_script("CascadeMemory/consolidation/existing.py", …)`. This module reads the same files from the server's
corpus edition (edition.py; the repository checkout's committed copy until one is served) and adds three small pointers, so the index is met where people already look:

  lab_status            `structural_index.consolidation`: what the index covers, its revision, build and date
  inspect_definition    `consolidation`: the families a declaration belongs to (class, standing, survivor)
  search_theorems       `consolidation`: which of the returned names are in a family

Nothing else in a response changes and nothing is stored. A name that is in no family gets no field. A missing,
unreadable or differently formatted index adds nothing. Every pointer is a lead to read with the script named in
`next`; none is a finding.
"""
from __future__ import annotations

import asyncio
import json

from . import core as C, edition as ED

DIR = "CascadeMemory/consolidation/index"
SCHEMA = "CASCADE-CONSOLIDATION-INDEX-1"
SCRIPT = "CascadeMemory/consolidation/existing.py"
ROUTINE = "CascadeMemory/consolidation/consolidate.py"
NEXT = ('existing(name="<declaration>") for copies, members, callers and what relates them; '
        'existing(family="<id>") for one family; read-only')
LIST_MAX = 30
_CACHE: dict = {"key": None, "meta": None, "names": {}}


def root_dir():
    """The served edition's index, or the committed one while no edition is served. A commission that works on one
    corpus revision (trials.py) gets that revision's or none."""
    d, _ = ED.served()
    if ED.PIN.get():
        return (d or ED.home() / "absent") / "index"
    return d / "index" if d and (d / "index/META.json").is_file() else C.REPO_SNAPSHOT / DIR


def _load() -> dict:
    root = root_dir()
    try:
        st = (root / "META.json").stat()
        key = (str(root), st.st_mtime_ns, st.st_size)
    except OSError:
        _CACHE.update(key=None, meta=None, names={})
        return _CACHE
    if _CACHE["key"] != key:
        meta, names = None, {}
        try:
            meta = json.loads((root / "META.json").read_text(encoding="utf-8"))
            if meta.get("schema") != SCHEMA:
                raise ValueError("another format")
            for fname in sorted(meta["files"]):
                if fname.startswith("families."):
                    for fid, f in json.loads((root / fname).read_text(encoding="utf-8")).items():
                        row = {"id": fid, "class": f.get("class"),
                               "standing": (f.get("standing") or {}).get("status") or "not consolidated",
                               "survivor": (f.get("survivor") or {}).get("name"), "members": f.get("member_count")}
                        if f.get("rank") == "lead":
                            row["rank"] = "lead"
                        for m in f.get("members", []):
                            names.setdefault(m["name"], []).append(row)
        except Exception:  # noqa: BLE001 — whatever is wrong with the index, it is read once and adds nothing
            meta, names = None, {}
        _CACHE.update(key=key, meta=meta, names=names)
    return _CACHE


def status() -> dict | None:
    """What the checked-out index covers, in a few lines (never fails lab_status)."""
    try:
        meta = _load()["meta"]
        if not meta:
            return None
        s, c, lo = meta["source"], meta["counts"], meta.get("left_out") or {}
        out = {"served_from": "corpus edition" if root_dir() != C.REPO_SNAPSHOT / DIR else "the committed index",
               "tree": s.get("tree_root"), "revision": s.get("revision"), "foundation": s.get("foundation"),
               "generated_at": meta.get("generated_at"), "written_declarations": c.get("written_declarations"),
               "families": c.get("families"),
               "ask": (f'python_script(workspace, "{SCRIPT}", [...]) in any research workspace, read-only: '
                       '["name", DECL] what is equal or proved equivalent to a declaration and where its family stands; '
                       '["file", PATH] the same for a file you are writing (elaborates only that file); '
                       '["residuals"] and ["coverage"] what remains and what the index covers; after changing a '
                       f'definition or a file of the tree, "{ROUTINE}" ["plan", TARGET] says, read-only, what stands '
                       'and what would merge')}
        if lo.get("applied") and lo.get("units"):
            out["not_indexed"] = f"{lo['units']} units from unpublished workspaces"
        return out
    except Exception as e:  # noqa: BLE001
        return {"error": f"{type(e).__name__}: {e}"[:200]}


def for_name(name: str) -> dict | None:
    """The `consolidation` field of inspect_definition, or None."""
    try:
        c = _load()
        fams = c["names"].get(name)
        if not c["meta"] or not fams:
            return None
        return {"indexed_revision": c["meta"]["source"].get("revision"), "next": NEXT, "families": fams[:LIST_MAX]}
    except Exception:  # noqa: BLE001
        return None


def for_results(res) -> None:
    """Add `consolidation` to a search_theorems result: the returned names that are in a family."""
    try:
        if not isinstance(res, dict):
            return
        c = _load()
        if not c["meta"]:
            return
        hits = {}
        for value in res.values():
            if isinstance(value, list):
                for row in value:
                    n = row.get("name") if isinstance(row, dict) else None
                    if n and n in c["names"] and n not in hits and len(hits) < LIST_MAX:
                        hits[n] = [f"{f['id']} ({f['class']}, {f['standing']})" for f in c["names"][n][:4]]
        if hits:
            res["consolidation"] = {"in_a_family": hits, "next": NEXT}
    except Exception:  # noqa: BLE001
        return


QUESTIONS = ("name", "family", "residuals", "coverage", "organization")


async def ask(question, args):
    """existing.py's own answer, from the deployed copy of the script over the served edition's index: one reader, so
    the tool and the script never differ."""
    script, ix = C.REPO_SNAPSHOT / SCRIPT, root_dir()
    if not (ix / "META.json").is_file():
        raise C.GatewayError("no consolidation index is served: " + (ED.stamp().get("why") or "no corpus edition holds one"))
    for a in args:
        if not isinstance(a, str) or len(a) > 600 or "\0" in a:
            raise C.GatewayError("a declaration, family id or class by name")
    p = await asyncio.create_subprocess_exec("/usr/bin/env", "python3", "-I", "-B", str(script), "--index", str(ix), question, *args,
                                             stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE,
                                             env={"PATH": "/usr/local/bin:/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    try:
        out, err = await asyncio.wait_for(p.communicate(), 60)
    except asyncio.TimeoutError:
        p.kill()
        raise C.GatewayError("the index took too long to answer")
    try:
        doc = json.loads(out)
    except ValueError:
        raise C.GatewayError("existing.py: " + (err.decode("utf-8", "replace").strip().splitlines() or ["no answer"])[-1][:400])
    return {**doc, "population": ED.stamp()}
