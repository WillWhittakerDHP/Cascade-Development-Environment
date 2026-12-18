"""Where the consolidation index says a declaration stands.

`CascadeMemory/consolidation/index.py build` generates an index of the consolidated population (canonical digests,
families of equal and proved-equivalent declarations with their standing, deleted names with survivors, coverage) and
commits it under CascadeMemory/consolidation/index/. Investigators read it in a workspace with
`python_script("CascadeMemory/consolidation/existing.py", …)`. This module reads the same files from the server's
repository checkout and adds three small pointers, so the index is met where people already look:

  lab_status            `structural_index.consolidation`: what the index covers, its revision, build and date
  inspect_definition    `consolidation`: the families a declaration belongs to (class, standing, survivor), or the
                        survivor of a name the consolidation deleted
  search_theorems       `consolidation`: which of the returned names are in a family

Nothing else in a response changes and nothing is stored. A name that is in no family gets no field. A missing,
unreadable or differently formatted index adds nothing. Every pointer is a lead to read with the script named in
`next`; none is a finding. The index follows every deploy (apply.sh checks the commit out before any step runs); this
code changes only when the gateway is installed (step 60).
"""
from __future__ import annotations

import json

from . import core as C

DIR = "CascadeMemory/consolidation/index"
SCHEMA = "CASCADE-CONSOLIDATION-INDEX-1"
SCRIPT = "CascadeMemory/consolidation/existing.py"
ROUTINE = "CascadeMemory/consolidation/consolidate.py"
NEXT = (f'python_script(workspace, "{SCRIPT}", ["name", "<declaration>"]) for copies, members, callers and the reason '
        f'for the standing; ["family", "<id>"] for one family; read-only')
LIST_MAX = 30
_CACHE: dict = {"key": None, "meta": None, "names": {}, "gone": {}}


def _load() -> dict:
    root = C.REPO_SNAPSHOT / DIR
    try:
        st = (root / "META.json").stat()
        key = (str(root), st.st_mtime_ns, st.st_size)
    except OSError:
        _CACHE.update(key=None, meta=None, names={}, gone={})
        return _CACHE
    if _CACHE["key"] != key:
        meta, names, gone = None, {}, {}
        try:
            meta = json.loads((root / "META.json").read_text(encoding="utf-8"))
            if meta.get("schema") != SCHEMA:
                raise ValueError("another format")
            for fname in sorted(meta["files"]):
                if fname.startswith("families."):
                    for fid, f in json.loads((root / fname).read_text(encoding="utf-8")).items():
                        row = {"id": fid, "class": f.get("class"),
                               "standing": (f.get("standing") or {}).get("status") or "not classified",
                               "survivor": (f.get("survivor") or {}).get("name"), "members": f.get("member_count")}
                        if f.get("rank") == "lead":
                            row["rank"] = "lead"
                        for m in f.get("members", []):
                            names.setdefault(m["name"], []).append(row)
            for r in json.loads((root / "survivors.json").read_text(encoding="utf-8")):
                gone.setdefault(r["old"], []).append({"survivor": r.get("survivor"), "survivor_file": r.get("survivor_file")})
        except Exception:  # noqa: BLE001 — whatever is wrong with the index, it is read once and adds nothing
            meta, names, gone = None, {}, {}
        _CACHE.update(key=key, meta=meta, names=names, gone=gone)
    return _CACHE


def status() -> dict | None:
    """What the checked-out index covers, in a few lines (never fails lab_status)."""
    try:
        meta = _load()["meta"]
        if not meta:
            return None
        s, c, lo = meta["source"], meta["counts"], meta.get("left_out") or {}
        out = {"tree": s.get("tree_root"), "revision": s.get("revision"), "foundation": s.get("foundation"),
               "generated_at": meta.get("generated_at"), "written_declarations": c.get("written_declarations"),
               "families": c.get("families"), "deleted_names_with_survivor": c.get("deleted_names_with_survivor"),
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
        fams, gone = c["names"].get(name), c["gone"].get(name)
        if not c["meta"] or not (fams or gone):
            return None
        out = {"indexed_revision": c["meta"]["source"].get("revision"), "next": NEXT}
        if fams:
            out["families"] = fams[:LIST_MAX]
        if gone:
            out["deleted_in_consolidation"] = gone[:LIST_MAX]
        return out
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
