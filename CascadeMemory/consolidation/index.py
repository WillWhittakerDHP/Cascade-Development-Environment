#!/usr/bin/env python3
"""The stored index of the consolidated population: what an ordinary inquiry reads instead of rebuilding it.

    index.py build --source-revision SHA [--out DIR] [--include-unpublished] [--withhold FILE ...]
                   [--revision-note TEXT]
                                    from the workspace's current dump and families (`finder.py dump`,
                                    `finder.py families`): every declaration's canonical digest, the families
                                    with where each stands, coverage, and META.json with the provenance of all of it
    index.py check [--index DIR] [--index-only]
                                    the index is whole (every file at its recorded digest), was made by these
                                    tools, belongs to this workspace's foundation build and, when the workspace
                                    holds a dump and families, was built from exactly them; exit 1 with the
                                    reasons otherwise
    index.py show [--index DIR]     META.json in brief

The index is generated: never edited, replaced as a whole by `build`, and compared by `check`.  It is written into
the checkout (default `CascadeMemory/consolidation/index/`, `index` in settings.json) so that a fresh workspace
has it; every file stays under the Lab's 2 MB read limit.  `existing.py` is its reader.

Unpublished sources.  Files that reached the tree only from an unpublished Lab workspace (the entries
of a list given with --withhold, or of `withheld.json` beside this file) are left
out by default: no name, path, digest or statement of a declaration whose only source is such a file is written,
families that would name one are dropped or reduced, and META.json counts what was left
out.  `--include-unpublished` writes everything.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

SCHEMA = "CASCADE-CONSOLIDATION-INDEX-1"
SHARD_BYTES = 1_500_000            # the Lab reads files of at most 2 MB
DIGEST_TOOLS = ("Dump.lean", "families.py", "equivalences.py")   # what a canonical digest's value depends on
COLUMNS = ["unit", "kind", "first_line", "last_line", "digest", "loose_digest", "written", "unfolded_digest"]
# `unfolded_digest` (families.py, `W`) is written only where it differs from `digest`; it proposes leads and decides nothing
DEF_KINDS = {"definition", "abbrev", "instance", "structure", "inductive"}
PRIVATE = re.compile(r"^_private\..*?\.0\.")


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    return sha_bytes(pathlib.Path(path).read_bytes())


def tree_sources(root=None):
    """One digest of every Lean file under the tree root (path and content), or None when the tree is not here."""
    root = pathlib.Path(root) if root else tree.ROOT
    if not root.is_dir():
        return None
    rows = [f"{p.relative_to(root).as_posix()} {sha_file(p)}" for p in sorted(root.rglob("*.lean"))
            if ".lake" not in p.parts]
    return {"files": len(rows), "sha256": sha_bytes("\n".join(rows).encode())}


def tool_hashes():
    return {name: sha_file(HERE / name) for name in DIGEST_TOOLS}


def dumps(value):
    return json.dumps(value, indent=None, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def read_json(path, default=None):
    path = pathlib.Path(path)
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else default


# -- which units are left out

def withheld_paths(files):
    """Tree-relative paths named by the withhold lists.  A list is a plain JSON list of paths."""
    out, sources = set(), []
    for f in files:
        doc = read_json(f)
        if doc is None:
            continue
        before = len(out)
        out.update(str(p) for p in doc)
        sources.append({"list": pathlib.Path(f).name, "sha256": sha_file(f), "paths": len(out) - before})
    return out, sources


def mention(names):
    """A pattern finding any of `names` written as a whole Lean name."""
    if not names:
        return None
    alt = "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))
    return re.compile(r"(?<![\w.'»])(?:" + alt + r")(?![\w'!?»]|\.[^\W\d])")


# -- build

def shard(rows, prefix, out, wrap):
    """`rows` (a list of (key, value)) into numbered files of at most SHARD_BYTES; returns their names."""
    names, chunk, size = [], [], 0

    def flush():
        nonlocal chunk, size
        if chunk:
            name = f"{prefix}.{len(names):03d}.json"
            (out / name).write_text(wrap(chunk) + "\n", encoding="utf-8")
            names.append(name)
            chunk, size = [], 0
    for key, value in rows:
        piece = dumps(key) + ":" + dumps(value)
        if size + len(piece.encode()) > SHARD_BYTES:
            flush()
        chunk.append(piece)
        size += len(piece.encode()) + 2
    flush()
    return names


def standing(members):
    """Where a family stands: wholly inside the foundation, or with a member this corpus could still merge."""
    return "foundation" if {m["tier"] for m in members} == {"foundation"} else "not consolidated"


def build(a):
    import families
    data = pathlib.Path(a.data).resolve() if a.data else tree.DATA
    dump = data / "dump"
    fam_doc = read_json(data / "families" / "families.json")
    if fam_doc is None or not (dump / "INDEX.json").is_file():
        raise SystemExit(f"no dump and families under {data}: run finder.py dump and finder.py families first")
    an = families.Analysis(dump)
    pop, D = an.pop, an.pop.decls
    dump_digest = families.h(*[pop.units[u]["key"] for u in pop.unit_ids])
    if fam_doc["input"].get("dump_digest") != dump_digest:
        raise SystemExit("families.json was not made from this dump: rerun finder.py families")
    if fam_doc["input"].get("tool") != pop.index.get("tool"):
        raise SystemExit("families.json and the dump name different readers: rerun finder.py families")

    lists = [] if a.include_unpublished else (a.withhold or [HERE / "withheld.json"])
    paths, list_sources = withheld_paths(lists)
    held_files = {tree.TREE_PREFIX + p for p in paths}
    held_units = {i for i, u in enumerate(pop.unit_ids) if pop.file[i] in held_files}
    tool_units = [u for u, r in pop.index["units"].items() if r.get("file") in held_files]

    # declarations: every foundation constant (what a new file's digests are computed from), and every written one
    table, by_public, held_names = {}, set(), set()
    counts = {"declarations": 0, "written": 0, "withheld_declarations": 0, "withheld_written": 0}
    for d in D:
        unit, top = d["unit"], an.top(d)
        if unit in held_units:
            counts["withheld_declarations"] += 1
            counts["withheld_written"] += int(top)
            held_names.add(d["name"])
            continue
        by_public.add(d["name"])
        if pop.tier[unit] != "foundation" and not top:
            continue
        r = d.get("range")
        loose = an.B.loose(d) if top and d["kind"] in DEF_KINDS else ""
        row = [unit, d["kind"], r[0] if r else None, r[1] if r else None, an.B.dig[d["i"]], loose, int(top)]
        if an.W.dig[d["i"]] != row[4]:
            row.append(an.W.dig[d["i"]])
        table.setdefault(d["name"], []).append(row)
        counts["declarations"] += 1
        counts["written"] += int(top)
    held_only = held_names - by_public
    held_only |= {PRIVATE.sub("", n) for n in held_only}
    held_only -= {PRIVATE.sub("", n) for n in by_public} | by_public
    names_pat = mention(held_only)
    path_pat = re.compile("|".join(re.escape(p) for p in sorted(held_files, key=len, reverse=True))) if held_files else None

    def clean(text):
        return not ((path_pat and path_pat.search(text)) or (names_pat and names_pat.search(text)))

    # families, with where each stands
    fams, left_out, reduced = [], 0, 0
    for f in fam_doc["families"]:
        f = dict(f)
        members = [m for m in f["members"] if m["file"] not in held_files]
        if len(members) != len(f["members"]):
            if len(members) < 2:
                left_out += 1
                continue
            reduced += 1
            f["members_not_shown"] = len(f["members"]) - len(members)
        members = [dict(m, callers={p: ns for p, ns in m.get("callers", {}).items() if p not in held_files})
                   for m in members]
        f["members"] = members
        f["member_count"] = len(members)
        f["names"] = sorted({m["name"] for m in members})
        if f["survivor"]["file"] in held_files:
            f["survivor"] = None
        for key in ("touch_files", "delete_files"):
            f[key] = [p for p in f.get(key, []) if p not in held_files]
        for key in ("cluster", "delete_cluster", "users"):
            f.pop(key, None)
        f["standing"] = {"status": standing(f["members"])}
        if not clean(dumps(f)):
            ev = f.get("evidence")
            f["evidence"] = {"kind": ev.get("kind")} if isinstance(ev, dict) else None
            for key in [k for k in f if k not in ("id", "class", "digest", "tiers", "members", "member_count", "names",
                                                  "evidence", "survivor", "standing", "rank", "what", "scope",
                                                  "members_not_shown", "touch_files", "delete_files", "depth", "size",
                                                  "experimental_copy_of_adopted")]:
                f.pop(key)
            if not clean(dumps(f)):
                left_out += 1
                continue
            reduced += 1
        fams.append(f)
    fam_of = {}
    for f in fams:
        for m in f["members"]:
            fam_of.setdefault(m["name"], []).append(f["id"])

    out = pathlib.Path(a.out).resolve() if a.out else tree.INDEX
    out.mkdir(parents=True, exist_ok=True)
    for old in out.iterdir():
        if old.is_file() and (old.suffix == ".json" or old.name == "REPORT.md"):
            old.unlink()
    files = []
    units = [{"id": u, "tier": pop.tier[i], "file": pop.file[i]} if i not in held_units else None
             for i, u in enumerate(pop.unit_ids)]
    (out / "units.json").write_text(dumps({"schema": SCHEMA, "columns": COLUMNS, "units": units}) + "\n", encoding="utf-8")
    files.append("units.json")
    files += shard(sorted(table.items()), "declarations", out, lambda c: "{" + ",\n".join(c) + "}")
    files += shard([(f["id"], f) for f in fams], "families", out, lambda c: "{" + ",\n".join(c) + "}")

    unit_states = {}
    for u, r in pop.index["units"].items():
        key = r["tier"] + ":" + r["state"]
        unit_states[key] = unit_states.get(key, 0) + 1
    by_status = {}
    for f in fams:
        key = f["standing"]["status"]
        by_status.setdefault(f["class"], {})
        by_status[f["class"]][key] = by_status[f["class"]].get(key, 0) + 1
    build_receipt = data / "build" / "BUILD.json"
    meta = {
        "schema": SCHEMA,
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "source": {
            "revision": a.source_revision,
            "revision_note": a.revision_note or "given by whoever built the index; the tree is identified by content below",
            "tree_root": tree.TREE_PREFIX.rstrip("/"),
            "tree_sources": tree_sources(),
            "workspace": a.workspace,
            "foundation": pop.index["foundation"], "foundation_kind": pop.index.get("foundation_kind"),
            "lean": pop.index["lean"], "tree_build": pop.index.get("build"),
            "tree_build_receipt_sha256": sha_file(build_receipt) if build_receipt.is_file() else None,
            "maintained_sources": pop.index.get("maintained_sources"),
            "dump_digest": dump_digest, "reader": pop.index["tool"],
            "families_sha256": sha_file(data / "families" / "families.json"),
        },
        "tools": tool_hashes(),
        "not_compiled": sorted(r["file"] for r in pop.index["units"].values()
                               if r["state"] != "ok" and r.get("file") and r["file"] not in held_files),
        "counts": {
            "units": unit_states, "units_indexed": sum(1 for u in units if u),
            "declarations": counts["declarations"], "written_declarations": counts["written"],
            "families": len(fams), "families_by_class_and_standing": by_status,
        },
        "left_out": {
            "applied": not a.include_unpublished,
            "why": ("files that reached the tree only from unpublished Lab workspaces; whether they are published "
                    "is the Owner's decision, so nothing whose only source is one of them is written here"
                    if not a.include_unpublished else None),
            "lists": list_sources, "paths_listed": len(paths), "units": len(held_units),
            "listed_units_in_the_dump": len(tool_units),
            "declarations": counts["withheld_declarations"], "written_declarations": counts["withheld_written"],
            "families_dropped": left_out, "families_reduced": reduced,
            "to_include": "index.py build --include-unpublished (same inputs)",
        },
        "limits": [
            "Equal canonical digest means the same construction or statement up to the names of Cascade constants; "
            "it is established by structure, not by a proof search. Proved equivalences, converses and special "
            "cases are found only where a compiled theorem of the indexed population states them.",
            "A unit that did not compile is not indexed. Lean outside the pinned population (a workspace's own "
            "files, later commissions) is not indexed until a refresh.",
            "A lead class (loose copy, relabelled type, same after unfolding abbreviations, converse, half of an iff, reordered or swapped statement, "
            "special case) is something to read, never a finding.",
        ],
    }
    (out / "REPORT.md").write_text(report(meta, fams), encoding="utf-8")
    files.append("REPORT.md")
    meta["files"] = {n: {"sha256": sha_file(out / n), "bytes": (out / n).stat().st_size} for n in files}
    (out / "META.json").write_text(json.dumps(meta, indent=1, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    final = [p for p in (out / n for n in files) if p.stat().st_size > 2_000_000]
    if final:
        raise SystemExit(f"index file over 2 MB: {[p.name for p in final]}")
    if not a.include_unpublished:
        for n in [*files, "META.json"]:
            text = (out / n).read_text(encoding="utf-8")
            if not clean(text):
                raise SystemExit(f"{n} still names an unpublished source; nothing should be committed from {out}")
    print(json.dumps({"index": str(out), "files": len(files) + 1, "bytes": sum(m["bytes"] for m in meta["files"].values()),
                      "counts": {k: v for k, v in meta["counts"].items() if not isinstance(v, dict)},
                      "left_out": {k: meta["left_out"][k] for k in ("units", "declarations", "families_dropped",
                                                                   "families_reduced")}}))


def report(meta, fams):
    """REPORT.md: provenance, coverage and what the finder still reports, for a reader with no tools."""
    s, c, lo = meta["source"], meta["counts"], meta["left_out"]
    L = ["# The consolidated population: coverage and what remains", "",
         "Generated by `CascadeMemory/consolidation/index.py build`; do not edit. The same figures, and every family "
         "behind them, are read with `CascadeMemory/consolidation/existing.py coverage`, `residuals` and `family ID`.", "",
         "## What this describes", "",
         f"- Tree `{s['tree_root']}` at revision `{s['revision']}`, compiled and read on foundation build "
         f"`{s['foundation']}` ({s['foundation_kind']}). `META.json` says when.",
         f"- Units read: " + ", ".join(f"{k} {v}" for k, v in sorted(c["units"].items())) + ".",
         f"- Declarations indexed: {c['declarations']} ({c['written_declarations']} written by someone; the rest are "
         "generated constants of the foundation, kept so that a new file's digests can be computed).",
         f"- Families: {c['families']}.",
         f"- Files that do not compile, so nothing they declare is indexed: "
         + (", ".join(f"`{f}`" for f in meta["not_compiled"]) or "none") + "."]
    if lo["applied"]:
        L.append(f"- Left out: {lo['units']} units ({lo['declarations']} declarations, {lo['written_declarations']} "
                 f"written) that reached the tree only from unpublished Lab workspaces; {lo['families_dropped']} "
                 f"families dropped and {lo['families_reduced']} reduced. A copy of a declaration held only there is not reported.")
    statuses = sorted({k for row in c["families_by_class_and_standing"].values() for k in row})
    L += ["", "## What the finder still reports, by class and standing", "",
          "| class | " + " | ".join(statuses) + " | all |", "|---|" + "---:|" * (len(statuses) + 1)]
    for cls, row in sorted(c["families_by_class_and_standing"].items()):
        L.append(f"| {cls} | " + " | ".join(str(row.get(k, 0)) for k in statuses) + f" | {sum(row.values())} |")
    L += ["", "## Limits", ""] + [f"- {x}" for x in meta["limits"]]
    return "\n".join(L) + "\n"


# -- check

def load_meta(index):
    meta = read_json(index / "META.json")
    if not meta or meta.get("schema") != SCHEMA:
        raise SystemExit(f"no index at {index} (META.json with schema {SCHEMA}); it is built by index.py build")
    return meta


def same_foundation(meta, build_id):
    """Whether an index made on a portable build was made on the foundation of server build `build_id`: the two name one
    build differently. The server build is the adopted release's, and its Lean, Mathlib and packages (the pinned
    files) are the ones the index records."""
    then = (meta["source"].get("tree_build") or {}).get("foundation") or {}
    root, pins = os.environ.get("CASCADE_FOUNDATION"), then.get("pins")
    if then.get("kind") != "portable" or then.get("build_id") != meta["source"]["foundation"] or not pins or not root:
        return False
    cascade = (read_json(tree.REPO / "VERSIONS.json") or {}).get("cascade") or {}
    adopted = (cascade.get("releases", {}).get(cascade.get("active_release")) or {}).get("ordinary_build")
    if build_id.rsplit("-", 1)[0] != adopted:
        return False
    here = pathlib.Path(root)
    return all((here / name).is_file() and sha_file(here / name) == digest for name, digest in pins.items())


def problems(index, index_only=False, data=None):
    """Why the index at `index` cannot be relied on here; empty when it can."""
    meta = load_meta(index)
    bad = []
    listed = set(meta["files"]) | {"META.json"}
    for name, row in meta["files"].items():
        path = index / name
        if not path.is_file():
            bad.append(f"missing file {name}")
        elif sha_file(path) != row["sha256"]:
            bad.append(f"{name} is not the file META.json records (edited, or from another build of the index)")
    extra = sorted(p.name for p in index.iterdir() if p.is_file() and p.name not in listed
                   and (p.suffix == ".json" or p.name == "REPORT.md"))
    if extra:
        bad.append(f"files META.json does not record: {extra}")
    now = tool_hashes()
    changed = sorted(n for n in DIGEST_TOOLS if meta["tools"].get(n) != now[n])
    if changed:
        bad.append(f"the digest tools changed since the index was built ({', '.join(changed)}): digests are not "
                   "comparable; rebuild the dump, the families and the index")
    build_id = tree.selected_build()        # a candidate's own ID when `candidate.py run` started this
    # the refresh names the build by its content; the server's own name for the same build stands beside it
    if build_id and build_id not in (meta["source"]["foundation"], meta["source"].get("foundation_build")) \
            and not same_foundation(meta, build_id):
        bad.append(f"this workspace is on foundation build {build_id}; the index was built on "
                   f"{meta['source']['foundation']}")
    compared = ["the index's files", "the digest tools"] + (["the foundation build"] if build_id else [])
    if not index_only:
        here, then = tree_sources(), meta["source"].get("tree_sources")
        if here and then:
            compared.append(f"the tree's {here['files']} Lean files")
            if here != then:
                bad.append(f"the Lean under {tree.TREE_PREFIX} is not what the index was built from "
                           f"({then['files']} files then, {here['files']} now, or their text changed): rebuild the "
                           "dump, the families and the index (the README gives the sequence)")
        data = pathlib.Path(data).resolve() if data else tree.DATA
        fam = data / "families" / "families.json"
        if (data / "dump" / "INDEX.json").is_file() and fam.is_file():
            import families
            compared.append(f"the dump and families under {data}")
            dump_index = read_json(data / "dump" / "INDEX.json")
            keys = [r["key"] for u, r in sorted(dump_index["units"].items()) if r["state"] == "ok"]
            if families.h(*keys) != meta["source"]["dump_digest"]:
                bad.append(f"the dump under {data} is not the one the index was built from: rerun index.py build")
            elif sha_file(fam) != meta["source"]["families_sha256"]:
                bad.append(f"families.json under {data} is not the one the index was built from: rerun index.py build")
    meta["_compared"] = compared
    return meta, bad


def check(a):
    index = pathlib.Path(a.index).resolve() if a.index else tree.INDEX
    meta, bad = problems(index, a.index_only, a.data)
    brief = {"index": str(index), "revision": meta["source"]["revision"], "foundation": meta["source"]["foundation"],
             "generated_at": meta["generated_at"], "compared": meta["_compared"], "ok": not bad}
    if bad:
        brief["problems"] = bad
        print(json.dumps(brief, indent=1))
        print("INDEX CHECK FAILED: " + "; ".join(bad), file=sys.stderr)
        return 1
    print(json.dumps(brief, indent=1))
    return 0


def show(a):
    index = pathlib.Path(a.index).resolve() if a.index else tree.INDEX
    meta = load_meta(index)
    print(json.dumps({k: meta[k] for k in ("schema", "generated_at", "source", "counts", "left_out")}, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    bp = sub.add_parser("build")
    bp.add_argument("--source-revision", required=True, help="the full commit of the tree that was built and read")
    bp.add_argument("--workspace", help="the Lab workspace the dump was made in, for the record")
    bp.add_argument("--data", help="the directory holding dump/ and families/ (default: the data directory)")
    bp.add_argument("--out", help="where to write (default: the index directory of the checkout)")
    bp.add_argument("--include-unpublished", action="store_true")
    bp.add_argument("--revision-note", help="what --source-revision names when the tree is not exactly that commit "
                    "(for example a working revision with edits not yet committed); recorded in META.json")
    bp.add_argument("--withhold", action="append", type=pathlib.Path,
                    help="a list of tree paths to leave out (default: `withheld.json` beside this file)")
    for name in ("check", "show"):
        p = sub.add_parser(name)
        p.add_argument("--index")
        if name == "check":
            p.add_argument("--index-only", action="store_true", help="do not compare with the workspace's dump")
            p.add_argument("--data")
    a = ap.parse_args(argv)
    if a.cmd == "build" and not re.fullmatch(r"[0-9a-f]{40}", a.source_revision or ""):
        raise SystemExit("--source-revision takes a full 40-character commit")
    return {"build": build, "check": check, "show": show}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
