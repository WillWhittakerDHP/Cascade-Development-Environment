#!/usr/bin/env python3
"""The stored index of the consolidated population: what an ordinary inquiry reads instead of rebuilding it.

    index.py build --source-revision SHA [--out DIR] [--include-unpublished] [--withhold FILE ...]
                   [--revision-note TEXT] [--routine-result FILE]
                                    from the workspace's current dump, families and account (`finder.py dump`,
                                    `finder.py families`, `finder.py coverage`, `account.py report`,
                                    `account.py residuals`): every declaration's canonical digest, the families
                                    with where each stands, deleted names with their survivors, coverage and
                                    compression, and META.json with the provenance of all of it
    index.py check [--index DIR] [--index-only]
                                    the index is whole (every file at its recorded digest), was made by these
                                    tools, belongs to this workspace's foundation build and, when the workspace
                                    holds a dump and families, was built from exactly them; exit 1 with the
                                    reasons otherwise
    index.py show [--index DIR]     META.json in brief

The index is generated: never edited, replaced as a whole by `build`, and compared by `check`.  It is written into
the checkout (default `CascadeMemory/consolidation/index/`, `index` in settings.json) so that a fresh workspace
has it; every file stays under the Lab's 2 MB read limit.  `existing.py` is its reader.

Unpublished sources.  Files that reached the tree only from an unpublished Lab workspace (the `successor` entries
of population.workspaces.json and alternates.json beside this file, or any list given with --withhold) are left
out by default: no name, path, digest or statement of a declaration whose only source is such a file is written,
families and survivor records that would name one are dropped or reduced, and META.json counts what was left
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
COLUMNS = ["unit", "kind", "first_line", "last_line", "digest", "loose_digest", "written"]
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


def earlier_digests(index, source, tools):
    """The digests the index at `index` (the one a build replaces) holds for written research declarations, and
    the old digests it had itself carried for deleted names: {name: [[digest, loose_digest], ...]}. Empty when that
    index's digests are not comparable with the ones this build computes (another foundation, Lean or digest tool)."""
    meta = read_json(index / "META.json")
    if not meta or meta.get("schema") != SCHEMA or meta.get("tools") != tools:
        return {}
    if any(meta.get("source", {}).get(k) != source.get(k) for k in ("foundation", "lean", "reader")):
        return {}
    units = (read_json(index / "units.json") or {}).get("units", [])
    out = {}
    for name in sorted(meta.get("files", {})):
        if name.startswith("declarations."):
            for decl, rows in (read_json(index / name) or {}).items():
                for row in rows:
                    unit = units[row[0]] if row[0] < len(units) else None
                    if row[6] and unit and unit["tier"] != "foundation":
                        pair = [row[4], row[5]]
                        if pair not in out.setdefault(decl, []):
                            out[decl].append(pair)
    for r in read_json(index / "survivors.json", []):
        for pair in r.get("old_digests", []):
            if pair not in out.setdefault(r["old"], []):
                out[r["old"]].append(pair)
    return out


def read_json(path, default=None):
    path = pathlib.Path(path)
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else default


# -- which units are left out

def withheld_paths(files):
    """Tree-relative paths named by the withhold lists.  A list is population.workspaces.json (`files`),
    alternates.json (`workspace_versions`) or a plain JSON list of paths."""
    out, sources = set(), []
    for f in files:
        doc = read_json(f)
        if doc is None:
            continue
        before = len(out)
        if isinstance(doc, list):
            out.update(str(p) for p in doc)
        else:
            for row in doc.get("files", []) if isinstance(doc.get("files"), list) else []:
                if isinstance(row, dict) and row.get("successor"):
                    out.add(row["successor"])
            for rows in (doc.get("workspace_versions") or {}).values():
                for row in rows:
                    if isinstance(row, dict) and row.get("successor"):
                        out.add(row["successor"])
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

    lists = [] if a.include_unpublished else (a.withhold or [HERE / "population.workspaces.json", HERE / "alternates.json"])
    paths, list_sources = withheld_paths(lists)
    if not a.include_unpublished and not list_sources:
        raise SystemExit("no list of unpublished sources found (population.workspaces.json, alternates.json or "
                         "--withhold FILE); pass --include-unpublished to index every unit")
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
        table.setdefault(d["name"], []).append(
            [unit, d["kind"], r[0] if r else None, r[1] if r else None, an.B.dig[d["i"]], loose, int(top)])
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
    standing = {r["id"]: r for r in read_json(data / "account" / "residuals.json", [])}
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
        s = standing.get(f["id"])
        if s:
            f["standing"] = {"status": s.get("status"), "why": s.get("why")}
            if not clean(dumps(f["standing"])):
                f["standing"] = {"status": s.get("status"), "why": None}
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

    # deleted names and their survivors
    mapping_all = read_json(data / "account" / "mapping.json", [])
    mapping = []
    for r in mapping_all:
        if r.get("file") in held_files or r.get("survivor_file") in held_files:
            continue
        if not clean(dumps(r)):
            r = {k: v for k, v in r.items() if k != "why"}      # the reason may name an unpublished file
            if not clean(dumps(r)):
                continue
        mapping.append(r)

    # what each deleted declaration last was: carried from the index this build replaces, so that a file which
    # writes a consolidated declaration out again is answered with its survivor
    earlier = earlier_digests(tree.INDEX, {"foundation": pop.index["foundation"], "lean": pop.index["lean"],
                                           "reader": pop.index["tool"]}, tool_hashes())
    carried = 0
    for r in mapping:
        if r["old"] not in table and r["old"] in earlier and r["old"] not in held_only:
            r["old_digests"] = earlier[r["old"]]
            carried += 1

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
    (out / "survivors.json").write_text("[" + ",\n".join(dumps(r) for r in mapping) + "]\n", encoding="utf-8")
    files.append("survivors.json")

    account = read_json(data / "account" / "account.json") or {}
    coverage = read_json(data / "families" / "coverage.json") or {}
    unit_states = {}
    for u, r in pop.index["units"].items():
        key = r["tier"] + ":" + r["state"]
        unit_states[key] = unit_states.get(key, 0) + 1
    by_status = {}
    for f in fams:
        key = (f.get("standing") or {}).get("status") or "not classified"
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
            "residuals_sha256": sha_file(data / "account" / "residuals.json") if standing else None,
            "survivors_sha256": sha_file(data / "account" / "mapping.json") if mapping_all else None,
            "account_sha256": sha_file(data / "account" / "account.json") if account else None,
        },
        "tools": tool_hashes(),
        "counts": {
            "units": unit_states, "units_indexed": sum(1 for u in units if u),
            "declarations": counts["declarations"], "written_declarations": counts["written"],
            "families": len(fams), "families_by_class_and_standing": by_status,
            "deleted_names_with_survivor": len(mapping), "deleted_names_with_their_last_digest": carried,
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
            "survivor_records_dropped": len(mapping_all) - len(mapping),
            "to_include": "index.py build --include-unpublished (same inputs)",
        },
        "compression": {k: account.get(k) for k in ("base", "files", "lines", "declarations", "build", "names",
                                                     "digests_shared_by_several_declarations", "ledgers") if k in account},
        "coverage": {k: coverage.get(k) for k in ("units", "declarations") if k in coverage},
        "routine": routine_result(a.routine_result),
        "limits": [
            "Equal canonical digest means the same construction or statement up to the names of Cascade constants; "
            "it is established by structure, not by a proof search. Proved equivalences, converses and special "
            "cases are found only where a compiled theorem of the indexed population states them.",
            "A unit that did not compile is not indexed. Lean outside the pinned population (a workspace's own "
            "files, later commissions) is not indexed until a refresh.",
            "A lead class (loose copy, relabelled type, converse, half of an iff, reordered or swapped statement, "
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
                                                                   "families_reduced", "survivor_records_dropped")}}))


ROUTINE_KEYS = ("routine", "label", "commission", "verdict", "rounds", "declarations_deleted", "coverage",
                "negative_controls", "excluded_history", "supported_merges_remaining", "families_blocked", "foundation",
                "finished_at")


def routine_result(path):
    """The last result of the consolidation routine (`consolidate.py apply`), as it hands it over: counts and a
    verdict only, never a path or a name, so that the report can carry it whatever the tree holds."""
    doc = read_json(path) if path else None
    if not isinstance(doc, dict):
        return None
    out = {k: doc[k] for k in ROUTINE_KEYS if k in doc}
    if any(not isinstance(v, (str, int, type(None), dict)) for v in out.values()) or \
            any(not isinstance(n, (int, str, type(None))) for v in out.values() if isinstance(v, dict) for n in v.values()):
        raise SystemExit(f"{path} is not a routine result: values must be counts or short text")
    return out or None


def report(meta, fams):
    """REPORT.md: provenance, coverage, compression and what the finder still reports, for a reader with no tools."""
    s, c, lo = meta["source"], meta["counts"], meta["left_out"]
    L = ["# The consolidated population: coverage, compression and what remains", "",
         "Generated by `CascadeMemory/consolidation/index.py build`; do not edit. The same figures, and every family "
         "behind them, are read with `CascadeMemory/consolidation/existing.py coverage`, `residuals` and `family ID`.", "",
         "## What this describes", "",
         f"- Tree `{s['tree_root']}` at revision `{s['revision']}`, compiled and read on foundation build "
         f"`{s['foundation']}` ({s['foundation_kind']}); generated {meta['generated_at']}.",
         f"- Units read: " + ", ".join(f"{k} {v}" for k, v in sorted(c["units"].items())) + ".",
         f"- Declarations indexed: {c['declarations']} ({c['written_declarations']} written by someone; the rest are "
         "generated constants of the foundation, kept so that a new file's digests can be computed).",
         f"- Families: {c['families']}. Deleted names with a named survivor: {c['deleted_names_with_survivor']}."]
    if lo["applied"]:
        L.append(f"- Left out: {lo['units']} units ({lo['declarations']} declarations, {lo['written_declarations']} "
                 f"written) that reached the tree only from unpublished Lab workspaces; {lo['families_dropped']} "
                 f"families dropped and {lo['families_reduced']} reduced, {lo['survivor_records_dropped']} survivor "
                 "records dropped. A copy of a declaration held only there is not reported.")
    comp = meta.get("compression") or {}
    if comp:
        L += ["", "## Before and after", "", "| | before | now |", "|---|---:|---:|"]
        for label, key in (("Lean files in the tree", "files"), ("lines", "lines"), ("written declarations", "declarations")):
            row = comp.get(key) or {}
            if "before" in row:
                L.append(f"| {label} | {row['before']} | {row['after']} |")
        dg = comp.get("digests_shared_by_several_declarations")
        if dg:
            L.append(f"| digests carried by several declarations | {dg['before']} | {dg['after']} |")
        b = comp.get("build") or {}
        if b:
            L.append(f"| files that compile | {b.get('before_ok')} of {b.get('before_files')} | "
                     f"{(b.get('after') or {}).get('ok')} of {b.get('after_files')} |")
        nm = comp.get("names") or {}
        if nm:
            L += ["", f"Names declared before and nowhere now: {nm.get('declared_before_and_nowhere_now')}; declared in "
                  f"fewer files now: {nm.get('declared_in_fewer_files_now')}; new: {nm.get('new')}."]
    statuses = sorted({k for row in c["families_by_class_and_standing"].values() for k in row})
    L += ["", "## What the finder still reports, by class and standing", "",
          "| class | " + " | ".join(statuses) + " | all |", "|---|" + "---:|" * (len(statuses) + 1)]
    for cls, row in sorted(c["families_by_class_and_standing"].items()):
        L.append(f"| {cls} | " + " | ".join(str(row.get(k, 0)) for k in statuses) + f" | {sum(row.values())} |")
    r = meta.get("routine")
    if r:
        cov = ", ".join(f"{k} {v}" for k, v in sorted((r.get("coverage") or {}).items())) or "not recorded"
        nc = r.get("negative_controls") or {}
        L += ["", "## The consolidation routine's last result", "",
              f"`consolidate.py apply`, label `{r.get('label')}`, commission `{r.get('commission')}`, finished "
              f"{r.get('finished_at')}: **{r.get('verdict')}** before this index was written and checked.", "",
              f"- Rounds that changed the tree: {r.get('rounds')}; declarations deleted: {r.get('declarations_deleted')}.",
              f"- Files of the tree: {cov}. Negative controls: {nc.get('failed_as_expected', 0)} fail as expected, "
              f"{nc.get('compiled', 0)} compile (a compiling control is a failed check)."
              + (f" Excluded as declared history and not compared: {r['excluded_history']} file(s) (`excluded` above)."
                 if r.get("excluded_history") else ""),
              f"- Supported merges remaining: {r.get('supported_merges_remaining')}; families it could not carry out "
              f"or that wait on a decision: {r.get('families_blocked')}.",
              "- Only `clean` is a pass. `incomplete` means files that do not compile or were not read, `blocked` "
              "means families the engine cannot merge and no ledger has settled; "
              "`CascadeMemory/consolidation/consolidate.py status` in the workspace gives the detail."]
    L += ["", "## Limits", ""] + [f"- {x}" for x in meta["limits"]]
    return "\n".join(L) + "\n"


# -- check

def load_meta(index):
    meta = read_json(index / "META.json")
    if not meta or meta.get("schema") != SCHEMA:
        raise SystemExit(f"no index at {index} (META.json with schema {SCHEMA}); it is built by index.py build")
    return meta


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
    if build_id and build_id != meta["source"]["foundation"]:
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
            compared.append(f"the dump, families and account under {data}")
            dump_index = read_json(data / "dump" / "INDEX.json")
            keys = [r["key"] for u, r in sorted(dump_index["units"].items()) if r["state"] == "ok"]
            if families.h(*keys) != meta["source"]["dump_digest"]:
                bad.append(f"the dump under {data} is not the one the index was built from: rerun index.py build")
            elif sha_file(fam) != meta["source"]["families_sha256"]:
                bad.append(f"families.json under {data} is not the one the index was built from: rerun index.py build")
            for key, rel in (("residuals_sha256", "account/residuals.json"), ("survivors_sha256", "account/mapping.json"),
                             ("account_sha256", "account/account.json")):
                p = data / rel
                if p.is_file() and meta["source"].get(key) and sha_file(p) != meta["source"][key]:
                    bad.append(f"{rel} under {data} changed since the index was built: rerun index.py build")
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
    bp.add_argument("--data", help="the directory holding dump/, families/ and account/ (default: the data directory)")
    bp.add_argument("--out", help="where to write (default: the index directory of the checkout)")
    bp.add_argument("--include-unpublished", action="store_true")
    bp.add_argument("--revision-note", help="what --source-revision names when the tree is not exactly that commit "
                    "(for example a working revision with edits not yet committed); recorded in META.json")
    bp.add_argument("--routine-result", help="the consolidation routine's last result (written by consolidate.py), "
                    "summarized in META.json and REPORT.md")
    bp.add_argument("--withhold", action="append", type=pathlib.Path,
                    help="a list of tree paths to leave out (default: the two lists beside this file)")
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
