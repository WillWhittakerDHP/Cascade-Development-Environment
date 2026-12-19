#!/usr/bin/env python3
"""Before and after (CE-36): what the consolidation removed from the successor tree, over the fixed population.

    account.py snapshot [--dump DIR] --out FILE     the written declarations of the tree, per file, with digests
    account.py report --before FILE [--base REV]    ACCOUNT.md and account.json from the current dump and tree

`baseline.declarations.json` is the snapshot of the tree as first assembled (commit `--base`, default the commit
that added it).  The report compares it with the current dump (`finder.py dump` first): files, lines,
declarations by kind, the duplicate groups that remain, every name that is no longer declared anywhere, where a
deleted name is still mentioned, and the build.  Rerun it at any commit to see the residue.
"""
import argparse
import collections
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

DATA = tree.DATA
PREFIX = tree.TREE_PREFIX
IDENT = re.compile(r"(?<![\w.'»])[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
PRIVATE = re.compile(r"^_private\..*?\.0\.")


def snapshot(dump):
    import families
    an = families.Analysis(dump)
    pop = an.pop
    files = collections.defaultdict(list)
    groups = collections.Counter()
    for d in pop.decls:
        if not an.top(d):
            continue
        tier = pop.tier[d["unit"]]
        if tier == "maintained":
            continue
        dig = an.B.dig[d["i"]]
        if d["kind"] in families.DEF_KINDS | {"theorem"}:
            groups[dig] += 1
        if tier == "research":
            files[pop.file[d["unit"]][len(PREFIX):]].append([PRIVATE.sub("", d["name"]), d["kind"], dig])
    research_digs = {row[2] for rows in files.values() for row in rows}
    return {"schema": "CASCADE-CONSOLIDATION-DECLARATIONS-1",
            "input": {key: pop.index.get(key) for key in ("foundation", "foundation_kind", "build", "maintained_sources")},
            "units": {t: sum(1 for u in pop.unit_ids if pop.units[u]["tier"] == t) for t in ("foundation", "maintained", "research")},
            "files": {k: sorted(v) for k, v in sorted(files.items())},
            "shared_digests": sorted(d for d, n in groups.items() if n > 1 and d in research_digs)}


def extend(before, dump, added, note):
    """Files that joined the population after the baseline (workspace-only sources, divergent versions) enter
    the "before" side as they were when they were added."""
    import families
    an = families.Analysis(dump)
    pop = an.pop
    now = snapshot(dump)
    foundation = {an.B.dig[d["i"]] for d in pop.decls if an.top(d) and pop.tier[d["unit"]] == "foundation"
                  and d["kind"] in families.DEF_KINDS | {"theorem"}}
    took = [f for f in added if f in now["files"] and f not in before["files"]]
    for f in took:
        before["files"][f] = now["files"][f]
    count = collections.Counter(row[2] for rows in before["files"].values() for row in rows
                                if row[1] in families.DEF_KINDS | {"theorem"})
    shared = set(before["shared_digests"]) | {d for d, n in count.items() if n + (d in foundation) > 1}
    before["shared_digests"] = sorted(shared)
    before.setdefault("added_later", []).append({"note": note, "files": sorted(added), "with_declarations": sorted(took)})
    return before


def tree_stats(rev=None):
    """(files, lines) of the successor tree at a revision, or of the working tree."""
    if rev is None:
        files = tree.files()
        return len(files), sum((tree.ROOT / f).read_text(encoding="utf-8").count("\n") for f in files)
    out = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev, "--", PREFIX], capture_output=True, text=True,
                         cwd=tree.REPO, check=True).stdout.split("\n")
    names = [n for n in out if n.endswith(".lean")]
    lines = 0
    for n in names:
        lines += subprocess.run(["git", "show", f"{rev}:{n}"], capture_output=True, cwd=tree.REPO, check=True).stdout.count(b"\n")
    return len(names), lines


def kinds(snap):
    return collections.Counter(row[1] for rows in snap["files"].values() for row in rows)


def report(before, base, out_dir, base_stats=None):
    now = snapshot(DATA / "dump")
    build, status = tree.checked_build(out=tree.OUT)
    if now["input"].get("build") != build:
        raise SystemExit("the current dump and workspace build differ; run finder.py dump")
    b_names = collections.defaultdict(set)
    for f, rows in before["files"].items():
        for name, kind, dig in rows:
            b_names[name].add((f, kind, dig))
    n_names = collections.defaultdict(set)
    for f, rows in now["files"].items():
        for name, kind, dig in rows:
            n_names[name].add((f, kind, dig))
    b_count = sum(len(v) for v in before["files"].values())
    n_count = sum(len(v) for v in now["files"].values())
    newly = sorted(f for f in now["files"] if f not in before["files"])        # did not compile then, compile now
    newly_count = sum(len(now["files"][f]) for f in newly)
    lost = sorted(f for f in before["files"] if (tree.ROOT / f).is_file() and not status.get(f, {}).get("ok"))
    same_b = sum(len(v) for f, v in before["files"].items() if f not in lost)
    same_n = n_count - newly_count
    gone_names = sorted(n for n in b_names if n not in n_names)
    fewer = sorted(n for n in b_names if n in n_names and len(n_names[n]) < len(b_names[n]))
    new_names = sorted(n for n in n_names if n not in b_names)
    # where a name that is declared nowhere any more is still written
    words = collections.defaultdict(set)
    for rel in tree.files():
        for tok in set(IDENT.findall((tree.ROOT / rel).read_text(encoding="utf-8"))):
            parts = tok.split(".")
            for k in range(2, len(parts) + 1):
                words[".".join(parts[:k])].add(rel)
    not_read = {rel for rel in tree.files() if not status.get(rel, {}).get("ok")}
    lingering = {n: sorted(words[n]) for n in gone_names if "." in n and n in words}
    lingering_compiling = {n: [f for f in fs if f not in not_read] for n, fs in lingering.items()}
    lingering_compiling = {n: fs for n, fs in lingering_compiling.items() if fs}
    bf, bl = (base_stats["files"], base_stats["lines"]) if base_stats else tree_stats(base)
    later = before.get("added_later", [])
    bf += sum(len(e["files"]) for e in later)
    bl += sum(e.get("lines", 0) for e in later)
    nf, nl = tree_stats(None)
    b_status = json.loads((HERE / "baseline.build.json").read_text())
    b_ok = b_status.get("counts", {}).get("ok")
    if b_ok is not None:      # the files added later that compiled when they were added
        b_ok += sum(len(e.get("with_declarations", [])) for e in later)
    state = collections.Counter(row.get("state", "ok" if row.get("ok") else "failed") for rel, row in status.items()
                                if not tree.outside(rel) and (tree.ROOT / rel).is_file())
    removed_files = sorted(f for f in before["files"] if not (tree.ROOT / f).is_file())
    ledgers = {}
    for p in sorted((HERE / "ledger").glob("*.json")):
        doc = json.loads(p.read_text())
        if "result" in doc:
            ledgers[p.stem] = {"declarations_deleted": doc["result"]["declarations_deleted"],
                               "families_merged": doc["result"]["families_merged"],
                               "files_removed": len(doc["result"]["files_removed"])}
        elif "entries" in doc:
            ledgers[p.stem] = dict(collections.Counter(e.get("decision", "?") for e in doc["entries"]))
    doc = {
        "schema": "CASCADE-CONSOLIDATION-ACCOUNT-1",
        "base": base,
        "inputs": {"before": before.get("input"), "after": now.get("input")},
        "files": {"before": bf, "after": nf, "removed_that_held_declarations": removed_files},
        "lines": {"before": bl, "after": nl},
        "declarations": {"before": b_count, "after": n_count,
                         "in_files_compiling_both_times_or_removed": {"before": same_b, "after": same_n},
                         "in_files_that_compile_only_now": {"files": newly, "declarations": newly_count},
                         "files_that_compiled_before_and_not_now": lost,
                         "by_kind_before": dict(kinds(before)),
                         "by_kind_after": dict(kinds(now))},
        "names": {"declared_before_and_nowhere_now": len(gone_names), "declared_in_fewer_files_now": len(fewer),
                  "new": len(new_names)},
        "digests_shared_by_several_declarations": {"before": len(before["shared_digests"]),
                                                   "after": len(now["shared_digests"])},
        "deleted_names_still_written": {"in_files_that_compile": len(lingering_compiling),
                                        "only_in_files_that_do_not_compile": len(lingering) - len(lingering_compiling)},
        "build": {"before_ok": b_ok, "before_files": bf, "after": dict(state), "after_files": nf},
        "ledgers": ledgers,
    }
    (out_dir / "account.json").write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    (out_dir / "account.names.json").write_text(json.dumps(
        {"declared_before_and_nowhere_now": gone_names, "declared_in_fewer_files_now": fewer, "new": new_names,
         "still_written": lingering}, indent=0, sort_keys=True) + "\n")
    kb, kn = kinds(before), kinds(now)
    rows = "\n".join(f"| {k} | {kb.get(k, 0)} | {kn.get(k, 0)} | {kn.get(k, 0) - kb.get(k, 0):+d} |"
                     for k in sorted(set(kb) | set(kn)))
    led = "\n".join(f"| `{k}` | {json.dumps(v)} |" for k, v in ledgers.items())
    md = f"""# Before and after (CE-36)

Population: the successor tree as first assembled (commit `{base[:12]}`, pinned in `population.json`) together
with the files added to it since from sources outside Git ({"; ".join(e["note"] for e in later) or "none"}):
{bf} research Lean files, against the tree now. Written declarations are those of files that compile; generated
declarations are not counted. Regenerate with `finder.py dump && account.py report --before baseline.declarations.json`.

| | before | now | change |
|---|---:|---:|---:|
| Lean files in the tree | {bf} | {nf} | {nf - bf:+d} |
| lines | {bl} | {nl} | {nl - bl:+d} |
| written declarations, in the files that compiled before (kept or removed) | {same_b} | {same_n} | {same_n - same_b:+d} |
| written declarations, in {len(newly)} files that compile only now | — | {newly_count} | |
| digests carried by several declarations (a duplicate still to settle or a recorded coincidence) | {len(before["shared_digests"])} | {len(now["shared_digests"])} | {len(now["shared_digests"]) - len(before["shared_digests"]):+d} |
| files that compile | {b_ok} of {bf} | {state.get("ok", 0)} of {nf} | |

Declarations by kind:

| kind | before | now | change |
|---|---:|---:|---:|
{rows}

Files that compiled before and do not now: {len(lost)}{(" (" + ", ".join(lost[:5]) + ")") if lost else ""}.
Fewer files compile because fewer exist: {len(removed_files)} files that held declarations were removed once those
declarations were merged into a survivor (`account.json`, `removed_that_held_declarations`).

Names: {len(gone_names)} names declared before are declared nowhere now; {len(fewer)} more are declared in fewer
files than before (copies under one name merged); {len(new_names)} names are new (a characterization restated
against a survivor, or a renamed declaration). A deleted name is still written in {len(lingering_compiling)}
places in compiling files and {len(lingering) - len(lingering_compiling)} only in files that do not compile
(`account.names.json`, `still_written`).

Runs and engineers (`ledger/`):

| ledger | result |
|---|---|
{led}
"""
    (out_dir / "ACCOUNT.md").write_text(md)
    print(md)


def load_ledgers():
    """Every ledger under ledger/: the engine's runs (what it deleted, for which survivor) and the hand ledgers
    (one entry per family, with the decision and its reason)."""
    mapping, decisions = [], {}
    for p in sorted((HERE / "ledger").glob("*.json")):
        doc = json.loads(p.read_text())
        for fam in doc.get("families", []) if isinstance(doc.get("families"), list) else []:
            surv = fam.get("survivor") or {}
            for d in fam.get("deleted", []):
                mapping.append({"old": d.get("name"), "file": d.get("file"), "survivor": surv.get("name"),
                                "survivor_file": surv.get("file"), "ledger": p.stem, "family": fam.get("digest")})
        for e in doc.get("entries", []):
            fams = e.get("family")
            if isinstance(fams, str):       # one entry may decide a recurring group: its ids, separated by commas
                fams = [x for x in re.split(r"[,\s]+", fams) if x] if FAMILY_ID.match(fams) else [fams]
            elif not isinstance(fams, list):
                fams = [fams]
            for f in fams:
                if f:
                    was = decisions.get(f)
                    if (was and was["decision"] == "merged" and was["ledger"] in FOUNDATION_LEDGERS
                            and e.get("decision") == "needs-foundation"):
                        continue            # asked of the foundation by a research ledger, and done on the candidate
                    decisions[f] = {"decision": e.get("decision"), "why": e.get("why"), "ledger": p.stem,
                                    "survivor": e.get("survivor")}
            surv = e.get("survivor")
            surv = surv.get("name") if isinstance(surv, dict) else surv
            for d in (e.get("deleted") or []) + (e.get("bridges_deleted") or []):
                name = d.get("name") if isinstance(d, dict) else d
                mapping.append({"old": name, "file": d.get("file") if isinstance(d, dict) else None,
                                "survivor": surv, "survivor_file": None, "ledger": p.stem,
                                "family": fams[0] if fams else None,
                                "bridge": d in (e.get("bridges_deleted") or []),
                                "why": (e.get("why") or "")[:700] or None})
    return mapping, decisions


PINNED = ("CascadeMemory/Inherited/", "CascadeMemory/bridges/")
# Merges made on a foundation candidate branch: Cascade#4 (the first two) and the integration candidate Cascade#5.
FOUNDATION_LEDGERS = ("foundation", "p2-foundation", "s2-f-walks", "s2-f-syntax", "s2-f-verdict")


def tree_pinned(path):
    """A file of the tree that the `pinned` setting names: material brought in at a pin, kept as it came."""
    return path.startswith(tree.TREE_PREFIX) and tree.pinned(path[len(tree.TREE_PREFIX):])
FAMILY_ID = re.compile(r"[A-Z]-[0-9a-f]{16}\b")


def residuals(families_path, judgment_path, out_dir):
    """Every family the finder still reports, with where it stands: decided in a ledger (and why), left by the
    engine (and why), a pinned historical copy, inside the foundation, or not examined."""
    fam_doc = json.loads(pathlib.Path(families_path).read_text())
    fams = fam_doc["families"]
    mapping, decisions = load_ledgers()
    judgment = collections.defaultdict(list)
    if pathlib.Path(judgment_path).is_file():
        for j in json.loads(pathlib.Path(judgment_path).read_text()):
            judgment[j["digest"]].append(j["why"])
    rows = []
    for f in fams:
        ms = f["members"]
        live = [m for m in ms if not m["file"].startswith(PINNED) and not tree_pinned(m["file"])]
        tiers = {m["tier"] for m in ms}
        if f["id"] in decisions:
            d = decisions[f["id"]]
            status, why = d["decision"] or "decided", f"{d['why']} ({d['ledger']})"
            if status == "merged" and d["ledger"] in FOUNDATION_LEDGERS:
                status, why = "merged on the foundation candidate", (
                    "merged on the foundation candidate, which is not adopted; this dump reads the released foundation, "
                    "where the members still stand: " + why)
            elif status == "merged":
                status, why = "merged in part", "a ledger merged this family and the finder still reports members: " + why
            elif status in ("blocked", "untouched") and len(live) < 2 and len(ms) >= 2:
                # the block was against a pinned copy; pinned copies stay as history (README, the rule)
                status, why = "pinned history", ("the other members are pinned copies of research sources (Inherited/, "
                                                 f"bridges/), kept as history; {d['ledger']} had recorded it as {d['decision']}")
        elif len(live) < 2 and len(ms) >= 2:
            status, why = "pinned history", ("the other members are pinned: copies of research sources (Inherited/, "
                                             "bridges/) or pinned material of the tree, kept as history")
        elif tiers == {"foundation"}:
            evidence = fam_doc.get("input", {})
            kind = evidence.get("foundation_kind") or "unrecorded provenance"
            status, why = "foundation", f"inside the foundation used by this dump ({kind})"
        elif f.get("digest") in judgment:
            status, why = "left by the engine", "; ".join(sorted(set(judgment[f["digest"]])))
        else:
            status, why = "not examined", "no ledger names this family"
        rows.append({"id": f["id"], "class": f["class"], "status": status, "why": why,
                     "members": [{"name": m["name"], "file": m["file"]} for m in ms[:12]],
                     "member_count": len(ms)})
    (out_dir / "residuals.json").write_text(json.dumps(rows, indent=0, sort_keys=True, ensure_ascii=False) + "\n")
    (out_dir / "mapping.json").write_text(json.dumps(mapping, indent=0, sort_keys=True, ensure_ascii=False) + "\n")
    table = collections.Counter((r["class"], r["status"]) for r in rows)
    statuses = sorted({s for _, s in table})
    classes = sorted({c for c, _ in table})
    md = ["# What the finder still reports (CE-36)", "",
          "Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each",
          "one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its",
          "callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.", "",
          "| class | " + " | ".join(statuses) + " | all |", "|---|" + "---:|" * (len(statuses) + 1)]
    for c in classes:
        md.append(f"| {c} | " + " | ".join(str(table.get((c, s), 0)) for s in statuses) + f" | {sum(table.get((c, s), 0) for s in statuses)} |")
    md.append("| **all** | " + " | ".join(str(sum(table.get((c, s), 0) for c in classes)) for s in statuses) + f" | {len(rows)} |")
    md += ["", f"Deleted declarations with a named survivor: {len(mapping)}.", ""]
    (out_dir / "RESIDUALS.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sp = sub.add_parser("snapshot"); sp.add_argument("--dump"); sp.add_argument("--out", required=True)
    rp = sub.add_parser("report"); rp.add_argument("--before", required=True); rp.add_argument("--base")
    rp.add_argument("--base-stats", type=pathlib.Path, help="saved Git-only baseline stats for a workspace job")
    bp = sub.add_parser("base-stats")
    bp.add_argument("--base", required=True)
    bp.add_argument("--out", required=True, type=pathlib.Path)
    ep = sub.add_parser("extend"); ep.add_argument("--before", required=True); ep.add_argument("--files", required=True)
    ep.add_argument("--note", required=True)
    xp = sub.add_parser("residuals"); xp.add_argument("--families"); xp.add_argument("--judgment")
    a = ap.parse_args(argv)
    if a.cmd == "base-stats":
        base = subprocess.check_output(["git", "rev-parse", "--verify", f"{a.base}^{{commit}}"],
                                       cwd=tree.REPO, text=True).strip()
        files, lines = tree_stats(base)
        tree.write_json(a.out, {"base": base, "files": files, "lines": lines})
        return 0
    out = DATA / "account"
    if a.cmd == "residuals":
        out.mkdir(parents=True, exist_ok=True)
        residuals(a.families or DATA / "families" / "families.json", a.judgment or DATA / "migrate" / "judgment.json", out)
        return 0
    if a.cmd == "extend":
        before = json.loads(pathlib.Path(a.before).read_text())
        added = [l.strip() for l in pathlib.Path(a.files).read_text().split("\n") if l.strip()]
        doc = extend(before, DATA / "dump", added, a.note)
        pathlib.Path(a.before).write_text(json.dumps(doc, separators=(",", ":"), sort_keys=True) + "\n")
        print(json.dumps({"files": len(doc["files"]), "declarations": sum(len(v) for v in doc["files"].values()),
                          "shared_digests": len(doc["shared_digests"])}))
        return 0
    if a.cmd == "snapshot":
        doc = snapshot(pathlib.Path(a.dump) if a.dump else DATA / "dump")
        pathlib.Path(a.out).write_text(json.dumps(doc, separators=(",", ":"), sort_keys=True) + "\n")
        print(json.dumps({"files": len(doc["files"]), "declarations": sum(len(v) for v in doc["files"].values()),
                          "shared_digests": len(doc["shared_digests"])}))
        return 0
    before = json.loads(pathlib.Path(a.before).read_text())
    stats = tree.read_json(a.base_stats) if a.base_stats else None
    if a.base_stats and not stats:
        raise SystemExit(f"baseline stats are missing: {a.base_stats}")
    base = a.base or (stats["base"] if stats else "0c710500")
    if stats and base != stats["base"]:
        raise SystemExit("saved baseline stats do not match --base")
    out.mkdir(parents=True, exist_ok=True)
    report(before, base, out, stats)
    return 0


if __name__ == "__main__":
    sys.exit(main())
