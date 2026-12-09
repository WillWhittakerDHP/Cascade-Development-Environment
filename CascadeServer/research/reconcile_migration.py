#!/usr/bin/env python3
"""Reconcile the research memory with the earlier register it was migrated from.

    reconcile_migration.py REGISTER_DIR MEMORY_RECORDS_DIR [--json OUT.json] [--markdown OUT.md]

REGISTER_DIR holds the earlier register's records (RESEARCH/records at the migration snapshot, R-YYYYMMDD-slug.md, TOML
frontmatter between +++ lines). MEMORY_RECORDS_DIR holds the memory's records (research/records, YYYY-MM-DD-slug.md,
YAML frontmatter). Read-only: it never writes to either. Origin and books are checked only where the memory still has
them: cards lost both in the provenance migration (9 Dec 2026), so check those against a memory checkout from before it.

It separates three things, so that nobody has to reread hundreds of records to learn whether the copy is faithful:
  1. transcription (mechanical, checked here): the original's title, body, sources, aliases, relations, books,
     status and disposition are all present in the migrated record;
  2. interpretation (listed here, judged by people): the kind, grade and version the migration assigned, and how an
     original status became a memory state;
  3. acceptance of the mathematics (the Owner's, never touched here).
"""
from __future__ import annotations

import argparse, difflib, json, posixpath, re, sys, tomllib
from pathlib import Path

import yaml

MIGRATED_MARK = "\n---\n\n*Migrated from the earlier register*"
REL_MAP = {"related": "relates", "requires": "depends_on", "refines": "refines"}
SYMMETRIC = {"relates"}                     # stored once, on either record
REPO_URL = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/"
OLD_HOME = "RESEARCH/records"               # where the earlier register's relative links were resolved from
LINK = re.compile(r"\]\(([^)\s]*)\)")
SNAPSHOT = None                             # set from --snapshot: permalinks must point at this commit


def norm(t: str) -> str:
    return " ".join((t or "").split())


def old_records(d: Path) -> dict:
    out = {}
    for f in sorted(d.glob("R-*.md")):
        t = f.read_text()
        m = re.match(r"\+\+\+\n(.*?)\n\+\+\+\n(.*)$", t, re.S)
        if not m:
            out[f.stem] = {"error": "no frontmatter"}; continue
        out[f.stem] = {"fm": tomllib.loads(m.group(1)), "body": m.group(2).strip()}
    return out


def new_records(d: Path) -> dict:
    out = {}
    for f in sorted(d.glob("*.md")):
        t = f.read_text()
        m = re.match(r"---\n(.*?)\n---\n(.*)$", t, re.S)
        if not m:
            out[f.stem] = {"error": "no frontmatter"}; continue
        out[f.stem] = {"fm": yaml.safe_load(m.group(1)) or {}, "body": m.group(2).strip()}
    return out


def new_id(old_id: str) -> str:
    m = re.match(r"^R-(\d{4})(\d{2})(\d{2})-(.+)$", old_id)
    return f"{m.group(1)}-{m.group(2)}-{m.group(3)}-{m.group(4)}" if m else old_id


def rels(fm):
    out = []
    for item in fm.get("relations") or []:
        if isinstance(item, dict):
            for k, v in item.items():
                if k != "note":
                    out.append((k, v))
    return out


def permalink_of(old_target: str) -> str | None:
    """The permalink the migration should have made for a relative link in the earlier register, or None if the
    target was already absolute (it must then be unchanged)."""
    if re.match(r"^[a-z][a-z0-9+.-]*:", old_target) or old_target.startswith("#"):
        return None
    path, frag = (old_target.split("#", 1) + [""])[:2]
    resolved = posixpath.normpath(posixpath.join(OLD_HOME, path))
    return resolved + ("#" + frag if frag else "")


def link_target_ok(old_target: str, new_target: str) -> bool:
    if old_target == new_target:
        return True
    want = permalink_of(old_target)
    if want is None or not new_target.startswith(REPO_URL):
        return False
    rev, _, rest = new_target[len(REPO_URL):].partition("/")
    if SNAPSHOT and not (rev.startswith(SNAPSHOT) or SNAPSHOT.startswith(rev)):
        return False
    return bool(re.fullmatch(r"[0-9a-f]{7,40}", rev)) and rest == want


def links_only(old_body: str, new_head: str):
    """(n, bad) if the texts are identical once link targets are set aside: n targets rewritten, bad the rewrites
    that don't point where the original pointed. None if the text itself differs."""
    if norm(LINK.sub("]()", old_body)) != norm(LINK.sub("]()", new_head)):
        return None
    a, b = LINK.findall(old_body), LINK.findall(new_head)
    pairs = list(zip(a, b))
    return sum(x != y for x, y in pairs), [f"{x} → {y}" for x, y in pairs if not link_target_ok(x, y)]


def title(body):
    m = re.match(r"#\s+(.+)", body or "")
    return m.group(1).strip() if m else ""


def compare(oid, o, n, new_by_id):
    """One record: what was transcribed faithfully, what differs, what was interpreted."""
    ofm, nfm = o["fm"], n["fm"]
    nbody = n["body"]
    i = nbody.find(MIGRATED_MARK)
    head = nbody[:i] if i >= 0 else nbody          # the original's text; the migration note follows the mark
    issues, interp = [], []
    # body and title
    if norm(head) == norm(o["body"]):
        body = "identical" if head.strip() == o["body"].strip() else "identical up to whitespace"
    elif (lk := links_only(o["body"], head)) is not None:
        n_rw, bad = lk
        body = f"identical up to link targets ({n_rw} rewritten to permalinks)"
        if bad:
            issues.append({"link_retargeted": bad[:12]})
    else:
        ratio = difflib.SequenceMatcher(None, norm(head), norm(o["body"])).ratio()
        body = f"differs (similarity {ratio:.3f})"
        diff = [ln for ln in difflib.unified_diff(o["body"].splitlines(), head.splitlines(), lineterm="", n=0)
                if ln[:1] in "+-" and not ln.startswith(("+++", "---"))]
        issues.append({"body": diff[:12]})
    if title(o["body"]) != title(nbody):
        issues.append({"title": [title(o["body"]), title(nbody)]})
    text = norm(nbody)
    # provenance
    missing_src = [s for s in ofm.get("sources") or [] if norm(s) not in text]
    if missing_src:
        issues.append({"sources_missing": missing_src})
    missing_alias = [a for a in ofm.get("aliases") or [] if a not in nbody]
    if missing_alias:
        issues.append({"aliases_missing": missing_alias})
    # Cards lost origin and books in the provenance migration (Owner, 9 Dec 2026); against a memory from before it,
    # both are still checked. Git keeps them either way.
    if "origin" in nfm and oid not in str(nfm.get("origin", "")) and oid not in nbody:
        issues.append({"origin": f"neither origin nor body names {oid}"})
    # disposition
    if ofm.get("disposition") and norm(ofm["disposition"]) not in text:
        issues.append({"disposition_missing": ofm["disposition"]})
    # relations: every original link, mapped, present
    have = {(r, t) for r, t in rels(nfm)}
    for k, rel in REL_MAP.items():
        for t in ofm.get(k) or []:
            target = new_id(t)
            back = (rel in SYMMETRIC and target in new_by_id and "fm" in new_by_id[target]
                    and (rel, new_id(oid)) in set(rels(new_by_id[target]["fm"])))
            if (rel, target) not in have and back:
                interp.append({"relation_stored_on_target": f"{k} {t} → {target} {rel} {new_id(oid)}"})
            elif (rel, target) not in have and not any(t2 == target for _r, t2 in have):
                issues.append({"relation_missing": f"{k} {t} → {rel} {target}"})
            elif (rel, target) not in have:
                interp.append({"relation_retyped": f"{k} {t} → {[r for r, t2 in have if t2 == target]}"})
    # books
    want_books = sorted({re.sub(r"^Book\s+", "", b) for b in ofm.get("targets") or []})
    if "books" in nfm and sorted(nfm.get("books") or []) != want_books:
        interp.append({"books": [ofm.get("targets"), nfm.get("books")]})
    # interpretive assignments
    ok, nk = ofm.get("kind"), nfm.get("kind")
    if ok != nk:
        interp.append({"kind": f"{ok} → {nk}"})
    if nfm.get("grade"):
        interp.append({"grade": nfm["grade"]})
        if nfm["grade"] in ("formal", "argued") and "lean" not in norm(o["body"]).lower():
            issues.append({"grade_above_conjectured": nfm["grade"]})
    interp.append({"version": nfm.get("version")})
    st, ns = ofm.get("status"), nfm.get("state")
    if st != "open" or (ns not in (None, "open")):
        interp.append({"status": f"{st} → {ns or '(no state: kind ' + str(nk) + ')'}"})
        if st and f"status `{st}`" not in nbody:
            issues.append({"status_not_recorded": st})
    note = re.search(r"\*Migration note:\*\s*(.+)", nbody)
    if note:
        interp.append({"migration_note": note.group(1).strip()[:300]})
    return {"old": oid, "new": new_id(oid), "body": body, "issues": issues, "interpretation": interp,
            "faithful": not issues}


def reconcile(reg: Path, mem: Path) -> dict:
    old, new = old_records(reg), new_records(mem)
    rows, missing = [], []
    for oid, o in old.items():
        nid = new_id(oid)
        if "error" in o or nid not in new or "error" in new[nid]:
            missing.append(oid); continue
        rows.append(compare(oid, o, new[nid], new))
    mapped = {new_id(o) for o in old}
    extra = sorted(i for i in new if i not in mapped)
    kinds = {}
    for r in rows:
        for x in r["interpretation"]:
            if "kind" in x:
                kinds[x["kind"]] = kinds.get(x["kind"], 0) + 1
    return {"register_records": len(old), "memory_records": len(new), "compared": len(rows),
            "missing_in_memory": missing, "memory_only": extra,
            "faithful": sum(r["faithful"] for r in rows), "with_issues": [r for r in rows if not r["faithful"]],
            "body": {k: sum(1 for r in rows if r["body"].startswith(k))
                     for k in ("identical up to link targets", "differs")} | {
                "identical": sum(1 for r in rows if r["body"].startswith("identical")
                                 and not r["body"].startswith("identical up to link targets"))},
            "kind_changes": dict(sorted(kinds.items(), key=lambda kv: -kv[1])),
            "status_changes": [{"record": r["new"], **x} for r in rows for x in r["interpretation"] if "status" in x],
            "grades": {g: sum(1 for r in rows for x in r["interpretation"] if x.get("grade") == g)
                       for g in ("formal", "argued", "conjectured", "remarked")},
            "rows": rows}


def markdown(res) -> str:
    L = ["# Migration reconciliation", "",
         f"- Earlier register: {res['register_records']} records. Memory: {res['memory_records']}.",
         f"- Compared: {res['compared']}. Missing in the memory: {len(res['missing_in_memory'])}"
         + (f" ({', '.join(res['missing_in_memory'])})" if res["missing_in_memory"] else "") + ".",
         f"- Only in the memory: {', '.join(res['memory_only']) or 'none'}.",
         f"- **Transcription faithful (mechanically checked): {res['faithful']} of {res['compared']}.** Bodies identical: "
         f"{res['body']['identical']}; identical up to link targets (checked to point where the original pointed): "
         f"{res['body']['identical up to link targets']}; differing: {res['body']['differs']}.",
         "", "## Interpretive decisions made by the migration (for review, not re-transcription)", "",
         "| original kind → memory kind | records |", "|---|---|"]
    L += [f"| {k} | {v} |" for k, v in res["kind_changes"].items()]
    L += ["", f"Grades assigned: {res['grades']}.", "", "Status mappings (every record whose original status was not `open`):", ""]
    L += [f"- `{x['record']}`: {x['status']}" for x in res["status_changes"]]
    L += ["", "## Records with transcription issues", ""]
    if not res["with_issues"]:
        L.append("None.")
    for r in res["with_issues"]:
        L.append(f"- `{r['new']}` (from `{r['old']}`): " + "; ".join(
            f"{k}: {json.dumps(v, ensure_ascii=False)[:300]}" for i in r["issues"] for k, v in i.items()))
    return "\n".join(L) + "\n"


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("register"); ap.add_argument("memory")
    ap.add_argument("--json"); ap.add_argument("--markdown")
    ap.add_argument("--snapshot", help="the register's commit: rewritten links must be permalinks at it")
    a = ap.parse_args(argv)
    global SNAPSHOT
    SNAPSHOT = a.snapshot
    res = reconcile(Path(a.register), Path(a.memory))
    if a.json:
        Path(a.json).write_text(json.dumps(res, indent=1, ensure_ascii=False))
    md = markdown(res)
    if a.markdown:
        Path(a.markdown).write_text(md)
    print(md if not a.markdown else md.split("## Interpretive")[0])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
