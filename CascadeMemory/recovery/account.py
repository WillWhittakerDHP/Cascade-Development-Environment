#!/usr/bin/env python3
"""Recovery map (CE-35): account for every input of a snapshot (design §12, "Account for every input").

    python3 CascadeMemory/recovery/account.py [--snapshot COMMIT] [--out DIR]

Reads the snapshot pull.py wrote and nothing else. Writes map/<commit>/account.json (tables, measures, unknowns,
a reconciliation and one row per record) and map/<commit>/findings/account.jsonl. Every partition of the population
must sum to the pinned total; if one does not, the stage stops with the difference and writes nothing.

What is counted here and what is not. This stage counts records and the form of their citations (has a commit, has a
path, an archive, a workspace only, an adopted name). It does not resolve a citation to a declaration, read a Lean
file or judge any text: objects.py and text.py do that. "Without Lean" means the record cites no declaration; it
says nothing about whether its mathematics has been formalized somewhere.
"""
import argparse
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common  # noqa: E402

STAGE = "account"
KINDS = ("question", "hypothesis", "finding", "objection", "opportunity", "obligation", "decision", "note")
STATEFUL = ("question", "hypothesis", "obligation")
DISPOSITIONS = ("incorporated", "partly", "referenced", "outside")
FORMS = ("exp-commit+path", "exp-commit, no path", "archive", "workspace-only", "adopted-name",
         "release-build+path, no source", "other")
EXPERIMENTAL_FORMS = ("exp-commit+path", "exp-commit, no path", "archive", "workspace-only",
                      "release-build+path, no source")
RELEASE_BUILD = re.compile(r"\d+\.\d+\.\d+\+lean[\d.]+(?:-[0-9a-f]+)?")
HEX40 = re.compile(r"[0-9a-f]{40}")
OPEN_HEADING = re.compile(r"(?i)(?:[\d.]+\s*)?open\b")          # the service's rule for an account's Open… sections
SUBJECTS_DIR = "repo/CascadeMemory/subjects"


class Unreconciled(Exception):
    pass


# ----------------------------------------------------------------------------------------------- reading

def read_json(path, default=None):
    try:
        return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def load_snapshot(snap):
    """Everything this stage reads, and the digest of each input as pins.json records it."""
    snap = pathlib.Path(snap)
    pins = read_json(snap / "pins.json")
    if pins is None:
        raise SystemExit(f"{snap}: no pins.json (run pull.py first)")
    s = {"dir": snap, "pins": pins, "records": common.read_jsonl(snap / "records.jsonl"),
         "sweep": common.read_jsonl(snap / "sweep.jsonl") if (snap / "sweep.jsonl").is_file() else None,
         "workspaces": read_json(snap / "workspaces.json"), "lab_status": read_json(snap / "lab_status.json"),
         "commissions": common.read_jsonl(snap / "commissions.jsonl") if (snap / "commissions.jsonl").is_file() else None,
         "cards": read_json(snap / SUBJECTS_DIR / "cards.json")}
    s["legacy"] = {}
    for p in sorted((snap / SUBJECTS_DIR).glob("*/legacy.json")):
        s["legacy"][p.parent.name] = read_json(p, {})
    return s


def input_pins(snapshot, names):
    """{input: digest} for a stage's `inputs`, from pins.json (server inputs) and its repository file list."""
    pins = snapshot["pins"]
    out = {"memory_commit": pins.get("memory_commit")}
    for n in names:
        if n in (pins.get("inputs") or {}):
            out[n] = pins["inputs"][n].get("sha256")
    repo = pins.get("repository") or {}
    if repo.get("commit"):
        out["repository_commit"] = repo["commit"]
    for path, sha in sorted((repo.get("files") or {}).items()):
        if path.endswith(("cards.json", "legacy.json")):
            out[path] = sha
    return out


# ----------------------------------------------------------------------------------------------- one record

def exp_commit(c):
    """The repository commit a citation pins, if it gives one: an exp: source or build, or a bare commit as build."""
    for field in ("source", "build"):
        v = str(c.get(field) or "")
        if v.startswith("exp:"):
            m = re.match(r"exp:([0-9a-f]{7,40})", v)
            if m:
                return m.group(1)
    v = str(c.get("build") or "")
    return v if HEX40.fullmatch(v) else None


def citation_form(c):
    """The form of one citation: one of FORMS. A form says how the Lean is located, never whether it resolves."""
    if not isinstance(c, dict):
        return "other"
    src, build = str(c.get("source") or ""), str(c.get("build") or "")
    if src.startswith("archive:") or build.startswith("archive:"):
        return "archive"
    if exp_commit(c):
        return "exp-commit+path" if c.get("path") else "exp-commit, no path"
    if c.get("workspace") or (src and not src.startswith("exp:")):
        return "workspace-only"
    if RELEASE_BUILD.fullmatch(build):
        return "release-build+path, no source" if c.get("path") else "adopted-name"
    return "other"


def workspace_of(c):
    src = str(c.get("source") or "")
    return c.get("workspace") or (src.removeprefix("lab/") if src and not src.startswith(("exp:", "archive:")) else None)


def archive_of(c):
    for field in ("source", "build"):
        v = str(c.get(field) or "")
        if v.startswith("archive:"):
            return v.split()[0]
    return None


def open_sections(body):
    """The headings of a record's Open… sections that have text, by the service's rule (## to #### headings)."""
    marks = [(m.group(1).strip(), m.end()) for m in re.finditer(r"^#{2,4}\s+(.+)$", body or "", re.M)]
    starts = [m.start() for m in re.finditer(r"^#{2,4}\s+(.+)$", body or "", re.M)]
    out = []
    for i, (h, end) in enumerate(marks):
        nxt = starts[i + 1] if i + 1 < len(starts) else len(body)
        if OPEN_HEADING.match(h) and body[end:nxt].strip():
            out.append(h)
    return out


def version_family(v):
    v = str(v or "")
    if v.startswith("exp:"):
        return "exp:<commit>"
    if v.startswith("archive:"):
        return "archive:<sha256>"
    return v or "(none)"


def describe(rec, current_ids, placed):
    """The row of one record: everything the tables and findings are counted from."""
    rid = rec["id"]
    if str(rec.get("read", "ok")).startswith("unread"):
        return {"id": rid, "read": rec["read"], "current": bool(rec.get("current"))}
    cites = rec.get("citations")
    forms = [citation_form(c) for c in cites or []]
    kind, state = rec.get("kind"), rec.get("state")
    open_card = kind == "opportunity" or (kind in STATEFUL and (state or "open") == "open")
    sections = [] if open_card else open_sections(rec.get("body") or "")
    answered = sorted({x["from"] for x in rec.get("inbound") or []
                       if x.get("relation") in ("answers", "refutes") and x.get("from") in current_ids})
    row = {"id": rid, "read": rec.get("read", "ok"), "current": bool(rec.get("current")), "kind": kind,
           "grade": rec.get("grade"), "state": state, "version_flag": rec.get("version_flag"),
           "version": version_family(rec.get("version")), "revision": rec.get("revision"),
           "citations": None if cites is None else len(cites),
           "forms": {f: forms.count(f) for f in FORMS if f in forms},
           "open": "card" if open_card else "section" if sections else None,
           "open_sections": sections, "answered_by": answered,
           "origin": sorted(rec.get("origin_commissions") or []) if "origin_commissions" in rec else None,
           "subjects": {t["subject"]: t["disposition"] for t in placed.get(rid, [])},
           "earlier_revisions": sum(1 for r in rec.get("revisions") or [] if not r.get("current")),
           "revision_texts_missing": sum(1 for r in rec.get("revisions") or []
                                         if not r.get("current") and not isinstance(r.get("text"), dict)),
           "former_ids": None if "former_ids" not in rec else len(rec["former_ids"]),
           "reviews": None if "reviews" not in rec else len(rec["reviews"]),
           "superseded": bool(rec.get("superseded_by")),
           "carried_completely": any(c.get("complete") for c in rec.get("carried_by") or []),
           "carried_partly": any(not c.get("complete") for c in rec.get("carried_by") or [])}
    return row


# ----------------------------------------------------------------------------------------------- tables

def count(rows, key):
    out = {}
    for r in rows:
        k = key(r)
        out[k] = out.get(k, 0) + 1
    return out


def name(v):
    return "(none)" if v is None else str(v)


def cross(rows, key, title, tid, head, order=None, note=None):
    """A table of `key` against current / historical, with a total column."""
    cur, old = count([r for r in rows if r["current"]], key), count([r for r in rows if not r["current"]], key)
    keys = [k for k in (order or []) if k in cur or k in old] + sorted(k for k in set(cur) | set(old)
                                                                      if k not in (order or []))
    body = [[k, cur.get(k, 0), old.get(k, 0), cur.get(k, 0) + old.get(k, 0)] for k in keys]
    body.append(["total", sum(cur.values()), sum(old.values()), sum(cur.values()) + sum(old.values())])
    return {"id": tid, "title": title, "columns": [head, "current", "historical", "all"], "rows": body,
            **({"note": note} if note else {})}


def partition(parts, total, label):
    got = sum(parts.values())
    if got != total:
        raise Unreconciled(f"{label}: parts sum to {got}, the population is {total} ({parts})")
    return [[label, k, v] for k, v in parts.items()] + [[label, "sum", got]]


def lean_state(r):
    return "citations unread" if r["citations"] is None else "with Lean" if r["citations"] else "without Lean"


def citation_side(r):
    if r["citations"] is None:
        return "citations unread"
    exp = any(f in r["forms"] for f in EXPERIMENTAL_FORMS)
    adopted, other = "adopted-name" in r["forms"], "other" in r["forms"]
    if not r["citations"]:
        return "cites no Lean"
    return ("experimental and adopted" if exp and adopted else "experimental only" if exp
            else "adopted names only" if adopted else "other forms only" if other else "cites no Lean")


def build(snapshot):
    pins, recs = snapshot["pins"], snapshot["records"]
    total = len(recs)
    ids = {r["id"] for r in recs}
    if len(ids) != total:
        raise Unreconciled(f"records.jsonl has {total} lines and {len(ids)} distinct ids")
    current_ids = {r["id"] for r in recs if r.get("current")}
    cards = (snapshot["cards"] or {}).get("cards") or {}
    subjects = sorted((snapshot["cards"] or {}).get("subjects") or {})
    placed = {rid: c.get("treated") or [] for rid, c in cards.items()}
    rows = [describe(r, current_ids, placed) for r in recs]
    by_id = {r["id"]: r for r in rows}
    rec_by_id = {r["id"]: r for r in recs}
    read = [r for r in rows if not str(r["read"]).startswith("unread")]
    unread = [r for r in rows if str(r["read"]).startswith("unread")]
    findings, tables, measures, unknowns = [], [], [], []

    def measure(nm, value, unit="records", status="measured", note=None):
        measures.append({"name": nm, "value": value, "unit": unit, "status": status, **({"note": note} if note else {})})

    def card(rid):
        return common.member("card", rid, pin=(by_id.get(rid) or {}).get("revision"))

    # ---- the population, and the server's own count
    status = pins.get("research_status") or {}
    kinds = count(read, lambda r: r["kind"])
    if status.get("records") is not None and status["records"] != total:
        raise Unreconciled(f"records.jsonl has {total} records, research_status counted {status['records']}")
    if status.get("by_kind") and not unread and {k: v for k, v in status["by_kind"].items() if v} != kinds:
        raise Unreconciled(f"by kind: records.jsonl {kinds}, research_status {status['by_kind']}")
    recon = []
    recon += partition({"read": len(read), "unread": len(unread)}, total, "read + unread")
    recon += partition({"current": len(current_ids), "historical": total - len(current_ids)}, total,
                       "current + historical")
    recon += partition({**{k: kinds.get(k, 0) for k in KINDS if kinds.get(k)},
                        **{name(k): v for k, v in sorted(kinds.items(), key=lambda x: name(x[0])) if k not in KINDS},
                        **({"unread": len(unread)} if unread else {})}, total, "by kind")
    lean = count(read, lean_state)
    recon += partition({**{k: lean.get(k, 0) for k in ("with Lean", "without Lean")},
                        **({"citations unread": lean["citations unread"]} if lean.get("citations unread") else {}),
                        **({"unread": len(unread)} if unread else {})}, total, "with Lean + without Lean")
    in_subject = sum(1 for r in rows if r["id"] in cards)
    recon += partition({"in a subject's index": in_subject, "absent from the index": total - in_subject}, total,
                       "in a subject + not")
    for label, key in (("by grade", lambda r: name(r["grade"])), ("by state", lambda r: name(r["state"])),
                       ("by version flag", lambda r: name(r["version_flag"]))):
        c = count(read, key)
        recon += partition({**dict(sorted(c.items())), **({"unread": len(unread)} if unread else {})}, total, label)
    tables.append({"id": "reconciliation", "title": "Every partition sums to the pinned population",
                   "columns": ["partition", "part", "records"], "rows": recon,
                   "note": f"population {total} at memory commit {pins.get('memory_commit')}; research_status "
                           f"counted {status.get('records')}. The stage stops if any partition does not sum."})
    measure("records", total, note="every record of the research memory at the pinned commit")
    measure("current_records", len(current_ids), note="the register's records: not superseded, not completely carried")
    measure("historical_records", total - len(current_ids),
            note="retired: superseded, or completely carried into another record; kept unchanged as history")
    measure("unread_records", len(unread))

    tables.append(cross(read, lambda r: name(r["kind"]), "Records by kind", "by-kind", "kind", KINDS))
    tables.append(cross(read, lambda r: name(r["grade"]), "Records by grade", "by-grade", "grade",
                        ("formal", "argued", "conjectured", "remarked"),
                        note="questions, opportunities, obligations and decisions carry no grade"))
    tables.append(cross(read, lambda r: f"{name(r['kind'])} / {name(r['state'])}", "Records by kind and state",
                        "by-state", "kind / state"))
    tables.append(cross(read, lambda r: name(r["version_flag"]), "Records by version flag", "by-version-flag",
                        "version flag", ("current", "checked", "unchecked", "experimental", "historical"),
                        note="the server's flag against the active release; a version difference is not staleness"))
    tables.append(cross(read, lambda r: r["version"], "Records by the version they pin", "by-version", "version",
                        note="exp:<commit> and archive:<sha256> group every such pin; the pins are in records.jsonl"))

    # ---- current and historical
    hist = [r for r in read if not r["current"]]
    how = count(hist, lambda r: "superseded" if r["superseded"] else "carried completely"
                if r["carried_completely"] else "retired, successor not read from relations")
    revised = [r for r in read if r["earlier_revisions"]]
    former_known = [r for r in read if r["former_ids"] is not None]
    tables.append({"id": "current-historical", "title": "Current and historical material",
                   "columns": ["what", "records", "note"], "rows": [
                       ["current records", len(current_ids), "listed by the register"],
                       ["historical: superseded", how.get("superseded", 0), "another record supersedes it"],
                       ["historical: carried completely", how.get("carried completely", 0),
                        "a record carries it and says the carry is complete"],
                       ["historical: successor not read from relations",
                        how.get("retired, successor not read from relations", 0), "retired by the server's reading"],
                       ["current records partly carried elsewhere",
                        sum(1 for r in read if r["current"] and r["carried_partly"]),
                        "a record carries part of it; it stays current"],
                       ["records revised in place", len(revised), "at least one earlier revision"],
                       ["earlier revisions", sum(r["earlier_revisions"] for r in read), "texts in revisions.jsonl"],
                       ["earlier revisions whose text was not found",
                        sum(r["revision_texts_missing"] for r in read), "not in the memory's history"],
                       ["records with a former dated id", sum(1 for r in former_known if r["former_ids"]),
                        f"known for {len(former_known)} records; the server does not give it for retired ones"],
                       ["records with reviews", sum(1 for r in read if r["reviews"]), "review texts are not served"],
                   ]})
    measure("records_revised_in_place", len(revised))
    measure("earlier_revisions", sum(r["earlier_revisions"] for r in read), "revisions")
    if len(former_known) < len(read):
        unknowns.append({"what": "former ids of retired records", "count": len(read) - len(former_known),
                         "why": "research_get lists former_ids for current records only"})

    # ---- Lean: material with and without citations, and the forms of the citations
    tables.append(cross(read, lambda r: f"{name(r['kind'])} / {lean_state(r)}", "Records with and without Lean "
                        "citations", "lean", "kind / Lean", note="without Lean: the record cites no declaration"))
    form_cites = {f: sum(r["forms"].get(f, 0) for r in read) for f in FORMS}
    form_recs = {f: sum(1 for r in read if f in r["forms"]) for f in FORMS}
    form_cur = {f: sum(1 for r in read if f in r["forms"] and r["current"]) for f in FORMS}
    meaning = {"exp-commit+path": "a repository commit and a file path",
               "exp-commit, no path": "a repository commit, no path (the file has to be found)",
               "archive": "an archive named by digest (not a repository commit)",
               "workspace-only": "a Lab workspace or branch, never a commit",
               "adopted-name": "a release build and a name only: an adopted declaration by name",
               "release-build+path, no source": "a path and a release build, no commit, archive or workspace",
               "other": "none of the above"}
    tables.append({"id": "citation-forms", "title": "Forms of the Lean citations (how the Lean is located)",
                   "columns": ["form", "citations", "records", "current records", "meaning"],
                   "rows": [[f, form_cites[f], form_recs[f], form_cur[f], meaning[f]] for f in FORMS]
                   + [["total", sum(form_cites.values()), sum(1 for r in read if r["citations"]),
                       sum(1 for r in read if r["citations"] and r["current"]), "a record may use several forms"]],
                   "note": "forms only; objects.py resolves the citations. Citations are each record's `lean` and "
                           "`indexed_lean` as the sources read gives them."})
    flags = {"gives a repository commit": lambda c: bool(exp_commit(c)),
             "gives a path": lambda c: bool(c.get("path")),
             "written with an exp: pin": lambda c: any(str(c.get(f) or "").startswith("exp:") for f in ("source", "build")),
             "bare commit as build": lambda c: bool(HEX40.fullmatch(str(c.get("build") or ""))),
             "names a release build": lambda c: bool(RELEASE_BUILD.fullmatch(str(c.get("build") or ""))),
             "names a workspace": lambda c: bool(workspace_of(c)),
             "carries a receipt or verification reference":
                 lambda c: any(k in c for k in ("receipt", "verify_receipt", "verification_ref", "verification_job")),
             "marked not re-elaborated": lambda c: "not re-elaborated" in str(c.get("build") or "")}
    all_cites = [(r["id"], c) for r in recs for c in r.get("citations") or [] if isinstance(c, dict)]
    tables.append({"id": "citation-flags", "title": "What the citations carry (not exclusive)",
                   "columns": ["flag", "citations", "records"],
                   "rows": [[f, sum(1 for _i, c in all_cites if fn(c)), len({i for i, c in all_cites if fn(c)})]
                            for f, fn in flags.items()]})
    tables.append(cross(read, citation_side, "Experimental and adopted citations by record", "experimental-adopted",
                        "the record cites", ("experimental only", "adopted names only", "experimental and adopted",
                                             "other forms only", "cites no Lean"),
                        note="experimental: located by a commit, archive, workspace or path; adopted: a release "
                             "build and a name. Whether a name is in the adopted build is for objects.py."))
    without = [r for r in read if r["citations"] == 0]
    measure("records_without_lean", len(without), note="cite no declaration")
    measure("current_records_without_lean", sum(1 for r in without if r["current"]))
    measure("lean_citations", sum(form_cites.values()), "citations")
    measure("distinct_cited_declarations", len({str(c.get("decl")) for _i, c in all_cites}), "names",
            note="distinct `decl` strings as written; not resolved")

    # ---- maintained subjects
    rows_s, moved, gone = [], [], []
    for s in subjects:
        mine = {rid: t for rid, c in cards.items() for t in c.get("treated") or [] if t.get("subject") == s}
        legacy = (snapshot["legacy"].get(s) or {}).get("cards") or {}
        for d in DISPOSITIONS + tuple(sorted({t["disposition"] for t in mine.values()} - set(DISPOSITIONS))):
            sel = [rid for rid, t in mine.items() if t["disposition"] == d]
            same = [rid for rid in sel if rid in by_id and by_id[rid].get("revision") == cards[rid].get("card_revision")]
            diff = [rid for rid in sel if rid in by_id and by_id[rid].get("revision") not in
                    (None, cards[rid].get("card_revision"))]
            absent = [rid for rid in sel if rid not in by_id or by_id[rid].get("revision") is None]
            retired = [rid for rid in sel if rid in by_id and not by_id[rid]["current"]]
            rows_s.append([s, d, len(sel), len(same), len(diff), len(absent), len(retired)])
            moved += [(s, rid) for rid in diff]
            gone += [(s, rid, "not in the memory at this commit" if rid not in by_id else "unread") for rid in absent]
            gone += [(s, rid, "now historical") for rid in retired]
        rows_s.append([s, "all dispositions", len(mine), "", "", "", ""])
        if set(legacy) != set(mine):
            findings.append(common.finding(
                STAGE, "subject-index-differs", "accounting", [common.member("subject", s)],
                {"only_in_legacy": sorted(set(legacy) - set(mine)), "only_in_cards_json": sorted(set(mine) - set(legacy))},
                f"{s}: legacy.json and cards.json do not list the same cards.", work="mechanical",
                group="subject-index-differs"))
    tables.append({"id": "subjects", "title": "Maintained subjects: what became of the inherited cards",
                   "columns": ["subject", "disposition", "cards", "source revision unchanged", "source revised since",
                               "source absent or unread", "source now historical"], "rows": rows_s,
                   "note": "from cards.json and each legacy.json at the pinned repository commit. Only incorporated "
                           "and partly mean the subject states the card's mathematics; no disposition removes a "
                           "card, and every disposed card is still in the memory unless a column says otherwise."})
    distinct = sorted(cards)
    tables.append({"id": "subjects-population", "title": "The population against the subjects' index",
                   "columns": ["what", "records"], "rows": [
                       ["cards with a disposition (distinct)", len(distinct)],
                       ["of them, in the memory at this commit", in_subject],
                       ["of them, in more than one subject",
                        sum(1 for c in cards.values() if len({t["subject"] for t in c.get("treated") or []}) > 1)],
                       ["records absent from the index", total - in_subject],
                       ["current records absent from the index", sum(1 for r in rows if r["current"] and r["id"] not in cards)],
                       ["historical records absent from the index",
                        sum(1 for r in rows if not r["current"] and r["id"] not in cards)]]})
    measure("records_with_a_disposition", in_subject)
    measure("records_absent_from_subject_index", total - in_subject)
    for s, rid in moved:
        t = next(t for t in cards[rid]["treated"] if t["subject"] == s)
        findings.append(common.finding(
            STAGE, "disposition-source-moved", "accounting", [card(rid), common.member("subject", s)],
            {"subject": s, "disposition": t["disposition"], "revision_read": cards[rid].get("card_revision"),
             "revision_now": by_id[rid]["revision"]},
            f"{s} disposed of {rid} as {t['disposition']} at revision {cards[rid].get('card_revision')}; the card is "
            f"now at {by_id[rid]['revision']}.",
            evidence=[{"what": "the revision the subject read", "source": f"{SUBJECTS_DIR.removeprefix('repo/')}/cards.json",
                       "excerpt": str(cards[rid].get("card_revision"))}],
            work="specialist", group=f"disposition-source-moved:{s}", reach={"cards": 1, "subjects": 1},
            at_risk="what the card gained or changed since the subject read it is not in the subject's account"))
    for s, rid, why in gone:
        findings.append(common.finding(
            STAGE, "disposed-card-not-current", "accounting", [common.member("card", rid), common.member("subject", s)],
            {"subject": s, "why": why, "revision_read": cards[rid].get("card_revision")},
            f"{s} has a disposition for {rid}, which is {why}.", work="specialist",
            group=f"disposed-card-not-current:{s}", reach={"cards": 1, "subjects": 1}))
    served = {r["id"]: sorted((t.get("subject"), t.get("disposition")) for t in (r.get("maintained") or {}).get("treated") or [])
              for r in recs if r.get("maintained")}
    local = {rid: sorted((t["subject"], t["disposition"]) for t in c.get("treated") or []) for rid, c in cards.items()
             if rid in by_id}
    if snapshot["cards"] is not None and served != local:
        differ = sorted(k for k in set(served) | set(local) if served.get(k) != local.get(k))
        index_commits = sorted({(r.get("maintained") or {}).get("index_commit") for r in recs if r.get("maintained")} - {None})
        findings.append(common.finding(
            STAGE, "server-index-differs", "accounting", [common.member("file", "CascadeMemory/subjects/cards.json",
                                                                         pin=(pins.get("repository") or {}).get("commit"))],
            {"cards": differ, "server_index_commits": index_commits},
            f"The server's generated `maintained` field and cards.json at the pinned repository commit disagree on "
            f"{len(differ)} card(s).", work="mechanical", group="server-index-differs", reach={"cards": len(differ)}))

    # ---- unresolved work
    def cur_hist(sel):
        return [sum(1 for r in sel if r["current"]), sum(1 for r in sel if not r["current"])]
    opens = {k: [r for r in read if r["kind"] == k and r["open"] == "card"] for k in ("question", "obligation", "hypothesis")}
    opp = [r for r in read if r["kind"] == "opportunity"]
    obj = [r for r in read if r["kind"] == "objection"]
    unanswered = [r for r in obj if not r["answered_by"]]
    with_open = [r for r in read if r["open"] == "section"]
    candidates = [r for r in read if r["state"] == "open" and r["answered_by"]]
    in_subj_open = [r for r in read if r["open"] and r["subjects"]]
    tables.append({"id": "unresolved", "title": "Unresolved work", "columns": ["what", "current", "historical", "note"],
                   "rows": [
                       ["open questions", *cur_hist(opens["question"]), "kind question, state open"],
                       ["open obligations", *cur_hist(opens["obligation"]), "kind obligation, state open"],
                       ["open hypotheses", *cur_hist(opens["hypothesis"]), "kind hypothesis, state open"],
                       ["opportunities", *cur_hist(opp), "an opportunity is open by kind"],
                       ["objections", *cur_hist(obj), ""],
                       ["objections no current record answers or refutes", *cur_hist(unanswered),
                        "as the objections view reads it"],
                       ["other records with Open… sections", *cur_hist(with_open),
                        "headings that begin Open, by the service's rule"],
                       ["Open… sections in those records", sum(len(r["open_sections"]) for r in with_open if r["current"]),
                        sum(len(r["open_sections"]) for r in with_open if not r["current"]), "sections, not records"],
                       ["open records something answers or refutes", *cur_hist(candidates),
                        "settlement candidates: settling is a deliberate act"],
                       ["open or Open…-bearing records a subject has a disposition for", *cur_hist(in_subj_open),
                        "the disposition does not settle them"]],
                   "note": "historical open records were retired while open: their question is in the record that "
                           "carries or supersedes them (records.jsonl `now`). Items inside a record are text.py's."})
    measure("open_inquiry_records_current",
            sum(1 for k in opens for r in opens[k] if r["current"]) + sum(1 for r in opp if r["current"]),
            note="current open questions, obligations and hypotheses, and opportunities")
    measure("current_records_with_open_sections", sum(1 for r in with_open if r["current"]))
    measure("unanswered_objections_current", sum(1 for r in unanswered if r["current"]))
    for r in unanswered:
        if r["current"]:
            findings.append(common.finding(
                STAGE, "unanswered-objection", "accounting", [card(r["id"])], {"revision": r["revision"], "answers": []},
                f"Objection {r['id']} has no current record that answers or refutes it.", work="specialist",
                group="unanswered-objection", reach={"cards": 1},
                at_risk="an objection consolidated away with the record it objects to"))

    # ---- placement: the inquiries no subject has taken up
    def origin_keys(r):
        return ["(origin unread)"] if r["origin"] is None else r["origin"] or ["(no origin commission)"]
    unplaced, origins, origin_rows = {}, {}, []
    for r in read:
        for o in origin_keys(r):
            origins.setdefault(o, []).append(r)
            if r["current"] and not r["subjects"]:
                unplaced.setdefault(o, []).append(r)
    for o in sorted(origins):
        sel = origins[o]
        origin_rows.append([o, sum(1 for r in sel if r["current"]), sum(1 for r in sel if not r["current"]),
                            sum(1 for r in sel if r["subjects"]), len(unplaced.get(o, [])),
                            sum(1 for r in sel if r["current"] and r["open"])])
    multi = sum(1 for r in read if r["origin"] and len(r["origin"]) > 1)
    tables.append({"id": "origins", "title": "Records by the commission they were created under",
                   "columns": ["origin commission", "current", "historical", "with a disposition",
                               "current, in no subject", "current and open"], "rows": origin_rows,
                   "note": f"origin as the server reads it from the memory's history; {multi} record(s) name more "
                           "than one origin and are counted under each, so the columns do not sum to the population"})
    measure("origin_commissions", len([o for o in origins if not o.startswith("(")]), "commissions",
            note="commissions under which at least one record was created")
    for o, sel in sorted(unplaced.items()):
        ids_ = sorted(r["id"] for r in sel)
        findings.append(common.finding(
            STAGE, "unplaced-inquiry", "placement", [common.member("commission", o)], {"cards": ids_},
            f"{len(ids_)} current record(s) created under {o} are in no maintained subject.",
            work="unexamined", group=f"unplaced-inquiry:{o}",
            reach={"cards": len(ids_), "open": sum(1 for r in sel if r["open"]),
                   "without_lean": sum(1 for r in sel if r["citations"] == 0),
                   "with_lean": sum(1 for r in sel if r["citations"])},
            at_risk="open questions, obligations and material without Lean have no home but these cards"))

    # ---- missing evidence
    ws_state = {}
    for w in snapshot["workspaces"] or []:
        if isinstance(w, dict) and w.get("ws"):
            ws_state[w["ws"]] = w
    by_ws, by_archive, unpinned, not_re = {}, {}, {}, {}
    for rid, c in all_cites:
        f = citation_form(c)
        if f == "workspace-only":
            by_ws.setdefault(workspace_of(c) or "(unnamed)", {}).setdefault(rid, []).append(str(c.get("decl")))
        elif f == "archive":
            by_archive.setdefault(archive_of(c), {}).setdefault(rid, []).append(str(c.get("decl")))
        elif f in ("release-build+path, no source", "other"):
            unpinned.setdefault(rid, []).append(str(c.get("decl")))
        if "not re-elaborated" in str(c.get("build") or ""):
            not_re.setdefault(rid, []).append(str(c.get("decl")))
    ws_rows = []
    for w in sorted(by_ws):
        meta = ws_state.get(w)
        state = ("not in the workspace list" if meta is None else
                 "workspace list unread" if snapshot["workspaces"] is None else
                 "retired" if meta.get("retired_at") else "live")
        if snapshot["workspaces"] is None:
            state = "workspace list unread"
        ws_rows.append([w, state, (meta or {}).get("commission") or "", len(by_ws[w]),
                        sum(len(v) for v in by_ws[w].values())])
        for rid, decls in sorted(by_ws[w].items()):
            findings.append(common.finding(
                STAGE, "workspace-only-lean", "evidence", [card(rid), common.member("workspace", w, pin=(meta or {}).get("branch"))],
                {"revision": by_id[rid]["revision"], "workspace": w, "state": state, "declarations": sorted(set(decls))},
                f"{rid} cites {len(set(decls))} declaration(s) by workspace {w} ({state}), with no commit.",
                work="mechanical", group=f"workspace-only-lean:{w}", reach={"cards": 1, "decls": len(set(decls))},
                at_risk="a workspace can be edited or retired; Lean never published at a commit has no durable pin"))
    tables.append({"id": "workspace-only", "title": "Lean cited by workspace only",
                   "columns": ["workspace", "state", "commission", "records", "citations"], "rows": ws_rows,
                   "note": "the citation names a workspace or branch and no commit. Whether the same file was later "
                           "published at a commit is for objects.py; a workspace's files are not listed here."})
    arch_rows = []
    for a in sorted(by_archive):
        arch_rows.append([a, len(by_archive[a]), sum(len(v) for v in by_archive[a].values())])
        for rid, decls in sorted(by_archive[a].items()):
            findings.append(common.finding(
                STAGE, "archive-citation", "evidence", [card(rid), common.member("file", a)],
                {"revision": by_id[rid]["revision"], "archive": a, "declarations": sorted(set(decls))},
                f"{rid} cites {len(set(decls))} declaration(s) in {a[:30]}…, an archive this snapshot cannot read.",
                work="owner", group=f"archive-citation:{a}", reach={"cards": 1, "decls": len(set(decls))},
                at_risk="the cited Lean is only in the archive; whether it is staged where a reader can open it is "
                        "not established here (#435)"))
    tables.append({"id": "archives", "title": "Lean cited in archives", "columns": ["archive", "records", "citations"],
                   "rows": arch_rows, "note": "an archive is named by its digest; none was opened (#435)"})
    for rid, decls in sorted(unpinned.items()):
        findings.append(common.finding(
            STAGE, "citation-without-pin", "evidence", [card(rid)],
            {"revision": by_id[rid]["revision"], "declarations": sorted(set(decls))},
            f"{rid} cites {len(set(decls))} declaration(s) with a path or name but no commit, archive or workspace.",
            work="mechanical", group="citation-without-pin", reach={"cards": 1, "decls": len(set(decls))}))
    for rid, decls in sorted(not_re.items()):
        findings.append(common.finding(
            STAGE, "not-re-elaborated", "evidence", [card(rid)],
            {"revision": by_id[rid]["revision"], "declarations": sorted(set(decls))},
            f"{rid} cites {len(set(decls))} declaration(s) its own citation marks as not re-elaborated.",
            work="mechanical", group="not-re-elaborated", reach={"cards": 1, "decls": len(set(decls))}))
    for r in read:
        if r["revision_texts_missing"]:
            findings.append(common.finding(
                STAGE, "revision-text-missing", "evidence", [card(r["id"])],
                {"revision": r["revision"], "missing": r["revision_texts_missing"]},
                f"{r['id']} has {r['revision_texts_missing']} earlier revision(s) whose text the memory's history "
                "did not return.", work="unexamined", group="revision-text-missing", reach={"cards": 1}))
    for r in unread:
        findings.append(common.finding(
            STAGE, "unread-record", "evidence", [common.member("card", r["id"])], {"read": r["read"]},
            f"{r['id']} could not be read: {r['read']}.", work="unexamined", group="unread-record", reach={"cards": 1}))
    partial = [r for r in read if str(r["read"]).startswith("partial")]
    for r in partial:
        findings.append(common.finding(
            STAGE, "partly-read-record", "evidence", [card(r["id"])], {"read": r["read"]},
            f"{r['id']} was read in part: {r['read']}.", work="unexamined", group="partly-read-record", reach={"cards": 1}))
    dangling = {}
    for rec in recs:
        for rel in rec.get("relations_out") or []:
            if rel.get("target") and rel["target"] not in ids:
                dangling.setdefault(rec["id"], []).append(f"{rel.get('relation')} {rel['target']}")
    for rid, rels in sorted(dangling.items()):
        findings.append(common.finding(
            STAGE, "relation-to-missing-record", "evidence", [card(rid)], {"relations": sorted(rels)},
            f"{rid} has {len(rels)} relation(s) to something that is not a record at this commit.",
            work="unexamined", group="relation-to-missing-record", reach={"cards": 1}))
    # the experimental index: what the server shows of the files it refuses
    exp = (((snapshot["lab_status"] or {}).get("structural_index") or {}).get("experimental")) or None
    cited_files = {}
    for rid, c in all_cites:
        commit = exp_commit(c)
        if commit and c.get("path"):
            cited_files.setdefault((commit, c["path"]), set()).add(rid)
    refused_rows = []
    if exp is not None:
        for f in exp.get("failures") or []:
            commit = str(f.get("source") or "").removeprefix("exp:")
            who = sorted(cited_files.get((commit, f.get("path")), set()))
            refused_rows.append([f"{f.get('source')}:{f.get('path')}", f.get("state") or "", len(who)])
            if who:
                findings.append(common.finding(
                    STAGE, "index-refused-file", "evidence",
                    [common.member("file", f"{f.get('source')}:{f.get('path')}", pin=f.get("source"))],
                    {"source": f.get("source"), "path": f.get("path"), "state": f.get("state"), "cards": who},
                    f"The experimental index did not compile {f.get('path')} at {str(f.get('source'))[:16]}; "
                    f"{len(who)} record(s) cite it at that commit.",
                    evidence=[{"what": "the index's error", "source": "lab_status.json structural_index.experimental",
                               "excerpt": " ".join(str(f.get("error") or "").split())[:200]}],
                    work="mechanical", group="index-refused-file", reach={"cards": len(who)},
                    at_risk="its declarations are outside the index: the sweep and name lookups do not see them"))
        shown, not_compiled = len(exp.get("failures") or []), exp.get("units_not_compiled")
        if isinstance(not_compiled, int) and not_compiled > shown:
            unknowns.append({"what": "experimental units the index refuses, beyond those the server shows",
                             "count": not_compiled - shown,
                             "why": "lab_status shows a capped list; the full unit list has no read route"})
    else:
        unknowns.append({"what": "the experimental index", "count": None, "why": "lab_status.json was not pulled"})
    tables.append({"id": "index-refused", "title": "Files the experimental index refuses (as far as the server shows)",
                   "columns": ["file", "state", "records citing it at that commit"], "rows": sorted(refused_rows),
                   "note": None if exp is None else
                   f"the index reports {exp.get('units')} units: {exp.get('units_indexed')} indexed, "
                   f"{exp.get('units_not_compiled')} not compiled, {exp.get('units_to_retry')} to retry; "
                   f"{len(refused_rows)} failures are shown"})
    ev_rows = [
        ["records not read", len(unread), "listed by the server, no read returned"],
        ["records read in part", len(partial), "sources or revisions not returned"],
        ["records citing an archive", len({r for a in by_archive.values() for r in a}),
         f"{len(by_archive)} archive(s); none opened, staging not established (#435)"],
        ["records citing Lean by workspace only", len({r for w in by_ws.values() for r in w}),
         f"{len(by_ws)} workspace(s): " + ", ".join(f"{v} {k}" for k, v in sorted(count(ws_rows, lambda x: x[1]).items()))],
        ["records with a citation that has no commit, archive or workspace", len(unpinned), "path or name only"],
        ["records with a citation marked not re-elaborated", len(not_re), "by the citation's own wording"],
        ["records with an earlier revision whose text was not found", sum(1 for r in read if r["revision_texts_missing"]), ""],
        ["records with a relation to a missing record", len(dangling), ""],
        ["cited files the index refuses", sum(1 for x in refused_rows if x[2]), "of the failures the server shows"],
        ["records with no origin commission", len(origins.get("(no origin commission)", [])),
         "created without a commission the server can read"]]
    tables.append({"id": "missing-evidence", "title": "Missing or fragile evidence",
                   "columns": ["what", "records", "note"], "rows": ev_rows})
    measure("records_citing_archives", ev_rows[2][1])
    measure("records_citing_workspace_only_lean", ev_rows[3][1])

    # ---- the other inputs
    sweep = snapshot["sweep"]
    if sweep is not None:
        sw = count(sweep, lambda c: (c.get("kind") or "?", ((c.get("ledger") or {}).get("state")) or "new"))
        tables.append({"id": "sweep", "title": "Structural sweep candidates by kind and ledger state",
                       "columns": ["kind", "state", "candidates"],
                       "rows": [[k, s, v] for (k, s), v in sorted(sw.items())] + [["total", "", len(sweep)]],
                       "note": "leads, never findings; pulled with state=all, which marks nothing"})
        measure("sweep_candidates", len(sweep), "candidates")
        measure("sweep_candidates_never_examined",
                sum(v for (k, s), v in sw.items() if s in ("new", "presented")), "candidates")
    else:
        unknowns.append({"what": "structural sweep candidates", "count": None, "why": "sweep.jsonl was not pulled"})
    ws = snapshot["workspaces"]
    if ws is not None:
        cited = set(by_ws)
        wc = count([w for w in ws if isinstance(w, dict)],
                   lambda w: ("retired" if w.get("retired_at") else "live", "cited by a record" if w.get("ws") in cited else "not cited"))
        tables.append({"id": "workspaces", "title": "Lab workspaces", "columns": ["state", "cited", "workspaces"],
                       "rows": [[a, b, v] for (a, b), v in sorted(wc.items())] + [["total", "", len(ws)]],
                       "note": "a workspace no record cites may still hold unpublished work: its files are not read"})
        unknowns.append({"what": "unpublished Lean in workspaces no record cites", "count": None,
                         "why": "ws_list names workspaces; their files were not listed"})
    else:
        unknowns.append({"what": "Lab workspaces", "count": None, "why": "workspaces.json was not pulled"})
    coms = snapshot["commissions"]
    if coms is not None:
        cc = count(coms, lambda c: (str((c.get("commission") or {}).get("phase") or "?"),
                                    str((c.get("commission") or {}).get("state") or ("unread" if c.get("read") != "ok" else "?"))))
        with_records = {o for o in origins if not o.startswith("(")}
        tables.append({"id": "commissions", "title": "Registered commissions by phase and state",
                       "columns": ["phase", "state", "commissions"],
                       "rows": [[a, b, v] for (a, b), v in sorted(cc.items())] + [["total", "", len(coms)]],
                       "note": f"{len(with_records & {c['id'] for c in coms})} of them have at least one record created "
                               f"under them; {len(with_records - {c['id'] for c in coms})} origin(s) named by records "
                               "are not registered commissions"})
    unknowns.append({"what": "working editions of the memory", "count": None,
                     "why": "no read route lists them; research_status reports the production store only"})
    unknowns.append({"what": "whether each cited archive is staged where a reader can open it",
                     "count": len(by_archive), "why": "no archive was opened (#435)"})
    for n in pins.get("not_obtained") or []:
        if n.get("what") not in ("former ids of retired records",):
            unknowns.append({"what": n.get("what"), "count": None, "why": n.get("why")})

    exclusions = [
        ["historical records", total - len(current_ids), "excluded from every count of current material; included in "
         "the population and in every partition"],
        ["earlier revisions of revised records", sum(r["earlier_revisions"] for r in read), "recoverable history: "
         "counted apart, never as records"],
        ["review texts", sum(r["reviews"] or 0 for r in read), "the server lists a review without its text"],
        ["commission returns, handoffs and briefs", len(coms) if coms is not None else None,
         "commission records are not research records; listed, not part of the population"],
        ["the case bank", None, "not an input of this stage: no bank call is made"],
        ["sweep candidates", len(sweep) if sweep is not None else None, "leads about declarations, not records"],
        ["files inside workspaces and archives", None, "not read: only the citations that name them are counted"]]
    tables.append({"id": "exclusions", "title": "What is left out of which count, and why",
                   "columns": ["what", "count", "why"], "rows": [[a, "" if b is None else b, c] for a, b, c in exclusions]})

    account = {"stage": STAGE, "snapshot": pins.get("memory_commit"),
               "inputs": input_pins(snapshot, ("records.jsonl", "sweep.jsonl", "workspaces.json", "lab_status.json",
                                               "commissions.jsonl")),
               "measures": measures, "tables": tables,
               "unknowns": sorted(unknowns, key=lambda u: str(u["what"])),
               "by_record": {r["id"]: {k: v for k, v in r.items() if k != "id"} for r in rows}}
    return account, findings


def run(snapshot_dir, out_dir):
    snapshot = load_snapshot(snapshot_dir)
    account, findings = build(snapshot)
    out_dir = pathlib.Path(out_dir)
    common.write_json(out_dir / "account.json", account)
    n = common.write_jsonl(out_dir / "findings" / "account.jsonl", findings)
    return account, n


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit of the snapshot (default: the latest)")
    ap.add_argument("--out", help="output directory (default: map/<commit>/)")
    a = ap.parse_args(argv)
    commit = a.snapshot or common.latest_snapshot()
    if not commit:
        raise SystemExit("no snapshot: run pull.py first")
    try:
        account, n = run(common.snapshot_dir(commit), a.out or common.map_dir(commit))
    except Unreconciled as e:
        print(f"RECONCILIATION FAILED: {e}", file=sys.stderr)
        return 1
    for m in account["measures"]:
        print(f"{m['name']} {m['value']}")
    print(f"findings {n}")
    print(f"unknowns {len(account['unknowns'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
