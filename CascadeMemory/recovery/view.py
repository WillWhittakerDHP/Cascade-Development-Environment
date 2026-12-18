"""The one navigable view of the recovery map (CE-35, design §12 "Bring the decisions to us").

    python3 CascadeMemory/recovery/view.py [--snapshot COMMIT] [--out DIR] [--with-text] [--subjects DIR]

Reads the map directory (every `<stage>.json`, every `findings/*.jsonl`, `decisions.json` from decide.py) and the
snapshot (`pins.json`, `records.jsonl`), and writes two files beside them:

    index.html    one self-contained page (inline style and script, the data embedded as JSON, no request to
                  anywhere): overview, the first decisions laid out in full, the queue, every record and every
                  stage's tables, names, and the baseline. It opens from disk and can be published as a private
                  page. By default it carries titles and the short excerpts findings quote, not card bodies;
                  --with-text embeds the bodies for a private copy.
    SUMMARY.md    aggregate counts and the titles of the first decisions; no card text.

With --with-text the page is written as `index-with-text.html` and the other two files are left as they are.

Deterministic, standard library only: the same inputs give the same bytes (no clock, no random order). A stage is
shown through the contract's `measures`, `tables` and `unknowns`, so a stage can add a table without a change here.
An unknown is shown as unknown, never as zero.
"""
import argparse
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common as C  # noqa: E402
import decide  # noqa: E402

TEMPLATE = pathlib.Path(__file__).with_name("view.html")
EXPECTED = ("account", "baseline", "objects", "text", "names")      # the stages the contract lays out
MAX_BYTES = 8_000_000
TABLE_ROWS = 20000        # more rows than this in one table are never carried, whatever the size
KEEP_ROWS = 200           # a table is not cut below this to make the page fit
RESIDUE, ITEMS = re.compile(r"residue|marker", re.I), re.compile(r"\bitems?\b", re.I)
EXCERPT = 400
RECORD_COLS = ("id", "title", "kind", "grade", "state", "current", "version", "lean", "read", "revision", "file")
CLOCK_KEYS = ("pulled_at", "started_at", "when", "time", "timestamp", "date", "at")


def _dig(p, path):
    for k in path.split("."):
        p = p.get(k) if isinstance(p, dict) else None
    return p


def _pins(p):
    """The pins a reader needs first, then pins.json flattened. Wall-clock entries stay in pins.json."""
    key = []
    for label, paths in (("memory commit", ("memory_commit",)), ("repository commit", ("repository.commit",
                                                                                         "repository_commit")),
                         ("release", ("research_status.active_release", "release")),
                         ("research service", ("research_status.service_sha256",)),
                         ("edition", ("research_status.edition",)),
                         ("subjects' revision", ("subjects_revision",))):
        v = next((x for x in (_dig(p, path) for path in paths) if x not in (None, "", [], {})), None)
        if v is not None:
            key.append([label, v if isinstance(v, (str, int, float)) else C.canon(v)])
    files = _dig(p, "repository.files")
    if isinstance(files, dict):
        subj = {k: v for k, v in files.items() if "/subjects/" in k}
        if subj:
            key.append(["subjects' files", f"{C.digest(subj)} (digest of {len(subj)} files at the repository commit)"])
    if _dig(p, "repository.inputs_modified_in_working_tree"):
        key.append(["repository inputs", "modified in the working tree when pulled: the commit alone does not pin them"])
    found = p.get("foundations")
    if isinstance(found, list) and found:
        key.append(["foundations", ", ".join(str(f.get("id") if isinstance(f, dict) else f) for f in found)])
    return {"key": key, "all": _flat(p, "pins.json")}


def _flat(obj, where):
    """A nested object as (path, value) rows; what is too long to show says where it is. No clock entries."""
    rows = []

    def walk(prefix, v):
        if isinstance(v, dict):
            if len(v) > 60:
                rows.append([prefix, f"{len(v)} entries (see {where})"])
                return
            for k in sorted(v):
                if k in CLOCK_KEYS or k.endswith("ed_at") or k == "calls":
                    continue
                walk(f"{prefix}.{k}" if prefix else str(k), v[k])
        elif isinstance(v, list):
            if all(not isinstance(x, (dict, list)) for x in v) and len(v) <= 12:
                rows.append([prefix, _cut(", ".join(str(x) for x in v), 300)])
            else:
                rows.append([prefix, f"{len(v)} entries (see {where})"])
        else:
            rows.append([prefix, v if isinstance(v, (int, float)) and not isinstance(v, bool) else _cut(str(v), 200)])

    walk("", obj)
    return rows


def _stage(path, dev, table_rows):
    """One stage file as the page shows it; whatever is not in the contract's shape is said, and shown as it is."""
    where = path.name
    try:
        s = json.loads(path.read_text(encoding="utf-8"))
    except ValueError:
        dev.add(where, "not JSON (nothing shown from it)")
        return None
    if not isinstance(s, dict):
        dev.add(where, "not a JSON object (nothing shown from it)")
        return None
    out = {"stage": s.get("stage") if isinstance(s.get("stage"), str) else path.stem, "file": where,
           "measures": [], "tables": [], "unknowns": []}
    if isinstance(s.get("by_record"), dict):        # beside the contract: what a stage keeps per record, shown as it is
        out["by_record"] = {str(k): v for k, v in sorted(s["by_record"].items()) if isinstance(v, dict)}
    if not isinstance(s.get("stage"), str):
        dev.add(where, "no `stage` (named after the file)")
    for key in ("measures", "tables", "unknowns"):
        if not isinstance(s.get(key), list):
            dev.add(where, f"no `{key}` list")
    if isinstance(s.get("inputs"), dict):
        out["inputs"] = {str(k): (v if isinstance(v, (str, int, float)) else C.canon(v))
                         for k, v in sorted(s["inputs"].items())}
    # beside the contract: a stage's own lists of sentences (counting rules) and its own pins, shown as they are
    out["said"] = {k: [" ".join(x.split()) for x in v] for k, v in sorted(s.items())
                   if isinstance(v, list) and v and all(isinstance(x, str) for x in v)}
    out["facts"] = {k: _flat(v, where) for k, v in sorted(s.items())
                    if isinstance(v, dict) and v and k not in ("inputs", "by_record")}
    for m in s.get("measures") if isinstance(s.get("measures"), list) else []:
        if not isinstance(m, dict) or "name" not in m:
            dev.add(where, "a measure that is not {name, value, unit, status, note}")
            continue
        status = m.get("status")
        if status not in ("measured", "estimate", "unknown"):
            dev.add(where, f"measure status {status!r} is not in the contract (shown as unknown status)", m["name"])
            status = "unstated"
        value = m.get("value")
        if status == "unknown" and value is not None:
            dev.add(where, "an unknown measure with a value (the value is not shown)", m["name"])
            value = None
        if isinstance(value, bool) or not isinstance(value, (int, float, str, type(None))):
            value = C.canon(value)
        row = {"name": str(m["name"]), "value": value, "unit": str(m.get("unit") or ""), "status": status,
               "note": str(m.get("note") or "")}
        for extra in ("before", "after", "candidate", "validated", "realized"):     # a baseline may carry these
            if extra in m:
                row[extra] = m[extra]
        out["measures"].append(row)
    for t in s.get("tables") if isinstance(s.get("tables"), list) else []:
        if not isinstance(t, dict) or not isinstance(t.get("rows"), list):
            dev.add(where, "a table that is not {id, title, columns, rows, note}")
            continue
        cols = [str(c) for c in t.get("columns")] if isinstance(t.get("columns"), list) else []
        rows = []
        for r in t["rows"]:
            if not isinstance(r, list):
                dev.add(where, "a table row that is not a list (shown as one cell)", t.get("id"))
                r = [r]
            rows.append(r)
        width = max([len(cols)] + [len(r) for r in rows])
        if any(len(r) != len(cols) for r in rows):
            dev.add(where, "a table whose rows and columns differ in length", t.get("id"))
        cols += [f"column {i + 1}" for i in range(len(cols), width)]
        tab = {"id": str(t.get("id") or f"table-{len(out['tables']) + 1}"), "title": str(t.get("title") or
                                                                                         t.get("id") or "Table"),
               "columns": cols, "rows": rows[:table_rows], "note": str(t.get("note") or ""), "total": len(rows)}
        tab["_all"] = rows
        out["tables"].append(tab)
    for u in s.get("unknowns") if isinstance(s.get("unknowns"), list) else []:
        if isinstance(u, dict):
            out["unknowns"].append({"what": str(u.get("what") or ""), "why": str(u.get("why") or ""),
                                    "count": u.get("count") if isinstance(u.get("count"), (int, float)) else None})
        else:
            dev.add(where, "an unknown that is not {what, why, count}")
    return out


def _per_card(stages, pattern):
    """A number per record from the stages' own tables, found by the table's name: where a matching table has one
    row per record, its first numeric column; otherwise the number of its rows that name the record. Counted on
    the whole table, before the page cuts anything. Returns (where the number comes from, {record: number})."""
    def card_of(cell):
        return str(cell["card"]) if isinstance(cell, dict) and cell.get("card") is not None else None

    rowwise = None
    for s in stages:
        for t in s["tables"]:
            if not pattern.search(t["id"] + " " + t["title"]):
                continue
            rows = t["_all"]
            firsts = [card_of(r[0]) if r else None for r in rows]
            if rows and all(firsts) and len(set(firsts)) == len(firsts):
                for i in range(1, len(t["columns"])):
                    col = [r[i] if i < len(r) else None for r in rows]
                    if any(isinstance(v, (int, float)) and not isinstance(v, bool) for v in col) and all(
                            v is None or (isinstance(v, (int, float)) and not isinstance(v, bool)) for v in col):
                        return (f"{s['stage']}: {t['title']}, column “{t['columns'][i]}”",
                                {c: v for c, v in zip(firsts, col) if v is not None})
            if rowwise is None and any(card_of(c) for r in rows for c in r):
                by = {}
                for r in rows:
                    for c in {card_of(c) for c in r} - {None}:
                        by[c] = by.get(c, 0) + 1
                rowwise = (f"{s['stage']}: rows of “{t['title']}” naming the record", by)
    return rowwise or (None, {})


def _cut(s, n):
    s = s if isinstance(s, str) else C.canon(s)
    return s if len(s) <= n else s[:n].rstrip() + " …"


def _member(type_, key, pin, label, recs):
    """[type, key, pin, label] without what the page's record row already says (its title, its revision)."""
    r = recs.get(key) if type_ == "card" else None
    if r:
        label = "" if label in (r[1], key) else label
        pin = "" if pin == r[9] else pin
    return [type_, key, pin or "", label or ""]


def _slim(d, recs):
    """A decision as the page carries it: what the findings and records in the page already say is not repeated."""
    d = dict(d)
    d["members"] = [_member(m["type"], m["key"], m.get("pin"), m.get("label"), recs)
                    + [{k: m[k] for k in ("unread", "now", "other_pins") if k in m} or None] for m in d["members"]]
    d["cases"] = [{k: c[k] for k in ("id", "retained", "settled_by") if k in c} for c in d["cases"]]
    d["readings"] = [{**r, "evidence": [[e["finding"], e["n"]] for e in r["evidence"]]} for r in d["readings"]]
    d["lost"] = [x["findings"] for x in d["lost"]]      # the text is the first finding's at_risk
    d.pop("evidence_unassigned", None)
    return d


def collect(mapdir, snapdir, subjects, with_text=False, table_rows=TABLE_ROWS, excerpt=EXCERPT):
    mapdir, snapdir = pathlib.Path(mapdir), pathlib.Path(snapdir)
    dev = decide.Deviations()
    dpath = mapdir / "decisions.json"
    if not dpath.is_file():
        raise SystemExit(f"{dpath} is not there: run decide.py first")
    dec = json.loads(dpath.read_text(encoding="utf-8"))
    findings, _ = decide.load_findings(mapdir, decide.Deviations())      # decide.py already reported these
    legacy, _ = decide.load_legacy(subjects, dev)

    pins = {}
    if (snapdir / "pins.json").is_file():
        pins = json.loads((snapdir / "pins.json").read_text(encoding="utf-8"))
    else:
        dev.add("pins.json", "not in the snapshot (no pin can be shown)")

    rows, cites, bodies = [], {}, {}
    rpath = snapdir / "records.jsonl"
    for line in rpath.read_text(encoding="utf-8").splitlines() if rpath.is_file() else []:
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if not isinstance(r, dict) or not isinstance(r.get("id"), str):
            continue
        decls = sorted({str(c["decl"]) for c in r.get("citations") or [] if isinstance(c, dict) and c.get("decl")})
        if decls:
            cites[r["id"]] = decls
        cur = r.get("current")
        rows.append([r["id"], r.get("title") or "", r.get("kind") or "", r.get("grade") or "", r.get("state") or "",
                     None if cur is None else int(bool(cur)), r.get("version") or "",
                     len(r.get("citations") or []), r.get("read") or "", r.get("revision") or "",
                     r.get("file") or ""])
        if with_text and isinstance(r.get("body"), str):
            bodies[r["id"]] = r["body"]
    rows.sort(key=lambda r: r[0])

    stages = []
    for p in sorted(mapdir.glob("*.json")):
        if p.name == "decisions.json":
            continue
        s = _stage(p, dev, table_rows)
        if s:
            stages.append(s)
    known = {s["stage"] for s in stages}
    stages.sort(key=lambda s: (EXPECTED.index(s["stage"]) if s["stage"] in EXPECTED else len(EXPECTED), s["stage"]))

    stats = {}
    for name, pattern in (("residue", RESIDUE), ("items", ITEMS)):
        source, by = _per_card(stages, pattern)
        if source:
            stats[name] = {"source": source, "by": {k: by[k] for k in sorted(by)}}
    for s in stages:
        for t in s["tables"]:
            del t["_all"]

    by_id = {r[0]: r for r in rows}
    for s in stages:        # per-record facts a stage keeps: not what the record row says already, not the empty ones
        if "by_record" in s:
            s["by_record"] = {k: {a: b for a, b in v.items() if b not in (None, False, 0, "", [], {})
                                  and not (a in RECORD_COLS and k in by_id)}
                              for k, v in s["by_record"].items()}
    fmap = {}
    for f in findings:
        row = {"stage": f["stage"], "kind": f["kind"], "class": f["class"], "work": f["work"],
               "summary": _cut(f["summary"], 600),
               "members": [_member(m["type"], m["key"], m.get("pin"), m.get("label"), by_id) for m in f["members"]],
               "evidence": [[_cut(e.get("what") or "", 200), _cut(e.get("source") or "", 300),
                             _cut(e.get("excerpt") or "", excerpt)] for e in f["evidence"]]}
        for k in ("example", "at_risk"):
            if f.get(k):
                row[k] = _cut(f[k], 1200)
        if f["grounds"] and not f["evidence"]:        # with no evidence attached, what it rests on is all there is
            g = C.canon(f["grounds"])
            row["grounds"] = f["grounds"] if len(g) <= 600 else _cut(g, 600)
        if f.get("reach"):
            row["reach"] = f["reach"]
        fmap[f["id"]] = row
    known_ids = set(fmap)
    for d in dec.get("decisions", []):
        for c in d.get("cases", []):
            if c["id"] not in known_ids:
                dev.add("decisions.json", "names a finding that the findings files no longer hold: rerun decide.py",
                        c["id"])

    dec["decisions"] = [_slim(d, by_id) for d in dec.get("decisions", [])]
    return {"snapshot": mapdir.name, "pins": _pins(pins), "with_text": bool(with_text),
            "expected": list(EXPECTED), "absent": [s for s in EXPECTED if s not in known],
            "stages": stages, "records": {"cols": list(RECORD_COLS), "rows": rows}, "cites": cites,
            "legacy": {k: [{"subject": d["subject"], "disposition": d["disposition"], "sections": d["sections"]}
                           for d in v] for k, v in sorted(legacy.items())},
            "card_stats": stats, "findings": fmap, "decisions": dec, "bodies": bodies, "view_deviations": dev.list(),
            "limits": {"table_rows": table_rows, "excerpt": excerpt, "cut": []}}


def embed(data):
    """JSON for a <script type="application/json"> block: nothing in it can close the element."""
    return C.canon(data).replace("<", "\\u003c").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")


def render(data):
    html = TEMPLATE.read_text(encoding="utf-8")
    if html.count("{{DATA}}") != 1:
        raise SystemExit("view.html: exactly one {{DATA}} expected")
    return html.replace("{{SNAPSHOT}}", data["snapshot"]).replace("{{DATA}}", embed(data))


def summary(data, size):
    dec = data["decisions"]
    by_id = {d["id"]: d for d in dec.get("decisions", [])}
    out = ["# Recovery map: summary", "",
           "Aggregate counts and the titles of the first decisions. No card text. Generated by "
           "`CascadeMemory/recovery/view.py`; the page beside it (`index.html`) has everything else.", "",
           "## Pins", ""]
    out += [f"- {k}: `{v}`" for k, v in data["pins"]["key"]] or ["- no pins.json in the snapshot"]
    out += ["", "## Measures", "", "| stage | measure | value | unit | status |", "| --- | --- | ---: | --- | --- |"]
    for s in data["stages"] + [{"stage": "decide", "measures": dec.get("measures", [])}]:
        for m in s["measures"]:
            value = "unknown" if m["value"] is None else m["value"]
            out.append(f"| {s['stage']} | {m['name']} | {value} | {m['unit']} | {m['status']} |")
    if data["absent"]:
        out += ["", "Stages with no output in this map yet: " + ", ".join(data["absent"]) + "."]
    out += ["", "## First decisions", ""]
    for n, i in enumerate(dec.get("first", []), 1):
        d = by_id[i]
        who = {"owner": "Owner", "specialist": "specialist", "mechanical": "mechanical"}.get(d["work"], d["work"])
        out.append(f"{n}. {d['title']} ({d['class']}; {who}; {len(d['cases'])} "
                   f"case{'s' if len(d['cases']) != 1 else ''}; `{d['id']}`)")
    if not dec.get("first"):
        out.append("None: no examined finding is open.")
    unknowns = [(s["stage"], u) for s in data["stages"] for u in s["unknowns"]]
    unknowns += [("decide", u) for u in dec.get("unknowns", [])]
    out += ["", "## What remains unexamined or unknown", ""]
    out += [f"- {st}: {u['what']}: {'unknown count' if u.get('count') is None else u['count']} ({u['why']})"
            for st, u in unknowns] or ["- no stage reports an unknown"]
    q = dec.get("queue", {})
    out.append(f"- decisions not yet examined: {len(q.get('unexamined', []))}")
    if dec.get("cycles"):
        out.append(f"- prerequisite cycles: {len(dec['cycles'])}")
    devs = dec.get("deviations", []) + data["view_deviations"]
    if devs:
        out += ["", "## Departures from the contract", ""]
        out += [f"- {r['where']}: {r['problem']} ({r['count']})" for r in devs]
    out += ["", f"Page size: {size:,} bytes" + (" (with card text)" if data["with_text"] else "") + ".", ""]
    return "\n".join(out)


def build(mapdir, snapdir, subjects, with_text=False, max_bytes=MAX_BYTES, table_rows=TABLE_ROWS):
    """The page, the summary, and what had to be cut to keep the page under max_bytes (tables only, and said)."""
    data = collect(mapdir, snapdir, subjects, with_text, table_rows, EXCERPT)
    html = render(data)
    size = len(html.encode("utf-8"))
    weight = {}
    while size > max_bytes - 4096 and not with_text:
        tabs = [(s, t) for s in data["stages"] for t in s["tables"] if len(t["rows"]) > KEEP_ROWS]
        if not tabs:
            break
        for s, t in tabs:
            weight[(s["stage"], t["id"])] = len(C.canon(t["rows"]))
        s, t = max(tabs, key=lambda x: (weight[(x[0]["stage"], x[1]["id"])], x[0]["stage"], x[1]["id"]))
        t["rows"] = t["rows"][:max(KEEP_ROWS, len(t["rows"]) // 2)]
        html = render(data)
        size = len(html.encode("utf-8"))
    cut = [f"{s['stage']}/{t['id']}: {len(t['rows'])} of {t['total']} rows" for s in data["stages"]
           for t in s["tables"] if len(t["rows"]) < t["total"]]
    data["limits"]["cut"] = cut
    if cut:
        html = render(data)
        size = len(html.encode("utf-8"))
    return html, summary(data, size), {"bytes": size, "cut": cut, "data": data}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit (default: the latest snapshot)")
    ap.add_argument("--out", help="map directory (default: map/<commit>/ under the data directory)")
    ap.add_argument("--with-text", action="store_true", help="embed card bodies (a private copy)")
    ap.add_argument("--subjects", help="where the subjects' legacy.json files are (default: the snapshot's "
                                       "pinned copy, else this checkout)")
    ap.add_argument("--max-mb", type=float, default=MAX_BYTES / 1e6, help="size the default page is kept under")
    ap.add_argument("--table-rows", type=int, default=TABLE_ROWS, help="rows of one table the page carries")
    a = ap.parse_args(argv)
    commit = a.snapshot or C.latest_snapshot()
    if not commit:
        print("no snapshot under", C.data_root(), file=sys.stderr)
        return 2
    out = pathlib.Path(a.out) if a.out else C.map_dir(commit)
    subjects = a.subjects or decide.subjects_dir(C.snapshot_dir(commit))
    html, md, info = build(out, C.snapshot_dir(commit), subjects, a.with_text, int(a.max_mb * 1e6), a.table_rows)
    name = "index-with-text.html" if a.with_text else "index.html"
    for fname, text in ((name, html),) if a.with_text else ((name, html), ("SUMMARY.md", md)):
        tmp = out / ("." + fname + ".tmp")
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(out / fname)
    d = info["data"]
    print(f"records: {len(d['records']['rows'])}")
    print(f"stages shown: {len(d['stages'])}" + (f" (absent: {', '.join(d['absent'])})" if d["absent"] else ""))
    print(f"findings: {len(d['findings'])}")
    print(f"decisions: {len(d['decisions'].get('decisions', []))}")
    print(f"page: {info['bytes']:,} bytes")
    for c in info["cut"]:
        print(f"cut to fit: {c}")
    print(f"wrote {out / name}" + ("" if a.with_text else f" and {out / 'SUMMARY.md'}"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
