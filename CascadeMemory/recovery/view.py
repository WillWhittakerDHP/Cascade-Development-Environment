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
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common as C  # noqa: E402
import decide  # noqa: E402

TEMPLATE = pathlib.Path(__file__).with_name("view.html")
EXPECTED = ("account", "baseline", "objects", "text", "names")      # the stages the contract lays out
MAX_BYTES = 8_000_000
TABLE_ROWS = 4000
EXCERPT = 400
RECORD_COLS = ("id", "title", "kind", "grade", "state", "current", "version", "lean", "read", "revision", "file")
CLOCK_KEYS = ("pulled_at", "when", "time", "timestamp", "date")


def _pins(p):
    """pins.json flattened to (name, value) rows. Wall-clock entries stay in pins.json: the page carries pins only."""
    rows = []

    def walk(prefix, v):
        if isinstance(v, dict):
            for k in sorted(v):
                if any(k == c or k.endswith("_at") for c in CLOCK_KEYS):
                    continue
                walk(f"{prefix}.{k}" if prefix else str(k), v[k])
        elif isinstance(v, list):
            if all(not isinstance(x, (dict, list)) for x in v) and len(v) <= 40:
                rows.append([prefix, ", ".join(str(x) for x in v)])
            else:
                rows.append([prefix, f"{len(v)} entries (see pins.json)"])
        else:
            rows.append([prefix, v if isinstance(v, (int, float)) and not isinstance(v, bool) else str(v)])

    walk("", p)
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
    if not isinstance(s.get("stage"), str):
        dev.add(where, "no `stage` (named after the file)")
    for key in ("measures", "tables", "unknowns"):
        if not isinstance(s.get(key), list):
            dev.add(where, f"no `{key}` list")
    if isinstance(s.get("inputs"), dict):
        out["inputs"] = {str(k): (v if isinstance(v, (str, int, float)) else C.canon(v))
                         for k, v in sorted(s["inputs"].items())}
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
        out["tables"].append(tab)
    for u in s.get("unknowns") if isinstance(s.get("unknowns"), list) else []:
        if isinstance(u, dict):
            out["unknowns"].append({"what": str(u.get("what") or ""), "why": str(u.get("why") or ""),
                                    "count": u.get("count") if isinstance(u.get("count"), (int, float)) else None})
        else:
            dev.add(where, "an unknown that is not {what, why, count}")
    return out


def _cut(s, n):
    s = s if isinstance(s, str) else C.canon(s)
    return s if len(s) <= n else s[:n].rstrip() + " …"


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

    fmap = {}
    for f in findings:
        row = {"stage": f["stage"], "kind": f["kind"], "class": f["class"], "work": f["work"],
               "summary": _cut(f["summary"], 600),
               "members": [[m["type"], m["key"], m.get("pin", ""), m.get("label", "")] for m in f["members"]],
               "evidence": [[_cut(e.get("what") or "", 200), _cut(e.get("source") or "", 300),
                             _cut(e.get("excerpt") or "", excerpt)] for e in f["evidence"]]}
        for k in ("example", "at_risk"):
            if f.get(k):
                row[k] = _cut(f[k], 1200)
        if f.get("reach"):
            row["reach"] = f["reach"]
        fmap[f["id"]] = row
    known_ids = set(fmap)
    for d in dec.get("decisions", []):
        for c in d.get("cases", []):
            if c["id"] not in known_ids:
                dev.add("decisions.json", "names a finding that the findings files no longer hold: rerun decide.py",
                        c["id"])

    return {"snapshot": mapdir.name, "pins": _pins(pins), "with_text": bool(with_text),
            "expected": list(EXPECTED), "absent": [s for s in EXPECTED if s not in known],
            "stages": stages, "records": {"cols": list(RECORD_COLS), "rows": rows}, "cites": cites,
            "legacy": {k: [{"subject": d["subject"], "disposition": d["disposition"], "sections": d["sections"]}
                           for d in v] for k, v in sorted(legacy.items())},
            "findings": fmap, "decisions": dec, "bodies": bodies, "view_deviations": dev.list(),
            "limits": {"table_rows": table_rows, "excerpt": excerpt}}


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
    out += [f"- {k}: `{v}`" for k, v in data["pins"]] or ["- no pins.json in the snapshot"]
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
    cut = []
    rows, excerpt = table_rows, EXCERPT
    while True:
        data = collect(mapdir, snapdir, subjects, with_text, rows, excerpt)
        html = render(data)
        size = len(html.encode("utf-8"))
        if size <= max_bytes or with_text or (rows <= 250 and excerpt <= 100):
            break
        if rows > 250:
            rows //= 2
            cut.append(f"tables cut to their first {rows} rows")
        else:
            excerpt //= 2
            cut.append(f"excerpts cut to {excerpt} characters")
    return html, summary(data, size), {"bytes": size, "cut": cut, "data": data}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit (default: the latest snapshot)")
    ap.add_argument("--out", help="map directory (default: map/<commit>/ under the data directory)")
    ap.add_argument("--with-text", action="store_true", help="embed card bodies (a private copy)")
    ap.add_argument("--subjects", default=str(C.REPO / "CascadeMemory" / "subjects"))
    ap.add_argument("--max-mb", type=float, default=MAX_BYTES / 1e6, help="size the default page is kept under")
    ap.add_argument("--table-rows", type=int, default=TABLE_ROWS, help="rows of one table the page carries")
    a = ap.parse_args(argv)
    commit = a.snapshot or C.latest_snapshot()
    if not commit:
        print("no snapshot under", C.data_root(), file=sys.stderr)
        return 2
    out = pathlib.Path(a.out) if a.out else C.map_dir(commit)
    html, md, info = build(out, C.snapshot_dir(commit), a.subjects, a.with_text, int(a.max_mb * 1e6), a.table_rows)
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
    print(f"page: {info['bytes']:,} bytes" + (f" ({'; '.join(info['cut'])})" if info["cut"] else ""))
    print(f"wrote {out / name}" + ("" if a.with_text else f" and {out / 'SUMMARY.md'}"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
