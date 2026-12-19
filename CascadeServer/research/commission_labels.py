#!/usr/bin/env python3
"""The registered commission labels, as a public generated input for CE-38's corpus check (CE-37).

    commission_status("list") output | commission_labels.py write [--out ci/commission-labels.json]
    commission_labels.py check [--file ci/commission-labels.json]

The file holds identifiers only: no brief, return, handoff, participant or transcript, and no credential, so CI reads it
from the repository like any other file. `write` takes the registry's own list (the `ids` of `commission_status("list")`,
or the store's `/commission/list`) on stdin, adds the commission directories already public under COMMISSIONS/, and the
two fixed names DESIGN §6 names (`COMMISSIONS`, `RECOVERIES`). `check` verifies shape and that nothing is lost.

Currency: a label registered after the file was generated is not in it. The file says when it was generated and how
many labels it holds; regenerate it (the command above) whenever a commission opens, and CE-38's check should refuse a
file older than the newest commission it can see. CE-38 owns the check, the spellings it compares and the refusal text.
"""
import argparse, datetime as dt, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FILE = ROOT / "ci" / "commission-labels.json"
FIXED = ["COMMISSIONS", "RECOVERIES"]
ID_RE = re.compile(r"^(?:[A-Z]{1,3}\d{1,3}|[A-Z]{1,3}\d?-[A-Z]?\d{1,3}|CT-\d{2,3}|C\d{3})$")


def write(a):
    ids = json.load(sys.stdin).get("ids")
    if not isinstance(ids, list) or not ids:
        sys.exit("stdin: the JSON of commission_status(\"list\") with its ids")
    public = [p.name for p in (ROOT / "COMMISSIONS").iterdir() if p.is_dir() and ID_RE.match(p.name)]
    labels = sorted(set(map(str, ids)) | set(public))
    bad = [x for x in labels if not ID_RE.match(x)]
    if bad:
        sys.exit(f"not commission identifiers: {bad[:5]}")
    doc = {"schema": "CASCADE-COMMISSION-LABELS-1", "generated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
           "source": "commission_status list (the registry) + the public COMMISSIONS/ directories",
           "count": len(labels), "labels": labels, "fixed_names": FIXED}
    Path(a.out).write_text(json.dumps(doc, indent=1) + "\n")
    print(f"{len(labels)} labels -> {a.out}")


def check(a):
    d = json.loads(Path(a.file).read_text())
    L = d.get("labels")
    problems = []
    if d.get("schema") != "CASCADE-COMMISSION-LABELS-1": problems.append("schema")
    if not isinstance(L, list) or L != sorted(set(L)) or d.get("count") != len(L): problems.append("labels: sorted, unique, counted")
    elif [x for x in L if not ID_RE.match(x)]: problems.append("an entry is not a commission identifier")
    if d.get("fixed_names") != FIXED: problems.append("fixed_names")
    pub = {p.name for p in (ROOT / "COMMISSIONS").iterdir() if p.is_dir() and ID_RE.match(p.name)} if (ROOT / "COMMISSIONS").is_dir() else set()
    lost = sorted(pub - set(L or []))
    if lost: problems.append(f"public COMMISSIONS/ directories missing from the labels: {lost[:5]}")
    print("ok" if not problems else "FAIL " + "; ".join(problems))
    sys.exit(1 if problems else 0)


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
sub = ap.add_subparsers(dest="cmd", required=True)
sub.add_parser("write").add_argument("--out", default=str(FILE))
sub.add_parser("check").add_argument("--file", default=str(FILE))
a = ap.parse_args()
{"write": write, "check": check}[a.cmd](a)
