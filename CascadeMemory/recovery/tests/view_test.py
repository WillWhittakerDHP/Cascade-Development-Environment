"""The navigable view (CascadeMemory/recovery/view.py, view.html) on the synthetic fixture only.
    python3 CascadeMemory/recovery/tests/view_test.py
Nothing outside a temporary directory is written. If Node and Playwright are at hand the page is also opened in a
browser once (no console error, no request anywhere, deep links); without them that check is skipped.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import common as C  # noqa: E402

FIX = HERE / "fixtures"
COMMIT = "synthetic0001"
T = Path(tempfile.mkdtemp(prefix="recovery-view-test-"))
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def fixture(name):
    root = T / name
    shutil.copytree(FIX / "data", root)
    root.chmod(0o700)
    return root, root / "map" / COMMIT


def cli(root, script, *args):
    env = {**os.environ, "CASCADE_RECOVERY_DATA": str(root)}
    return subprocess.run([sys.executable, "-I", "-B", str(HERE.parent / script), "--subjects", str(FIX / "subjects"),
                           *args], env=env, capture_output=True, text=True)


def embedded(html):
    m = re.search(r'<script id="data" type="application/json">(.*?)</script>', html, re.S)
    return m and m.group(1)


root, mp = fixture("page")
ok(cli(root, "view.py").returncode != 0, "view.py refuses to run before decide.py has written decisions.json")
cli(root, "decide.py")
r1 = cli(root, "view.py")
html, md = (mp / "index.html").read_bytes(), (mp / "SUMMARY.md").read_bytes()
r2 = cli(root, "view.py")
ok(r1.returncode == 0, "view.py exits 0 on the fixture", r1.stderr)
ok((mp / "index.html").read_bytes() == html and (mp / "SUMMARY.md").read_bytes() == md,
   "an unchanged rerun gives byte-identical index.html and SUMMARY.md")
ok(re.search(r"page: [\d,]+ bytes", r1.stdout) and f"{len(html):,}" in r1.stdout, "the page's size is reported", r1.stdout)
html, md = html.decode("utf-8"), md.decode("utf-8")

# ---- the page embeds valid JSON and loads nothing from anywhere
raw = embedded(html)
data = json.loads(raw) if raw else None
ok(isinstance(data, dict) and data["snapshot"] == COMMIT, "the page embeds its data as valid JSON")
ok("<" not in raw, "nothing in the embedded data can close its script element")
shell = html.replace(raw, "")
ok(not re.search(r"https?:|//[a-z]", shell.split("<script>")[0], re.I) and not re.search(r"https?://", shell),
   "the page names no external address outside its data")
ok(not re.search(r"<link\b|<img\b|<iframe\b|@import|url\(|\bfetch\(|XMLHttpRequest|\bimport\(|\ssrc=", shell),
   "the page has no element or call that loads anything")
ok(len(html.encode()) < 8_000_000, "the default page is under 8 MB")

# ---- what the page carries
by_id = {d["id"]: d for d in data["decisions"]["decisions"]}
ok(len(data["records"]["rows"]) == 14 and len(data["findings"]) == 21 and len(by_id) == 16,
   "every record, finding and decision is in the page")
ok(all(all(k in by_id[i] for k in ("question", "readings", "recommendation", "members", "affected", "uncertainty",
                                   "lost", "work", "record_line", "examples", "cases")) and len(by_id[i]["readings"]) >= 3
       for i in data["decisions"]["first"]), "each first decision carries everything the design's table asks to show")
ok([s["stage"] for s in data["stages"]] == ["account", "baseline", "objects", "text", "names"] and not data["absent"],
   "every stage's measures and tables are carried")
unknown = [m for s in data["stages"] for m in s["measures"] if m["status"] == "unknown"]
ok(len(unknown) == 2 and all(m["value"] is None for m in unknown), "an unknown measure has no value in the page")
ok("| account | unpublished evidence | unknown | items | unknown |" in md, "SUMMARY.md shows an unknown as unknown, not 0")
ok("Synthetic body of" not in html and data["bodies"] == {}, "by default no record body is embedded")
titles = [by_id[i]["title"] for i in data["decisions"]["first"]]
ok(all(t in md for t in titles), "SUMMARY.md lists the first decisions by title")
ok("Synthetic record" not in md and "Synthetic body" not in md and "two-point space" not in md,
   "SUMMARY.md carries no record title, body or excerpt")
cli(root, "view.py", "--with-text")
private = (mp / "index-with-text.html").read_text(encoding="utf-8")
ok("Synthetic body of syn00007" in private and (mp / "index.html").read_text(encoding="utf-8") == html,
   "--with-text writes a separate private copy with the bodies and leaves the default page alone")

ok([k for k, _ in data["pins"]["key"]] == ["memory commit", "repository commit", "release", "subjects' revision"]
   and "2000-01-01" not in html, "the pins are shown, and no clock time is carried into the page")
ok(data["card_stats"]["items"]["by"] == {"syn00007": 1, "syn00010": 2} and "count" in data["card_stats"]["items"]["source"]
   and data["card_stats"]["residue"]["by"]["syn00003"] == 1,
   "per-record residue and item counts are taken from the stages' own tables", str(data["card_stats"]))

# ---- a stage can add a table, and a stage that departs from the contract is shown as it is
root2, mp2 = fixture("stages")
names = json.loads((mp2 / "names.json").read_text())
names["tables"].append({"id": "new-table", "title": "A table added later", "columns": ["record", "declaration", "file"],
                        "rows": [[{"card": "syn00001"}, {"decl": "Syn.New.thing"}, {"file": "Syn/New.lean", "pin": "p"}]],
                        "note": "synthetic"})
names["measures"].append({"name": "claimed zero", "value": 0, "unit": "names", "status": "unknown", "note": ""})
names["counting_rules"] = ["A synthetic   rule."]
names["pins"] = {"exclusions": ["nothing"], "pulled_at": "2000-01-01"}
names["by_record"] = {"syn00001": {"open": True, "origin": ["SYN-1"]}}
C.write_json(mp2 / "names.json", names)
big = {"stage": "extra", "snapshot": COMMIT, "measures": [{"name": "odd", "value": 3, "status": "guess"}],
       "tables": [{"id": "big", "title": "Big", "columns": ["n"], "rows": [[i] for i in range(50)]},
                  {"id": "ragged", "columns": ["a"], "rows": [[1, 2], "loose"]}]}
C.write_json(mp2 / "extra.json", big)
(mp2 / "broken.json").write_text("{not json", encoding="utf-8")
os.remove(mp2 / "baseline.json")
cli(root2, "decide.py")
r = cli(root2, "view.py", "--table-rows", "20")
d2 = json.loads(embedded((mp2 / "index.html").read_text(encoding="utf-8")))
st = {s["stage"]: s for s in d2["stages"]}
ok(r.returncode == 0 and any(t["id"] == "new-table" for t in st["names"]["tables"]),
   "a table a stage adds is carried without a change to the view", r.stderr)
ok(next(m for m in st["names"]["measures"] if m["name"] == "claimed zero")["value"] is None,
   "a measure marked unknown is never shown with a number, even if the stage gave one")
ok(st["names"]["said"] == {"counting_rules": ["A synthetic rule."]} and st["names"]["facts"] == {"pins": [["exclusions", "nothing"]]}
   and st["names"]["by_record"]["syn00001"]["origin"] == ["SYN-1"],
   "what a stage keeps beside the contract (its rules, its pins, its per-record facts) is carried as it is, without clock times")
tb = {t["id"]: t for t in st["extra"]["tables"]}
ok(len(tb["big"]["rows"]) == 20 and tb["big"]["total"] == 50, "a long table is cut for the page and says how many rows it has")
ok(tb["ragged"]["columns"] == ["a", "column 2"] and tb["ragged"]["rows"][1] == ["loose"], "a ragged table is shown as it is")
wide = {"stage": "wide", "snapshot": COMMIT, "measures": [], "unknowns": [], "tables": [
    {"id": "long", "title": "Long", "columns": ["n", "text"], "rows": [[i, "x" * 200] for i in range(3000)]},
    {"id": "short", "title": "Short", "columns": ["n"], "rows": [[i] for i in range(300)]}]}
C.write_json(mp2 / "wide.json", wide)
r3 = cli(root2, "view.py", "--max-mb", "0.4")
d3 = json.loads(embedded((mp2 / "index.html").read_text(encoding="utf-8")))
t3 = {t["id"]: t for s_ in d3["stages"] if s_["stage"] == "wide" for t in s_["tables"]}
ok(len((mp2 / "index.html").read_bytes()) <= 400_000 and len(t3["long"]["rows"]) < 3000 and t3["long"]["total"] == 3000
   and len(t3["short"]["rows"]) == 300 and "cut to fit: wide/long" in r3.stdout and d3["limits"]["cut"],
   "a page over its size limit cuts the largest table first, and says what it cut", r3.stdout[-300:])
os.remove(mp2 / "wide.json")
problems = " | ".join(f"{x['where']}: {x['problem']}" for x in d2["view_deviations"])
ok(all(s in problems for s in ("broken.json: not JSON", "status 'guess'", "unknown measure with a value",
                               "rows and columns differ", "row that is not a list")),
   "every departure from the stage shape is reported", problems)
ok(d2["absent"] == ["baseline"] and "baseline" in (mp2 / "SUMMARY.md").read_text(encoding="utf-8"),
   "a stage with no output yet is named as absent")

# ---- optional: open the page in a browser once
SMOKE = r"""
const { chromium } = require('playwright');
(async () => {
  const [file, did, card, decl] = process.argv.slice(2);
  const b = await chromium.launch(), p = await b.newPage();
  const errs = [], reqs = [], out = {};
  p.on('console', m => { if (m.type() === 'error') errs.push(m.text()); });
  p.on('pageerror', e => errs.push(String(e)));
  p.on('request', r => { if (!r.url().startsWith('file:')) reqs.push(r.url()); });
  for (const r of ['overview', 'first', 'queue', 'whole', 'tables', 'decls', 'names', 'baseline', 'decision=' + did,
                   'card=' + card, 'decl=' + decl, 'table=names/vocabulary', 'card=nosuch', 'nonsense']) {
    await p.goto('file://' + file + '#' + r); await p.reload();
    out[r] = { h1: await p.textContent('h1'), text: await p.textContent('main') };
  }
  await p.goto('file://' + file + '#overview'); await p.reload();
  out.unknownCells = await p.$$eval('td.unknown', xs => xs.map(x => x.textContent));
  out.row = await p.$$eval('tr', xs => xs.map(x => x.textContent).filter(t => t.startsWith('unpublished evidence')));
  console.log(JSON.stringify({ errs, reqs, out }));
  await b.close();
})();
"""
node = shutil.which("node")
have = node and subprocess.run([node, "-e", "require('playwright')"], capture_output=True).returncode == 0
if not have:
    print("SKIP browser check (node with playwright not available)")
else:
    js = T / "smoke.js"
    js.write_text(SMOKE)
    did = data["decisions"]["first"][0]
    r = subprocess.run([node, str(js), str(mp / "index.html"), did, "syn00007", "Syn.Alpha.glue"], capture_output=True,
                       text=True, timeout=180)
    try:
        res = json.loads(r.stdout)
    except ValueError:
        res = None
    ok(res is not None, "the page opens in a browser", r.stderr[-400:])
    if res:
        o = res["out"]
        ok(res["errs"] == [], "no console error on any section or deep link", str(res["errs"])[:400])
        ok(res["reqs"] == [], "the page requests nothing", str(res["reqs"]))
        ok(by_id[did]["question"] in o["decision=" + did]["text"], "#decision= opens that decision with its question")
        ok(o["card=syn00007"]["h1"] == "Synthetic record 7" and "asks a question" in o["card=syn00007"]["text"],
           "#card= opens the record with its findings")
        ok("syn00010" in o["decl=Syn.Alpha.glue"]["text"] and "Syn.Beta.glue" in o["decl=Syn.Alpha.glue"]["text"],
           "#decl= opens the declaration with the records citing it and its duplicates")
        ok(all(by_id[i]["question"] in o["first"]["text"] for i in data["decisions"]["first"]),
           "the first decisions are laid out in full on one section")
        ok("anchor" in o["table=names/vocabulary"]["text"] and "anchor" in o["names"]["text"], "a stage table renders")
        ok(res["out"]["row"] and "unknown" in res["out"]["row"][0] and not re.search(r"\b0\b", res["out"]["row"][0]),
           "an unknown measure is rendered as unknown, not 0", str(res["out"]["row"]))
        ok("unknown" in o["baseline"]["text"] and "0.1086" in o["baseline"]["text"],
           "the baseline shows 1 − after/before where both are known and unknown elsewhere")
        ok(o["card=nosuch"]["h1"] == "Record nosuch" and o["nonsense"]["h1"] == "Nothing here", "a dead link says so")

print(f"\n{passed} passed, {failed} failed")
shutil.rmtree(T, ignore_errors=True)
sys.exit(1 if failed else 0)
