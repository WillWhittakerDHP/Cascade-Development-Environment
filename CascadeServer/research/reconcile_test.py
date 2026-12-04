"""The migration reconciler against the real earlier register (from Git) and a synthetic migration of it.
    python3 CascadeServer/research/reconcile_test.py      (needs git history of this repository at 698ba9569117)
"""
import importlib.util, json, re, subprocess, sys, tarfile, tempfile, tomllib, io
from pathlib import Path
import yaml
HERE = Path(__file__).resolve().parent; REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="reconcile-test-"))
raw = subprocess.run(["git", "-C", str(REPO), "archive", "698ba9569117", "RESEARCH/records"], capture_output=True, check=True).stdout
tarfile.open(fileobj=io.BytesIO(raw)).extractall(T / "reg")
reg = T / "reg/RESEARCH/records"; mem = T / "mem"; mem.mkdir()
spec = importlib.util.spec_from_file_location("rec", HERE / "reconcile_migration.py"); R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
KIND = {"obligation": "obligation", "opportunity": "opportunity", "idea": "question"}
for f in sorted(reg.glob("R-*.md")):               # a faithful synthetic migration, in the memory's format
    o = R.old_records(reg)[f.stem] if False else None
    t = f.read_text(); m = re.match(r"\+\+\+\n(.*?)\n\+\+\+\n(.*)$", t, re.S); fm, body = tomllib.loads(m.group(1)), m.group(2).strip()
    nid = R.new_id(fm["id"])
    rels = [{R.REL_MAP[k]: R.new_id(x)} for k in R.REL_MAP for x in fm.get(k) or []]
    nfm = {"id": nid, "kind": KIND[fm["kind"]], "version": "N", "author": "x", "origin": f"earlier register 698ba9569117: RESEARCH/records/{f.name}",
           "books": [b.replace("Book ", "") for b in fm["targets"]], "relations": rels, "migrated": True}
    extra = f"\n\n---\n\n*Migrated from the earlier register* (link), where it was `{fm['kind']}`, status `{fm['status']}`.\n\nSources recorded there:\n" + "".join(f"- {x}\n" for x in fm["sources"])
    if fm.get("aliases"): extra += "\nAliases: " + ", ".join(fm["aliases"]) + "\n"
    if fm.get("disposition"): extra += "\nDisposition: " + fm["disposition"] + "\n"
    (mem / f"{nid}.md").write_text("---\n" + yaml.safe_dump(nfm, sort_keys=False, allow_unicode=True) + "---\n\n" + body + extra)
(mem / "2026-12-03-earlier-register-dispositions.md").write_text("---\nid: 2026-12-03-earlier-register-dispositions\nkind: note\n---\n\n# Dispositions\n\nx\n")
P = F = 0
def ok(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + ("" if c else f"  [{str(x)[:300]}]"))
res = R.reconcile(reg, mem)
ok(res["register_records"] == 277 and res["memory_records"] == 278 and res["compared"] == 277, "counts: 277 → 278", res["register_records"])
ok(res["memory_only"] == ["2026-12-03-earlier-register-dispositions"] and not res["missing_in_memory"], "the one memory-only record is named")
ok(res["faithful"] == 277, "a faithful migration is recognised as faithful, record by record", [r["issues"] for r in res["with_issues"]][:3])
ok(res["kind_changes"] == {"idea → question": 93}, "kind changes are listed as interpretation, not as errors", res["kind_changes"])
ok(len(res["status_changes"]) == 30, "every non-open original status is listed", len(res["status_changes"]))
# plant discrepancies
f = mem / "2026-12-01-common-cut.md"; t = f.read_text()
f.write_text(t.replace("Per-relation cuts need not supply a common cut", "Per-relation cuts supply a common cut"))
g = next(mem.glob("2026-12-01-distinction-operation-source.md")); g.write_text(g.read_text().replace("Disposition:", "Note:").replace("The public source establishes neither", "The public source establishes"))
h = next(p for p in mem.glob("*.md") if "relations:\n- relates" in p.read_text()); h.write_text(re.sub(r"relations:\n(- relates: \S+\n)", "relations: []\n", h.read_text(), count=1))
(mem / "2026-12-01-common-cut.md").rename(mem / "2026-12-01-common-cut.md")
res = R.reconcile(reg, mem)
bad = {r["new"]: r["issues"] for r in res["with_issues"]}
ok("2026-12-01-common-cut" in bad and "body" in bad["2026-12-01-common-cut"][0], "a changed sentence in the body is caught and shown", bad.get("2026-12-01-common-cut"))
ok(any("disposition_missing" in i for i in bad.get("2026-12-01-distinction-operation-source", [])), "a lost disposition is caught")
ok(any(any("relation_missing" in i for i in v) for v in bad.values()), "a dropped relation is caught")
ok(res["faithful"] == 274, "everything else still faithful", res["faithful"])
md = R.markdown(res)
ok("Transcription faithful (mechanically checked): 274 of 277" in md and "idea → question" in md, "the report states it plainly")
print(f"\n{P} passed, {F} failed  ({T})"); sys.exit(1 if F else 0)
