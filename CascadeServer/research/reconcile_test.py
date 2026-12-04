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
def fm_edit(q, f):
    m = re.match(r"---\n(.*?)\n---\n(.*)$", q.read_text(), re.S); d = yaml.safe_load(m.group(1)); f(d)
    q.write_text("---\n" + yaml.safe_dump(d, sort_keys=False, allow_unicode=True) + "---\n" + m.group(2))
def first_rel(p):
    m = re.search(r"relations:\n- relates: (\S+)\n", p.read_text()); return m.group(1) if m else None
def has_back(p):                                   # the target already relates back: dropping this side loses nothing
    tg = mem / f"{first_rel(p)}.md"; return tg.exists() and f"relates: {p.stem}" in tg.read_text()
h = next(p for p in sorted(mem.glob("*.md")) if first_rel(p) and not has_back(p))
fm_edit(h, lambda d: d.__setitem__("relations", d["relations"][1:]))
(mem / "2026-12-01-common-cut.md").rename(mem / "2026-12-01-common-cut.md")
res = R.reconcile(reg, mem)
bad = {r["new"]: r["issues"] for r in res["with_issues"]}
ok("2026-12-01-common-cut" in bad and "body" in bad["2026-12-01-common-cut"][0], "a changed sentence in the body is caught and shown", bad.get("2026-12-01-common-cut"))
ok(any("disposition_missing" in i for i in bad.get("2026-12-01-distinction-operation-source", [])), "a lost disposition is caught")
ok(any(any("relation_missing" in i for i in v) for v in bad.values()), "a dropped relation is caught")
ok(res["faithful"] == 274, "everything else still faithful", res["faithful"])
md = R.markdown(res)
ok("Transcription faithful (mechanically checked): 274 of 277" in md and "idea → question" in md, "the report states it plainly")
# a symmetric relation stored once, on the other record (the real migration did this 47 times)
mem2 = T / "mem2"; mem2.mkdir()
for q in mem.glob("*.md"): (mem2 / q.name).write_text(q.read_text())
for q in (mem2 / "2026-12-01-common-cut.md", mem2 / "2026-12-01-distinction-operation-source.md", mem2 / h.name):
    q.write_text((mem / q.name).read_text())
moved = next(q for q in sorted(mem2.glob("*.md")) if q.name != h.name and first_rel(q) and (mem2 / f"{first_rel(q)}.md").exists()
             and not has_back(q))
tgt = mem2 / f"{first_rel(moved)}.md"
fm_edit(moved, lambda d: d.__setitem__("relations", d["relations"][1:]))
fm_edit(tgt, lambda d: d.__setitem__("relations", (d.get("relations") or []) + [{"relates": moved.stem}]))
r2 = R.reconcile(reg, mem2); b2 = {r["new"]: r["issues"] for r in r2["with_issues"]}
ok(moved.stem not in b2 and any("relation_stored_on_target" in x for r in r2["rows"] if r["new"] == moved.stem for x in r["interpretation"]),
   "a relates link stored on the other record is faithful, and listed", b2.get(moved.stem))
# relative links rewritten to permalinks at the snapshot: faithful; to the wrong place or commit: caught
src = next(q for q in sorted(reg.glob("R-*.md")) if re.search(r"\]\((\.\./|[\w-]+\.md)", q.read_text()))
nq = mem2 / f"{R.new_id(src.stem)}.md"; body0 = nq.read_text()
perma = lambda rev: (lambda m: "](" + R.REPO_URL + rev + "/" + R.permalink_of(m.group(1)) + ")")
link = re.compile(r"\]\(((?:\.\./|[\w-]+\.md)[^)\s]*)\)")
R.SNAPSHOT = "698ba9569117"
nq.write_text(link.sub(perma("698ba9569117"), body0))
row = next(r for r in R.reconcile(reg, mem2)["rows"] if r["new"] == nq.stem)
ok(row["faithful"] and row["body"].startswith("identical up to link targets"), "relative links made permalinks at the snapshot are faithful", row)
nq.write_text(link.sub(perma("0123456789ab"), body0))
row = next(r for r in R.reconcile(reg, mem2)["rows"] if r["new"] == nq.stem)
ok(any("link_retargeted" in i for i in row["issues"]), "a permalink at another commit is caught", row["issues"])
nq.write_text(link.sub(lambda m: "](" + R.REPO_URL + "698ba9569117/README.md)", body0, count=1))
row = next(r for r in R.reconcile(reg, mem2)["rows"] if r["new"] == nq.stem)
ok(any("link_retargeted" in i for i in row["issues"]), "a permalink to another file is caught", row["issues"])
nq.write_text(link.sub(perma("698ba9569117"), body0).replace(" the ", " a ", 1))
row = next(r for r in R.reconcile(reg, mem2)["rows"] if r["new"] == nq.stem)
ok(row["body"].startswith("differs"), "a changed word beside rewritten links is still a difference", row["body"])
R.SNAPSHOT = None
print(f"\n{P} passed, {F} failed  ({T})"); sys.exit(1 if F else 0)
