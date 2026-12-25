#!/usr/bin/env python3
"""What a change does to the mathematics that is already there, and whether it may be integrated.

    assess.py judge --a FACTS --b FACTS [--evidence FILE ...] [--cited FILE | --cited-url URL] [--out DIR]
    assess.py pair --base COMMIT [--data DIR] [--cited-url URL] [--out DIR] [--summary FILE]
                    build and read both revisions here (Lean), then judge; before landing: --base its merge-base
    assess.py published --dump DIR --out DIR --revision COMMIT [--previous DIR]
                    what the server's refresh publishes with each corpus edition: this reading, the comparison with
                    the reading before it, and the comparison with the last adopted edition
    assess.py plan --base COMMIT
                    whether the change could alter any mathematics: `needs=true|false`, without Lean

`compare.py` says what became of every declaration, and finds what was renamed, moved or merged from the declarations
themselves.  This says what follows from that.  A FACTS is a dump directory or the one file `compare.py pack` makes.
What the declarations cannot show, `pair` reads from the messages of the commits it judges, one to a line:
    Moved: OLD=NEW        which declaration OLD became, where more than one could be
    Removed: NAME         NAME is meant to go, though something outside the corpus cites it

A record of the server cites a declaration by its name and its closure digest, and is answered by resolver.py from the
corpus as it is.  So whether a change loses a citation is found by asking that resolver before and after it.

Refused (exit 1):
  - a file that compiled at A and is still there does not compile at B;
  - a Laboratory instrument names a declaration that is gone or has another name;
  - what a record of the server cites (a review, a bank application) could no longer be found, under its name or by
    its closure digest, and no commit says it is meant to go.  One that has only another name is found by its digest.
    When it cannot be learned what is cited, that is refused too;
  - a cited declaration would go while another with the same closure digest stood beside it: the citation would then
    be answered with that other one.  No commit message allows this;
  - the comparison of the change itself is unresolved;
  - until the edition arrangements are activated, an M2 or M3 change to a declaration of the adopted release;
  - an axiom outside propext, Classical.choice and Quot.sound.
Everything else is shown and does not block: other M2 and M3 changes, new permitted axioms, computability, attributes,
reused names, names that vanished uncited, and the residual questions.  `leaves` names every theorem that goes, one whose
statement another theorem keeps with a proof of its own included.

A residual question is what the comparison could not settle, with the kind of expertise it asks for.  Its key is the
declarations and the digest of the evidence, so the same question on unchanged evidence keeps its key.  It is reported,
never answered here, and nothing is settled because nobody looked."""
import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare as C  # noqa: E402
import resolver as RS  # noqa: E402

SCHEMA = "CASCADE-ASSESSMENT-1"
CAP = 12
PACKET = 12                               # declarations a question's packet spells out
SAID = re.compile(r"^(?:Moved: (?P<old>[^\s=]+)=(?P<new>[^\s=]+)|Removed: (?P<gone>\S+))\s*$", re.M)


def said(messages):
    """What the messages of a change say became of a declaration, as evidence the comparison checks."""
    found = list(SAID.finditer(messages))
    moved = [{"old": m["old"], "new": m["new"]} for m in found if m["old"]]
    gone = [{"name": n, "reason": "the change says it is meant to go"} for n in dict.fromkeys(m["gone"] for m in found if m["gone"])]
    return ([C.entry("move", None, None, mapping={"declarations": moved, "modules": {}})] if moved else []) \
        + ([C.entry("remove", None, None, removals=gone)] if gone else [])


# ---------------------------------------------------------------- who cites what

INSTRUMENT = "a Laboratory instrument"


def registry_cites(repo):
    """The declarations the Laboratory's instruments name, read from the registry's syntax."""
    import ast
    p = pathlib.Path(repo) / "CascadeLab/cascadelab/registry.py"
    out = set()
    if p.is_file():
        for node in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Dict):
                for k, v in zip(node.keys, node.values):
                    if isinstance(k, ast.Constant) and k.value == "declarations" and isinstance(v, ast.List):
                        out.update(x.value for x in v.elts if isinstance(x, ast.Constant) and isinstance(x.value, str))
    return out


def cited_by(names, closures, repo=None, url=None, known=None):
    """What cites one of these names or closure digests: (the names an instrument uses, the server's citations as
    [{"name", "closure"}], why those could not all be learned).  `known`: citations already in hand."""
    names, closures = sorted(set(names)), sorted(set(closures))
    instruments = registry_cites(repo or C.HERE.parents[1]) & set(names)
    if known is not None:
        return instruments, [c for c in known if c["name"] in names or c["closure"] in closures], None
    if not url:
        return instruments, [], "nothing here can say what the server's records cite"
    found = set()
    try:
        for i in range(0, max(len(names), len(closures)), 500):
            req = urllib.request.Request(url, data=json.dumps({"names": names[i:i + 500], "closures": closures[i:i + 500]}).encode(),
                                         headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(req, timeout=60) as r:
                found |= {(c["name"], c["closure"]) for c in json.load(r)["cited"]}
    except Exception as e:  # noqa: BLE001 — not knowing is an answer of its own here
        return instruments, [], f"the server could not say what its records cite ({type(e).__name__})"
    return instruments, [{"name": n, "closure": c} for n, c in sorted(found, key=str)], None


def table(facts):
    """The resolver over one revision, as resolver.py makes it of an edition's facts."""
    present = {}
    for d in facts.decls:
        if d["own"] == "authored":
            present.setdefault(d["name"], []).append([d["module"], None, None, d.get("closure"), None])
    return RS.Resolver({"schema": RS.SCHEMA, "present": present})


def stakes(ta, tb):
    """{name: whether a citation of it is followed whoever makes it}, for the declarations before the change whose name
    is gone or whose closure digest other names have after it."""
    out = {n: False for n in ta.present if n not in tb.present}
    for closure, names in ta.having.items():
        after = tb.having.get(closure, set())
        if after != names:
            out.update({n: len(names) == len(after) == 1 for n in names})
    return out


def lost(citations, ta, tb):
    """The citations the change loses: [(the declaration it means before, the citation, the others with its content
    that stood beside it)]."""
    out = []
    for c in citations:
        digest = [c["closure"]] if c["closure"] else []
        was, now = ta.resolve(c["name"], digest), tb.resolve(c["name"], digest)
        if was["status"] != "identity":
            continue
        me, it = was["now"]["name"], (now.get("now") or {}).get("name")
        holders = ta.having.get(c["closure"], set())
        beside = holders - {me} if me in holders else set()
        if it != me and (it is None or it in beside or me in tb.having.get(c["closure"], ())):
            out.append((me, c, sorted(beside)))
    return out


# ---------------------------------------------------------------- the judgment

def questions(res, a, b):
    """The unresolved declarations grouped by what is in the way, each group one question with its packet."""
    groups = {}
    for r in res.get("records") or ():
        if r["status"] != "unresolved" or r.get("artifact"):
            continue
        reason = r["reason"]
        kind = reason["kind"]
        detail = {k: v for k, v in reason.items() if k not in ("kind", "via_parent")}
        # one failed module is one question, however many declarations it held; so is one unavailable dependency
        shared = kind in ("build_failed", "extraction_failed", "dependency_unavailable")
        key = (kind, json.dumps(detail, sort_keys=True, default=str)) if shared else (kind, r["module"], r["name"])
        groups.setdefault(key, (kind, detail, []))[2].append(r)
    out = []
    for kind, detail, rows in groups.values():
        rows.sort(key=lambda r: r["name"])
        ends = []
        for r in rows:
            da = next((a.decls[i] for i in a.by_name.get(r["name"], ()) if a.decls[i]["module"] == r["module"]), {})
            new = (r.get("target") or {}).get("name")
            db = [b.decls[i] for i in b.by_name.get(new or r["name"], ())]
            ends.append([[da.get(k) for k in ("td", "vd", "tc")], sorted([d["name"], d.get("td"), d.get("vd")] for d in db)])
        text, who = C.REASONS[kind]
        q = {"kind": kind, "asks": who, "what": text, "declarations": [r["name"] for r in rows][:PACKET], "count": len(rows),
             "modules": sorted({r["module"] for r in rows})[:PACKET], "evidence": json.loads(json.dumps(detail, default=str)),
             "successors": sorted({(r.get("target") or {}).get("name") for r in rows if r.get("target")})[:PACKET]}
        q["evidence_digest"] = C.digest_obj([detail if kind not in ("build_failed", "extraction_failed") else
                                             [detail.get("module"), detail.get("diagnostic")], ends])[:16]
        q["key"] = C.digest_obj([kind, sorted(r["name"] for r in rows), q["evidence_digest"]])[:16]
        out.append(q)
    return sorted(out, key=lambda q: (q["kind"], -q["count"], q["key"]))


def read(x):
    """A reading to judge.  A dump directory is packed first: that is where a declaration gets its closure digest."""
    if isinstance(x, C.Facts) or not pathlib.Path(x).is_dir():
        return C.as_facts(x)
    with tempfile.TemporaryDirectory() as tmp:
        C.pack(x, pathlib.Path(tmp) / "reading.json.gz")
        return C.load_facts(pathlib.Path(tmp) / "reading.json.gz")


def judge(a, b, evidence=(), cited=None, activated=False, historical=lambda module: False, config=None):
    """The assessment of revision `b` against `a`.  `cited(names, closures)` answers as `cited_by` does."""
    a, b = read(a), read(b)
    cfg = dict(config or {})
    # material kept as history that compiles on neither side takes nothing from the comparison
    if a.failures and all(historical(m) and m in b.failures for m in a.failures):
        cfg["allow_missing_facts"] = [*cfg.get("allow_missing_facts", ()), "unread_modules"]
    res = C.compare(a, b, list(evidence), cfg)
    doc = {"schema": SCHEMA, "execution": res["execution"], "inputs": res["inputs"]}
    if res["execution"]["status"] != "completed":
        doc.update(refused=[{"why": "the comparison did not run: " + str(res["execution"].get("reason"))}], questions=[],
                   verdict="could not run")
        return doc, res
    f, recs = res["finding"], res["records"]
    refused, shown = [], []

    def names(rows):
        ns = sorted(r["name"] for r in rows)
        return {"count": len(ns), "names": ns[:CAP]}
    broken = sorted(m for m in b.failures if m not in a.failures)
    broken = [m for m in broken if any(d["module"] == m for d in a.decls) or m in a.imports]
    if broken:
        refused.append({"why": "compiled before and does not now", "count": len(broken), "names": broken[:CAP],
                        "first": (b.failures[broken[0]].get("diagnostic") or "")[:300]})
    gone = [r for r in recs if r.get("accounting") == "gap" and not r.get("artifact")]
    renamed = [r for r in recs if r.get("target") and r["target"]["name"] != r["name"] and not r.get("artifact")
               and r.get("own", "authored") == "authored" and r["status"] == "classified"]
    ta, tb = table(a), table(b)
    at_stake = stakes(ta, tb)
    asked = {**dict.fromkeys(r["name"] for r in gone + renamed), **at_stake}
    instruments, citations, unknown = (), [], None
    if asked and cited:
        instruments, citations, unknown = cited(set(asked), {x[3] for n in at_stake for x in ta.present[n] if x[3]})
    elif gone:
        unknown = "nobody was asked"
    left = {r["name"] for r in gone + renamed}
    named = [r for r in recs if r["name"] in instruments and r["name"] in left and not r.get("artifact")]
    if named:
        refused.append({"why": "a Laboratory instrument names it, and it is gone or renamed", **names(named),
                        "remedy": "give the instrument the declaration's present name in CascadeLab/cascadelab/registry.py"})
    meant = {x["name"] if isinstance(x, dict) else x for e in evidence for x in e.get("removals") or ()}
    losses = lost(citations, ta, tb)
    twins = {n: beside for n, _, beside in losses if beside}
    hit = {n: sorted({c["name"] for m, c, _ in losses if m == n}) for n, _, beside in losses if not beside and n not in meant}
    if twins:
        refused.append({"why": "cited outside the corpus, and would be taken for another declaration with the same content",
                        "count": len(twins), "names": sorted(twins), "beside": twins,
                        "remedy": "keep the cited declaration as it is; where one of them has to go, let it be one that nothing cites"})
    if hit:
        refused.append({"why": "cited outside the corpus, and could no longer be found", "count": len(hit), "names": sorted(hit),
                        "cited_as": hit,
                        "remedy": "keep it, or one declaration that says the same; or, if it is meant to go, say so in the message of a commit "
                                  "of this change, on a line of its own: Removed: NAME"})
    alone = lambda n: all(ta.having.get(x[3], {n}) == {n} for x in ta.present.get(n, ()))  # noqa: E731
    unsure = sorted({r["name"] for r in gone} | {n for n, safe in at_stake.items() if cited and not safe and not (n in meant and alone(n))}) \
        if unknown else []
    if unsure:
        refused.append({"why": f"{len(unsure)} declaration(s) vanished, or changed so that a citation could lose them, and "
                               f"whether anything cites them is not known: {unknown}", "count": len(unsure), "names": unsure[:CAP],
                        "remedy": "run the check again when the server answers"})
    qs = questions(res, a, b)
    if qs:
        refused.append({"why": "the comparison of this change is unresolved", "count": sum(q["count"] for q in qs),
                        "questions": [q["key"] for q in qs][:CAP],
                        **({"remedy": "where a declaration could have become more than one, say which in the message of a commit of this "
                                      "change, on a line of its own: Moved: OLD=NEW"}
                           if any(q["kind"] == "migration_evidence_missing" for q in qs) else {})})
    changed = [r for r in recs if r.get("class") in ("M2", "M3") and not r.get("artifact")]
    adopted = [r for r in changed if r["module"] in a.adopted]
    if adopted and not activated:
        refused.append({"why": "changes adopted mathematics outside a candidate (M2 or M3)", **names(adopted)})
    if f["nonstandard_axioms"]:
        refused.append({"why": "an axiom the corpus does not accept", "names": f["nonstandard_axioms"]})
    rest = [r for r in changed if r["module"] not in a.adopted and r not in gone]
    for why, rows in (("restated or strengthened (M2)", [r for r in rest if r["class"] == "M2"]),
                      ("changed (M3)", [r for r in rest if r["class"] == "M3" and r.get("accounting") != "intended_removal"]),
                      ("removed, as the change says", [r for r in rest if r.get("accounting") == "intended_removal"]),
                      ("gone, and cited by nothing outside the corpus", [r for r in gone if r["name"] not in {**hit, **twins} and r not in named] if not unknown else []),
                      ("their statements stand under another name, with another proof: these proofs go", [r for r in renamed if r.get("proof") and r not in named and r.get("class") in ("M0", "M1")]),
                      ("renamed or merged, the same declaration", [r for r in renamed if not r.get("proof") and r not in named and r.get("class") in ("M0", "M1")])):
        if rows:
            shown.append({"what": why, **names(rows)})
    for key, what in (("new_axioms", "newly rest on a permitted axiom"), ("attribute_changes", "attributes changed"),
                      ("computability_lost", "no longer computable"), ("evaluation_changed", "evaluate differently")):
        if f[key]["count"]:
            shown.append({"what": what, "count": f[key]["count"], "names": f[key]["names"][:CAP]})
    if f["reused_count"]:
        shown.append({"what": "names now used for something else", "count": f["reused_count"], "names": [r["name"] for r in f["reused"]][:CAP]})
    leaves = {}
    for r in gone + [r for r in recs if r.get("accounting") == "intended_removal" and not r.get("artifact")] + renamed:
        if r["kind"] != "theorem":
            continue
        to = (r.get("target") or {}).get("name")
        if to is None:
            leaves[r["name"]] = "removed, as the change says" if r.get("accounting") == "intended_removal" else "gone"
        elif r.get("class") in ("M2", "M3"):
            leaves[r["name"]] = f"{to} takes its place and says something else"
        elif r.get("proof"):
            leaves[r["name"]] = f"{to} says the same, with another proof: this proof goes"
    doc.update({"verdict": "refused" if refused else "may be integrated", "refused": refused, "shown": shown, "questions": qs,
                "leaves": [{"name": n, "how": leaves[n]} for n in sorted(leaves)],
                "classes": f["classes"], "additions": f["additions"]["count"], "version": f["version"],
                "coverage": {k: res["coverage"][k] for k in ("declarations_a", "declarations_b", "classified", "unresolved", "exclusions")},
                "sigma": f["sigma"], "upstream": [{k: u.get(k) for k in ("kind", "name", "class", "affected_count")} for u in f["upstream_changes"]][:CAP]})
    doc["key"] = C.digest_obj([res["inputs"]["key"], C.file_sha(__file__), sorted(instruments), citations])
    return doc, res


def text(doc):
    L = [f"assessment: {doc['verdict']}"]
    if "classes" in doc:
        c = doc["classes"]
        L.append(f"  {doc['coverage']['declarations_a']} declarations before: {c['M0']} unchanged, {c['M1']} moved or renamed with "
                 f"checked evidence, {c['M2']} restated, {c['M3']} changed or gone, {doc['coverage']['unresolved']} unresolved; "
                 f"{doc['additions']} new")
    for x in doc["refused"]:
        L.append(f"  REFUSED: {x['why']}" + (f" ({x['count']})" if x.get("count") else "") +
                 (": " + ", ".join(x["names"][:6]) if x.get("names") else ""))
        L += [f"    {k}: {x[k]}" for k in ("first", "remedy") if x.get(k)]
    for x in doc.get("shown", ()):
        L.append(f"  {x['what']}: {x['count']}: " + ", ".join(x["names"][:4]) + (" …" if x["count"] > 4 else ""))
    L += [f"  leaves: {x['name']}: {x['how']}" for x in doc.get("leaves", ())]
    for q in doc["questions"][:CAP]:
        L.append(f"  question {q['key']} for the {q['asks']}: {q['what']} {', '.join(q['declarations'][:3])}"
                 + (f" and {q['count'] - 3} more" if q["count"] > 3 else ""))
    return "\n".join(L)


def published(dump, out, revision, previous=None):
    """`reading.json.gz` (what is compared of this revision), `since.json` (against the reading served before it, `previous`) and `edition.json` (against the last adopted
    edition: until the unifying edition that is the adopted release beneath the corpus)."""
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    release = release_of((HERE.parents[1] / "VERSIONS.json").read_text(encoding="utf-8"))
    who = {"revision": revision, "release": release}
    C.pack(dump, out / "reading.json.gz", who)
    now = C.load_facts(out / "reading.json.gz")
    past = historical_module()
    said = {}
    if previous and (pathlib.Path(previous) / "reading.json.gz").is_file():
        before = C.load_facts(pathlib.Path(previous) / "reading.json.gz")
        doc, res = judge(before, now, historical=past,
                         activated=before.identity.get("release") != release)
        doc["records"] = [r for r in res.get("records") or () if r["status"] == "unresolved" or r.get("class") != "M0"][:2000]
        said["since"] = doc
    if now.adopted:
        base = C.Facts([dict(d) for d in now.decls if d["module"] in now.adopted],
                       None if now.externals is None else list(now.externals.values()),
                       identity={"release": release, "foundation": now.identity.get("foundation")},
                       imports={m: x for m, x in now.imports.items() if m in now.adopted}, slimmed=True)
        base.adopted = set(now.adopted)
        said["edition"] = judge(base, now, historical=past)[0]
        said["edition"]["edition"] = release
        said["edition"]["reads"] = ("The adopted release is read as the corpus stands on it. Until the unifying edition "
                                    "it is a separate, pinned source, so its own declarations cannot differ here; what "
                                    "the corpus adds is counted as additions.")
    for name, doc in said.items():
        doc["revision"] = revision
        if isinstance(doc.get("execution"), dict):
            doc["execution"].pop("seconds", None)          # an edition's records hold no times (refresh.py)
        (out / f"{name}.json").write_text(json.dumps(doc, ensure_ascii=False, indent=1, default=str) + "\n", encoding="utf-8")
        print(f"{name}: " + text(doc).replace("\n", " | ")[:280])


def historical_module():
    import integrity
    cfg = integrity.settings()
    return lambda m: bool(integrity.historical(m.replace("«", "").replace("»", "").replace(".", "/") + ".lean", cfg))


# ---------------------------------------------------------------- both revisions, read here

def read_revision(root, data, out, tools, jobs=None):
    """Build and read the tree under `root` with the tools in `tools`, and pack what is compared."""
    env = {**os.environ, "CASCADE_CONSOLIDATION_DATA": str(data)}
    here = pathlib.Path(root) / "CascadeMemory/consolidation"
    if here.resolve() != pathlib.Path(tools).resolve():
        # both sides are read by one reader, so a difference is never the reader's
        for p in pathlib.Path(tools).iterdir():
            if p.suffix in (".py", ".lean") or p.name == "settings.json":
                shutil.copyfile(p, here / p.name)
    for args, codes in ((["tree.py", "build", "-j", str(jobs or os.cpu_count() or 2), "--quiet"], (0, 1)), (["finder.py", "dump", "-j", str(jobs or 3)], (0,))):
        t0 = time.time()
        p = subprocess.run([sys.executable, "-I", "-B", str(here / args[0]), *args[1:]], cwd=root, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"  {args[0]} {args[1]}: exit {p.returncode}, {time.time() - t0:.0f}s", flush=True)
        if p.returncode not in codes:
            raise SystemExit(f"{args[0]} failed in {root}:\n" + p.stdout[-3000:])
    C.pack(pathlib.Path(data) / "dump", out)


def pair(base, data, url, out, repo, jobs=None):
    out.mkdir(parents=True, exist_ok=True)
    git = lambda *a: subprocess.run(["git", "-C", str(repo), *a], check=True, capture_output=True, text=True).stdout.strip()  # noqa: E731
    base = git("rev-parse", "--verify", base + "^{commit}")
    was, now = release_of(git("show", base + ":VERSIONS.json")), release_of((repo / "VERSIONS.json").read_text(encoding="utf-8"))
    if was != now:
        why = f"the adopted release changes ({was} → {now}); its comparison is the candidate's own (candidate.py), and adoption is the Owner's"
        return {"schema": SCHEMA, "verdict": "could not run", "refused": [{"why": why}], "questions": []}, {}
    a, b = out / f"base-{base[:12]}.json.gz", out / "head.json.gz"
    tree = out / "base-tree"
    if not tree.is_dir():
        git("worktree", "add", "--detach", str(tree), base)
    try:
        if not a.is_file():
            print(f"base {base[:12]}", flush=True)
            read_revision(tree, data, a, HERE, jobs)
        print("head", flush=True)
        read_revision(repo, data, b, HERE, jobs)
    finally:
        git("worktree", "remove", "--force", str(tree))
    return judge(a, b, said(git("log", "--format=%B", f"{base}..HEAD")), lambda n, c: cited_by(n, c, repo, url), historical=historical_module())


def plan(base, repo):
    """What in the change could alter the corpus as it is read, or what is checked over all of it: a Lean file, what
    is read as the corpus, the integrity checks' settings, or the release beneath it."""
    names = subprocess.run(["git", "-C", str(repo), "diff", "--name-only", "--no-renames", base, "HEAD"], check=True,
                           capture_output=True, text=True).stdout.splitlines()
    tools = "CascadeMemory/consolidation/"
    return [n for n in names if n == "VERSIONS.json" or n in (tools + "settings.json", tools + "integrity.json",
                                                              tools + "foundation-plan.json", tools + "negative_controls.json",
                                                              "ci/commission-labels.json")
            or n.startswith("CascadeMemory/") and n.endswith(".lean") and not n.startswith(tools)]


def release_of(text_):
    return json.loads(text_)["cascade"]["active_release"]


def write(doc, res, out):
    out.mkdir(parents=True, exist_ok=True)
    (out / "assessment.json").write_text(json.dumps(doc, indent=1, ensure_ascii=False, default=str) + "\n", encoding="utf-8")
    if res.get("records") is not None:
        C.write_out(res, out / "comparison")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    j = sub.add_parser("judge")
    j.add_argument("--a", required=True); j.add_argument("--b", required=True)
    j.add_argument("--evidence", action="append", default=[]); j.add_argument("--cited")
    p = sub.add_parser("pair")
    p.add_argument("--base", required=True)
    p.add_argument("--data", type=pathlib.Path, default=None)
    p.add_argument("--summary", type=pathlib.Path)
    p.add_argument("-j", type=int, help="processes at once (default: every core to build, 3 to read)")
    for q in (j, p):
        q.add_argument("--cited-url"); q.add_argument("--out", type=pathlib.Path); q.add_argument("--json", action="store_true")
    q = sub.add_parser("published")
    for name in ("--dump", "--out", "--revision"):
        q.add_argument(name, required=True)
    q.add_argument("--previous")
    q = sub.add_parser("plan")
    q.add_argument("--base", required=True)
    a = ap.parse_args(argv)
    if a.cmd == "published":
        published(a.dump, a.out, a.revision, a.previous)
        return 0
    if a.cmd == "plan":
        import tree
        hits = plan(a.base, tree.REPO)
        print(f"needs={'true' if hits else 'false'}")
        print("".join(f"  {h}\n" for h in hits[:20]) or "nothing that is read as the corpus changes", file=sys.stderr)
        return 0
    if a.cmd == "judge":
        known = json.loads(pathlib.Path(a.cited).read_text(encoding="utf-8")) if a.cited else None
        doc, res = judge(a.a, a.b, C._evidence(a.evidence), lambda n, c: cited_by(n, c, None, a.cited_url, known),
                         historical=historical_module())
    else:
        import tree
        out = a.out or tree.DATA / "assess"
        doc, res = pair(a.base, a.data or tree.DATA, a.cited_url, out.resolve(), tree.REPO, a.j)
    if a.out:
        write(doc, res, a.out)
    print(json.dumps(doc, indent=1, ensure_ascii=False, default=str) if a.json else text(doc))
    if getattr(a, "summary", None):
        with open(a.summary, "a", encoding="utf-8") as f:
            f.write("### Comparison with the merge base\n\n```\n" + text(doc) + "\n```\n")
    return {"may be integrated": 0, "refused": 1}.get(doc["verdict"], 2)


if __name__ == "__main__":
    sys.exit(main())
