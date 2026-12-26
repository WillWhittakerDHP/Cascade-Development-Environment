#!/usr/bin/env python3
"""What proofs establish on the way: reasoning rebuilt inside a proof, parts two proofs share, one conclusion reached
from different premises, laws a proof never uses, and what stands between an open statement and its consumers.

    reasoning.py [--out DIR] build                       read every compiled theorem, list the leads and try them in Lean's kernel
    reasoning.py [--out DIR] leads [--in NAME|PREFIX …] [--kind KIND] [--limit N]    the leads, or those that touch some names
    reasoning.py try ID …                    build the term a lead needs and give it to the kernel, now
    reasoning.py premises NAME …             each structure a theorem assumes, replaced by the fields its proof uses
    reasoning.py check NAME …                who supplies the structures a theorem assumes; do its premises contradict
    reasoning.py uses FIELD                  the theorems whose statement or proof uses a structure's field, however
                                             the proof reaches it (projection, pattern matching, a longer chain)
    reasoning.py route WANTED                what assumes an open statement, with both directions stated in Lean, and what
                                             settles it; also for a definition that is a closed proposition
    reasoning.py recovers NEW ORIGINAL --by GENERAL …    does NEW prove what ORIGINAL states, resting on GENERAL and not on ORIGINAL

`--file F.lean` (premises, check, route, recovers) compiles a file of your own first and reads it with what it imports,
and nothing else.

`leads` and `uses` read what `build` made; the others import the compiled modules.  `tree.py build --only MODULE` compiles
a file and what it imports.  Every answer names the build it read, what was left out and why, and what is stale.

Kinds of lead:

    proved_inside      a part of one proof establishes a statement that a theorem already has, with premises the
                       theorem needs at hand.  Tried by putting the theorem there
    common_part        parts of two or more proofs establish one claim from the same premises.  Tried by making the part of
                       the first proof a lemma and using it in all of them
    same_goal          parts of two proofs reach one conclusion from different premises: each set is sufficient, its
                       members are needed together by that part, and the sets are alternatives.  What they have in common is for an
                       investigator to find; nothing is tried
    fewer_premises     a part of one proof reaches a theorem's conclusion from some of the theorem's premises
    fields_unused      a theorem assumes a structure and its proof uses only some of the fields

What is mechanical: finding equal keys, building the replacement, checking it.  A trial is `kernel` (the changed theorem
passed), `circular` (the theorem rests on the one that would use it), `refused` (with the reason) or `not tried` (it ran
out of time, or this program cannot build the replacement).  Equal keys say
that the conclusions agree and that the premises agree one by one, not how two premises share a variable, so a lead can be false;
a refusal shows that this replacement does not work, not that no relation exists.  A field a proof does not use is not
needed by that proof; a field it uses may still not be needed for the statement.  No lead is a claim about ancestry.

What is not found: a part that names nothing of Cascade's, except where a theorem states it; the same reasoning under
another definition, or on data of another type; parts under 24 nodes; a conclusion that differs by more than the names of
its variables, which includes one proved by a bare constructor of a definition's value and stated by its name.  A lead of a kind with more than `KEPT` is counted in `found` and not listed."""
import argparse
import atexit
import collections
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import finder  # noqa: E402
import population as POP  # noqa: E402

SCHEMA = "CASCADE-REASONING-1"
DATA = tree.DATA / "reasoning"
KINDS = ("proved_inside", "common_part", "same_goal", "fewer_premises", "fields_unused")
KEPT = {"proved_inside": 2000, "common_part": 1500, "same_goal": 500, "fewer_premises": 500, "fields_unused": 2000}
LIMIT = 2400            # seconds for one run of the program
STRIDE = 1000            # trials in one run of the program; each run's results are kept
GOAL_SIZE = 150         # a part smaller than this is not listed as `same_goal`
WIDE = 12               # a claim that more proofs than this establish is common stock, not a pair's shared reasoning
# the steps `simp`, `ring` and rewriting leave: a claim such a step proves is not one somebody would state
STEPS = ("Mathlib.Tactic.", "congr", "id", "Eq.mp", "Eq.trans", "Eq.symm", "Eq.refl", "forall_congr", "implies_congr",
         "of_eq_true", "eq_true", "eq_false", "funext", "propext", "Iff.of_eq", "eq_self", "Lean.", "Int.Linear.", "Nat.Linear.")


# -- Lean

def scratch(data=None):
    """A directory of this run's own: two runs at once must not read each other's files."""
    data = data or DATA
    data.mkdir(parents=True, exist_ok=True)
    for old in data.glob("work-*"):                          # a run that was stopped leaves its directory behind
        if time.time() - old.stat().st_mtime > 24 * 3600:
            shutil.rmtree(old, ignore_errors=True)
    d = pathlib.Path(tempfile.mkdtemp(prefix="work-", dir=data))
    atexit.register(shutil.rmtree, d, ignore_errors=True)
    return d


def tool(env, foundation):
    """Reasoning.lean as a native program, kept by its text and the foundation's identity."""
    src = HERE / "Reasoning.lean"
    out = DATA / "tool" / tree.digest_obj([tree.file_sha(src), foundation])
    exe = out / "reasoning"
    if exe.is_file():
        return exe, out.name
    out.mkdir(parents=True, exist_ok=True)
    work = scratch()
    for cmd in (["lean", f"--root={HERE}", "-o", str(work / "Reasoning.olean"), "-c", str(work / "Reasoning.c"), str(src)],
                ["leanc", "-O2", "-rdynamic", "-o", str(work / "reasoning"), str(work / "Reasoning.c")]):
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, cwd=work)
        if p.returncode:
            raise SystemExit(f"Reasoning.lean: {cmd[0]} failed:\n" + (p.stdout + p.stderr)[-3000:])
    (work / "reasoning").replace(exe)
    return exe, out.name


def population():
    """(environment, units read, units left out with the reason, identity).  A file whose compiled form was made from
    another text of it, or of something it imports, is stale and left out."""
    env, paths, foundation, project = finder.lean_setup()
    env["LEAN_PATH"] = os.pathsep.join([*map(str, finder.search_dirs()), *paths])
    g, external, _ = tree.graph()
    keys = tree.row_keys(g, external, tree.source_hashes(tree.ROOT, g), foundation)
    status = tree.read_json(tree.OUT / "STATUS.json")
    units, left = [], []
    for u in finder.units(project, {}, status):
        rel = u["file"].removeprefix(tree.TREE_PREFIX)
        row = status.get(rel) or {}
        if u["tier"] == "foundation":
            units.append({"module": u["module"], "file": u["file"], "key": foundation["build_id"]})
        elif u["state"] != "ok":
            left.append({"file": u["file"], "why": u["state"]})
        elif row.get("key") != keys.get(rel):
            left.append({"file": u["file"], "why": "stale: compiled before the file or an import of it changed"})
        else:
            units.append({"module": u["module"], "file": u["file"], "key": row["key"]})
    return env, units, left, foundation


def native(env, exe, *args):
    finder.big_stack()
    try:
        p = subprocess.run([str(exe), *map(str, args)], env=env, capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        raise SystemExit(f"reasoning {args[0]} did not finish in {LIMIT} s; nothing was written") from None
    if p.returncode:
        raise SystemExit("reasoning failed:\n" + tree.plain((p.stdout + p.stderr)[-3000:], (tree.OUT, "<build>")))
    return p.stdout.strip()


def groups(work, mods, env, log):
    """Lists of modules that one import can hold (a name two modules declare separates them)."""
    (work / "olean").mkdir(parents=True, exist_ok=True)
    env = dict(env, LEAN_PATH=os.pathsep.join([str(work / "olean"), env["LEAN_PATH"]]))
    out, pending = [], [sorted(mods)]
    while pending:
        _, got, deferred = POP.compile_group(work, len(out), pending.pop(), env, log)
        out.append(got)
        if deferred:
            pending.append(sorted(deferred))
    return out


def attempt(env, exe, jobs, mods, work):
    """Each job's result, in order."""
    if not jobs:
        return []
    work.mkdir(parents=True, exist_ok=True)
    (work / "jobs").write_text("".join(json.dumps(j, ensure_ascii=False) + "\n" for j in jobs), encoding="utf-8")
    (work / "mods").write_text("\n".join(sorted(mods)) + "\n", encoding="utf-8")
    native(env, exe, "try", work / "jobs", work / "mods", work / "tried")
    out = [json.loads(x) for x in (work / "tried").read_text(encoding="utf-8").splitlines()]
    if [r.pop("job") for r in out] != jobs:
        raise SystemExit("the answers are not those of these trials; nothing was kept")
    return out


def verdict(r):
    if r.get("ok"):
        return "kernel"
    why = str(r.get("why", ""))
    return "circular" if why.startswith("circular") else "not tried" if why.startswith(("stopped after", "the part uses a local")) else "refused"


# -- leads

def lead(kind, names, score, **more):
    ident = hashlib.sha256(json.dumps([kind, sorted(names), more.get("concl"), more.get("prem")]).encode()).hexdigest()[:12]
    return {"id": ident, "kind": kind, "score": score, "names": list(names), **more}


def by_steps(head):
    return head.startswith(STEPS)


def leads_of(rows):
    """Every lead the keys of `rows` give, best first within a kind, and how many of each there are."""
    rows = [r for r in rows if "left_out" not in r]
    known = {r["name"] for r in rows}
    stated = collections.defaultdict(list)                       # conclusion -> (theorem, its premises)
    for r in rows:
        if not r.get("aux"):
            stated[r["stmt"][0]].append((r["name"], frozenset(r["stmt"][1])))
    out, claims, goals = [], collections.defaultdict(dict), collections.defaultdict(dict)
    inside, fewer = {}, {}
    for r in rows:
        for concl, prem, size, owned, head in r["claims"]:
            have = frozenset(prem)
            for name, need in stated.get(concl, ()):
                if name == r["owner"] or head == name:
                    continue
                if need <= have:
                    at = (r["owner"], name)
                    if at not in inside or size > inside[at]["score"]:
                        inside[at] = lead("proved_inside", at, size, part_of=r["name"], theorem=name, concl=concl, prem=prem)
                elif have < need and owned:
                    at = (r["owner"], name)
                    if at not in fewer or len(have) < len(fewer[at]["prem"]):
                        fewer[at] = lead("fewer_premises", at, size, part_of=r["name"], theorem=name, concl=concl, prem=prem,
                                         premises=[len(have), len(need)])
            if owned and not by_steps(head):
                k = (concl, tuple(prem))
                if size > claims[k].get(r["owner"], (0,))[0]:
                    claims[k][r["owner"]] = (size, r["name"], head, r["module"])
    out += inside.values()
    out += (x for at, x in fewer.items() if at not in inside)
    best = {}                                                   # one set of proofs: its largest claim stands for the rest
    for (concl, prem), at in claims.items():
        if 1 < len(at) <= WIDE:
            heads = {h for _, _, h, _ in at.values()}
            if len(heads) == 1 and heads <= known:
                continue                                        # one theorem applied alike: already shared
            size, who = min(s for s, *_ in at.values()), tuple(sorted(at))
            files = len({m for *_, m in at.values()})
            x = lead("common_part", who, size * (len(at) - 1), size=size, files=files,
                     parts_of=[at[n][1] for n in who], concl=concl, prem=list(prem))
            if who in best:
                best[who]["others"] += 1
                if x["score"] <= best[who]["score"]:
                    continue
                x["others"] = best[who]["others"]
            best[who] = {"others": 0, **x}
        for owner, (size, name, head, module) in at.items():
            if size >= GOAL_SIZE:
                old = goals[concl].setdefault(owner, {})
                old[frozenset(prem)] = (size, name)
    out += best.values()
    pairs = {}
    for concl, at in goals.items():
        if not 1 < len(at) <= WIDE:
            continue
        minimal = {o: [p for p in ps if not any(q < p for q in ps)] for o, ps in at.items()}
        owners = sorted(at)
        for i, a in enumerate(owners):
            for b in owners[i + 1:]:
                if set(at[a]) & set(at[b]):
                    continue                                    # the same premises too: a common part
                pa, pb = (min(minimal[o], key=lambda p, o=o: (len(p), sorted(p))) for o in (a, b))
                size = min(at[a][pa][0], at[b][pb][0])
                if (a, b) not in pairs or size > pairs[a, b]["score"]:
                    pairs[a, b] = lead("same_goal", (a, b), size, concl=concl, both=len(pa & pb), alternatives=[
                        {"part_of": at[o][p][1], "prem": sorted(p)} for o, p in ((a, pa), (b, pb))])
    out += pairs.values()
    for r in rows:
        idle = [b for b in r.get("binders", ()) if b["idle"]]
        if idle and not r.get("aux"):
            out.append(lead("fields_unused", [r["name"]], sum(len(b["idle"]) for b in idle),
                            structures=[{k: b[k] for k in ("structure", "used", "idle")} for b in idle]))
    out.sort(key=lambda x: (KINDS.index(x["kind"]), -x["score"], x["id"]))
    counts = collections.Counter(x["kind"] for x in out)
    kept = collections.Counter()
    rest = []
    for x in out:
        kept[x["kind"]] += 1
        if kept[x["kind"]] <= KEPT[x["kind"]]:
            rest.append(x)
    return rest, {k: counts[k] for k in KINDS}


def job(x):
    k = {"concl": x.get("concl"), "prem": x.get("prem")}
    if x["kind"] == "proved_inside":
        return [{"kind": "reuse", "in": x["part_of"], "by": x["theorem"], **k}]
    if x["kind"] == "common_part":
        return [{"kind": "extract", "in": x["parts_of"], **k}]
    if x["kind"] == "same_goal":
        return [{"kind": "show", "in": a["part_of"], "concl": x["concl"], "prem": a["prem"]} for a in x["alternatives"]]
    if x["kind"] == "fewer_premises":
        return [{"kind": "show", "in": x["part_of"], **k}]
    return [{"kind": "premises", "in": x["names"][0]}]


def beside(files, env, current, work):
    """Compile files outside the tree against its current modules; (environment, their module names)."""
    env = dict(env, LEAN_PATH=os.pathsep.join([str(work), env["LEAN_PATH"]]))
    names = []
    for f in files:
        f = f.resolve()
        mine = [m for m in re.findall(r"^(?:public )?import (?:all )?(\S+)", f.read_text(encoding="utf-8"), re.M)
                if m.split(".")[0] == tree.ROOT.name and m not in current]
        if mine:
            raise SystemExit(f"{f.name} imports what is not compiled from the present sources: " + ", ".join(mine))
        p = subprocess.run(["lean", f"--root={f.parent}", "-o", str(work / f"{f.stem}.olean"), str(f)], env=env, capture_output=True, text=True)
        if p.returncode:
            raise SystemExit(f"{f.name} does not elaborate:\n" + tree.plain((p.stdout + p.stderr)[:2000], (f.parent, "<file>")))
        names.append(f.stem)
    return env, names


# -- the commands

def build(out, log=print, setup=None, data=DATA):
    t0 = time.time()
    env, units, left, foundation = setup or population()
    exe, key = tool(env, foundation)
    out.mkdir(parents=True, exist_ok=True)
    scans = data / "scan"
    scans.mkdir(parents=True, exist_ok=True)
    place = {u["module"]: scans / tree.digest_obj([key, u["module"], u["key"]]) for u in units}
    todo = [m for m, p in place.items() if not p.is_file()]
    work = scratch(data)
    log(f"{len(units)} modules compiled and current, {len(left)} left out; {len(todo)} to read")
    split = groups(work, list(place), env, log)
    for mods in split:
        want = sorted(set(mods) & set(todo))
        if not want:
            continue
        (work / "want").write_text("\n".join(want) + "\n")
        (work / "mods").write_text("\n".join(mods) + "\n")
        log(native(env, exe, "scan", work / "want", work / "mods", work / "scan.jsonl"))
        rows = {m: [] for m in want}
        for line in (work / "scan.jsonl").read_text(encoding="utf-8").splitlines():
            rows[json.loads(line)["module"]].append(line)
        for m, lines in rows.items():
            tmp = place[m].with_suffix(".tmp")
            tmp.write_text("".join(x + "\n" for x in sorted(lines)), encoding="utf-8")
            tmp.replace(place[m])
    for p in scans.iterdir():
        if p not in set(place.values()):
            p.unlink()
    rows = [json.loads(x) for m in sorted(place) for x in place[m].read_text(encoding="utf-8").splitlines()]
    log(f"{len(rows)} theorems read in {time.time() - t0:.0f}s")
    found, counts = leads_of(rows)
    home = {r["name"]: r["module"] for r in rows}
    tried = [x for x in found if x["kind"] in ("proved_inside", "common_part")]
    unit = {u["module"]: u["key"] for u in units}
    memo, kept = tree.read_json(data / "trials.json"), {}       # a result holds until a module it reads changes
    of = {x["id"]: x.get("parts_of") or [x["part_of"], x["theorem"]] for x in tried}
    ident = {x["id"]: tree.digest_obj([key, job(x)[0], [unit[home[n]] for n in of[x["id"]]]]) for x in tried}
    for x in tried:
        if ident[x["id"]] in memo:
            x["trial"] = kept[ident[x["id"]]] = memo[ident[x["id"]]]
    for mods in split:                                          # a trial needs its declarations in one import
        here = set(mods)
        now = [x for x in tried if "trial" not in x and all(home[n] in here for n in of[x["id"]])]
        for i in range(0, len(now), STRIDE):
            part = now[i:i + STRIDE]
            for x, r in zip(part, attempt(env, exe, [job(x)[0] for x in part], mods, work)):
                x["trial"] = kept[ident[x["id"]]] = {"result": verdict(r), **{k: v for k, v in r.items() if k != "ok"}}
            tree.write_json(data / "trials.json", {**memo, **kept})
            log(f"{i + len(part)} of {len(now)} reuses tried, {time.time() - t0:.0f}s")
    tree.write_json(data / "trials.json", kept)
    for x in tried:
        x.setdefault("trial", {"result": "not tried", "why": "its modules declare one name twice and cannot be imported together"})
    fields = collections.defaultdict(set)
    for r in rows:
        for b in r.get("binders", ()):
            for chain in b["used"]:
                for f in chain:
                    fields[f].add(r["owner"])
    results = collections.Counter((x["kind"], x["trial"]["result"]) for x in tried)
    meta = {"schema": SCHEMA, "tool": key, "foundation": foundation["build_id"], "lean": foundation["lean"],
            "read": {"modules": len(units), "theorems": len(rows)},
            "left_out": left, "theorems_left_out": [{"name": r["name"], "why": r["left_out"]} for r in rows if "left_out" in r],
            "found": counts, "kept": dict(collections.Counter(x["kind"] for x in found)),
            "trials": {k: {v: n for (a, v), n in sorted(results.items()) if a == k} for k in ("proved_inside", "common_part")},
            "conclusion_supplied": sorted([r["name"], r["supplied"]] for r in rows if r.get("supplied") and not r.get("aux"))}
    tree.write_json(out / "leads.json", {"meta": meta, "leads": found, "modules": {n: home[n] for x in found for n in
                    (*x["names"], *x.get("parts_of", ()), *([x["part_of"]] if "part_of" in x else ()),
                     *(a["part_of"] for a in x.get("alternatives", ()))) if n in home}})
    tree.write_json(out / "uses.json", {f: sorted(v) for f, v in sorted(fields.items())})
    log(json.dumps({"secs": round(time.time() - t0, 1), "found": counts, "trials": meta["trials"]}))
    return meta


def made(out):
    doc = tree.read_json(out / "leads.json")
    if doc.get("meta", {}).get("schema") != SCHEMA:
        raise SystemExit(f"no leads at {out}: run reasoning.py build (after tree.py build)")
    return doc


def stamp(meta):
    return {k: meta[k] for k in ("foundation", "read", "found", "kept", "trials")} | {
        "left_out": {"modules": len(meta["left_out"]), "theorems": len(meta["theorems_left_out"])}}


def touches(x, where):
    return any(n == w or n.startswith(w + ".") for w in where for n in x["names"])


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=pathlib.Path, default=DATA / "out", help="where `build` puts its result")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("build")
    le = sub.add_parser("leads"); le.add_argument("--in", dest="where", nargs="*", default=[])
    le.add_argument("--kind", choices=KINDS); le.add_argument("--limit", type=int, default=20)
    for name in ("try", "premises", "check", "uses", "route"):
        p = sub.add_parser(name); p.add_argument("what", nargs="+")
        if name not in ("try", "uses"):
            p.add_argument("--file", type=pathlib.Path, action="append", default=[])
    p = sub.add_parser("recovers"); p.add_argument("what", metavar="NEW"); p.add_argument("original")
    p.add_argument("--by", nargs="+", default=[]); p.add_argument("--file", type=pathlib.Path, action="append", default=[])
    a = ap.parse_args(argv)
    show = lambda d: print(json.dumps(d, indent=1, ensure_ascii=False))  # noqa: E731
    if a.cmd == "build":
        build(a.out)
        return 0
    if a.cmd == "leads":
        doc = made(a.out)
        got = [x for x in doc["leads"] if (not a.kind or x["kind"] == a.kind) and (not a.where or touches(x, a.where))]
        show({"from": stamp(doc["meta"]), "matching": len(got), "leads": got[:a.limit]})
        return 0
    if a.cmd == "uses":
        made(a.out)
        uses = tree.read_json(a.out / "uses.json")
        show({w: uses.get(w, "no theorem assumes this structure and uses this field") for w in a.what})
        return 0
    env, units, left, foundation = population()
    exe, _ = tool(env, foundation)
    everything = [u["module"] for u in units]
    if a.cmd == "try":
        doc = made(a.out)
        by_id = {x["id"]: x for x in doc["leads"]}
        missing = [i for i in a.what if i not in by_id]
        if missing:
            raise SystemExit("no lead has the id " + ", ".join(missing))
        jobs = [(i, j) for i in a.what for j in job(by_id[i])]
        mods = {doc["modules"][n] for i, j in jobs for n in [*([j["in"]] if isinstance(j["in"], str) else j["in"]),
                                                             *([j["by"]] if "by" in j else [])] if n in doc["modules"]}
        gone = sorted(mods - set(everything))
        if gone:
            raise SystemExit("not compiled from the present sources: " + ", ".join(gone) + " (tree.py build --only …)")
        got = attempt(env, exe, [j for _, j in jobs], mods, scratch())
        show([{"id": i, "kind": by_id[i]["kind"], "names": by_id[i]["names"], "result": verdict(r) if j["kind"] != "show" else "shown",
               **r} for (i, j), r in zip(jobs, got)])
        return 0
    if a.cmd == "recovers":
        jobs = [{"kind": "recovers", "in": a.what, "original": a.original, "by": a.by}]
    else:
        jobs = [{"kind": a.cmd, "in": n} for n in a.what]
    if a.file:
        env, mods = beside(a.file, env, set(everything), scratch())
        show({"from": {"foundation": foundation["build_id"], "files": [f.name for f in a.file], "only": "these files and what they import"},
              "results": [{"name": j["in"], **r} for j, r in zip(jobs, attempt(env, exe, jobs, mods, scratch()))]})
        return 0
    mods = groups(scratch(), everything, env, lambda *x: print(*x, file=sys.stderr))[0]
    show({"from": {"foundation": foundation["build_id"], "modules": len(mods), "left_out": len(left) + len(everything) - len(mods)},
          "results": [{"name": j["in"], **r} for j, r in zip(jobs, attempt(env, exe, jobs, mods, scratch()))]})
    return 0


if __name__ == "__main__":
    sys.exit(main())
