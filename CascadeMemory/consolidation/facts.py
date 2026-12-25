#!/usr/bin/env python3
"""Facts and status over the whole corpus: one row per declaration somebody wrote.

    facts.py build [--out DIR]     from the dump now present; writes facts.jsonl, wanted.json, headers.json and FACTS.json
    facts.py show NAME             one declaration's row

Everything here is computed from the compiled declarations.  Nothing is set by hand and no name or text is
interpreted; the one authored marker is the type `Cascade.Wanted`.

facts.jsonl, by name (a declaration Lean generated for another is folded into that one):

    name kind module file line end tier    where it is; `kind` is the dump's, or `wanted`
    digests  {statement, closure, gloss}   what a review is keyed to:
             statement  the statement (a definition's body, a type's constructors included) as written
             closure    the same with every definition it unfolds through, by content: a rename does not change it
             gloss      the docstrings of the primitives it is stated with, or absent when none has one
    doc                                     its docstring
    sig value parts                         its signature as Lean prints it, a short definition's body, and a
                                            structure's fields or a type's constructors
    size     [statement, body or proof]     in nodes
    binders  [[info, is_prop], ...]         the leading binders: d explicit, i implicit, s strict, c instance
    refs     {statement, proof}             the written declarations of this population it names, in each place
    outside                                 the constants outside the population its statement names
    axioms   non-standard axioms only; `sorry` when its proof has one anywhere below it
    established   proved | not proved | -   a theorem's own standing
    roles    [...]   assumes  [...]   rests_on_open  [...]   form   specializes   witness_for   (when there are any)

Roles, all read from the shape of the statement or proof:

    characterization   `P ↔ Q` or an equality whose left side is one construction applied to variables
    equivalence        `P ↔ Q` with a construction of the population at the head of both sides
    limit              the conclusion is `¬ ∀ …`, `¬ X` under no hypothesis, or a separation
    separation         `∃ …, A ∧ ¬ B`
    obstruction        `¬ X` under an explicit hypothesis
    specialization     its proof is one written theorem applied, using no other
    bridge             an `↔` or an equality whose sides name constructions of two different developments
    witness            a construction that a limit names

wanted.json: every constant of type `Cascade.Wanted` with `state` (proved, refuted, open, undecided), the theorems that
settle it, those that assume it or its negation, those that hold it under further hypotheses, and the proved equivalences.  Only a
proof with standard axioms and no `sorry` settles.  A refutation leaves the results that assume the statement valid.

headers.json: file -> the text of its first module comment (`/-! … -/`), as its author wrote it; word search reads it."""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import families  # noqa: E402
import population as POP  # noqa: E402

SCHEMA = "CASCADE-FACTS-1"
DATA = tree.DATA
DEFAULT_OUT = DATA / "facts"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
WANTED = "Cascade.Wanted"
TYPES = ("structure", "inductive")
PRIMITIVE = TYPES + ("opaque", "axiom")
RELATIONS = ("proves", "refutes", "assumes", "assumes_not", "conditional", "conditional_not", "equivalent",
             "equivalent_not", "undecided")


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:32]


def lean_status(out, dump, written, env=None, log=print):
    """Run Status.lean over one import of every compiled module of the dump: its declaration rows and its open
    statements, by name.  `written`: the names whose signatures are printed.  `env` finds the modules (default: the tools' own build)."""
    index, _ = POP.read_index(dump)
    units, _ = POP.coverage(index)
    env = dict(env or POP.lean_setup()[0])
    work = out / "work"
    (work / "olean").mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join([str(work / "olean"), env["LEAN_PATH"]])
    body = "\n".join(x for x in POP.BODY.read_text(encoding="utf-8").splitlines() if not x.startswith("#cascadelab_trace"))
    decls, wanted, left = {}, {}, []
    (work / "modules.names").write_text("\n".join(sorted(written)) + "\n", encoding="utf-8")
    pending = [sorted({u["module"] for u in units})]
    while pending:
        k = len(left)
        name, mods, deferred = POP.compile_group(work, k, pending.pop(), env, log)
        if deferred:
            pending.append(sorted(deferred))
        left.append(deferred)
        (work / "modules").write_text("\n".join(mods) + "\n")
        probe = work / f"Status{k}.lean"
        probe.write_text(f"import {name}\nimport Lean\n{body}\n" + (HERE / "Status.lean").read_text(encoding="utf-8"),
                         encoding="utf-8")
        rows = work / "status.jsonl"
        rows.unlink(missing_ok=True)
        p = subprocess.run(["lean", str(probe)], text=True, capture_output=True, cwd=work,
                           env=dict(env, CASCADE_STATUS_OUT=str(rows), CASCADE_STATUS_MODULES=str(work / "modules")))
        if p.returncode or not rows.is_file():
            raise SystemExit("Status.lean failed:\n" + (p.stdout + p.stderr)[-3000:])
        log((p.stdout.strip().splitlines() or [""])[-1])
        for line in rows.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            if r["record"] == "decl":
                decls.setdefault(r["name"], r)
            else:
                have = wanted.setdefault(r["name"], r)
                for rel in RELATIONS:
                    have[rel] = sorted(set(have[rel]) | set(r[rel]))
    return decls, wanted


def primitives(an, docs):
    """For every declaration, a bit set of the glossed primitives its meaning rests on; and the glosses, in bit
    order, each {name, text}.  A type's gloss is its own docstring with those of its constructors and fields."""
    pop, D = an.pop, an.pop.decls
    own = {}
    for d in D:
        o = an.owner(d)
        if o and d["name"] in docs:
            own.setdefault(o, {})[d["name"].removeprefix(o + ".")] = docs[d["name"]]
    glosses, bit = [], [0] * len(D)
    for d in D:
        if d["kind"] in PRIMITIVE and an.top(d):
            text = {k: v for k, v in (("", docs.get(d["name"])), *sorted(own.get(d["name"], {}).items())) if v}
            if text:
                bit[d["i"]] = 1 << len(glosses)
                glosses.append({"name": d["name"], "text": text})
    reach = list(bit)
    for comp in families.sccs(len(D), an.edges):
        acc = 0
        for i in comp:
            acc |= bit[i]
            for j in an.edges[i]:
                acc |= reach[j]
        for i in comp:
            reach[i] = acc
    return reach, glosses


def build(out=DEFAULT_OUT, dump=POP.DUMP, env=None, log=print):
    t0 = time.time()
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    an = families.Analysis(dump)
    pop, D = an.pop, an.pop.decls
    t1 = time.time()
    said, wanted = lean_status(out, pathlib.Path(dump), {d["name"] for d in D if an.top(d)}, env, log)
    lean_secs = round(time.time() - t1, 1)
    docs = {n: r["doc"] for n, r in said.items() if r.get("doc")}
    reach, glosses = primitives(an, docs)
    gloss_of = {}

    def owner(name, unit):
        """The written declaration a constant belongs to, or None when it is outside the population."""
        seen = set()
        while name not in seen:
            seen.add(name)
            i = pop.resolve(name, unit)
            if i is None:
                return None
            if an.top(D[i]):
                return name
            name = an.owner(D[i]) or name
        return None

    def named(lists, unit, me):
        inside, outside = {}, {}
        for c in (c for x in lists for c in x):
            o = owner(c, unit)
            if o is None:
                outside[c] = 1
            elif o != me:
                inside[o] = 1
        return list(inside), list(outside)

    rows, by_name = [], {}
    for d in D:
        if not an.top(d):
            continue
        unit, name, kind = d["unit"], d["name"], d["kind"]
        t, v = d["type"], d.get("value") or {}
        ctors = d.get("ctors") or []
        meaning = [t["c"]] + ([v.get("c", [])] if kind in families.DEF_KINDS else []) + [c.get("c", []) for c in ctors]
        inside, outside = named(meaning, unit, name)
        proof = named([v.get("c", [])], unit, name)[0] if kind == "theorem" else []
        bits = reach[d["i"]]
        if bits not in gloss_of:
            used = [g for k, g in enumerate(glosses) if bits >> k & 1]
            # by content where there is some, so a renamed primitive with the same words is the same gloss
            gloss_of[bits] = digest(sorted(json.dumps(g["text"], sort_keys=True) for g in used)) if used else None
        r = d.get("range")
        row = {"name": name, "kind": "wanted" if name in wanted else kind, "module": d.get("module"),
               "file": pop.file[unit], "line": r[0] if r else None, "end": r[1] if r else None, "tier": pop.tier[unit],
               "digests": {"statement": digest(kind, t["d"], t["c"], v.get("d") if kind in families.DEF_KINDS else None,
                                               v.get("c") if kind in families.DEF_KINDS else None,
                                               [[c.get("label"), c.get("d"), c.get("c")] for c in ctors],
                                               d.get("struct_fields")),
                           "closure": an.B.dig[d["i"]], "gloss": gloss_of[bits]},
               "binders": [[b, int(p == "1")] for b, p in zip(d.get("binders") or "", d.get("bprop") or "")],
               "size": [t.get("n", 0), v.get("n", 0)],
               "refs": {"statement": inside, "proof": [p for p in proof if p not in set(inside)]}, "outside": outside}
        if d.get("private"):
            row["private"] = True
        s = said.get(name) or {}
        row.update({k: s[k] for k in ("doc", "sig", "value", "parts") if s.get(k)})
        if s.get("body"):
            row["body_key"] = digest(s["body"])
        ax = [a for a in d.get("axioms") or [] if a not in STANDARD]
        if "sorryAx" in ax:
            row["sorry"] = True
        if [a for a in ax if a != "sorryAx"]:
            row["axioms"] = [a for a in ax if a != "sorryAx"]
        row["established"] = "-" if kind != "theorem" else "not proved" if ax else "proved"
        if kind == "theorem":
            roles(row, d, s, an, owner)
        by_name.setdefault(name, row)
        rows.append(row)

    # what a limit is witnessed by: the constructions of its statement, or else those its proof is given
    for row in rows:
        if "limit" in row.get("roles", ()):
            for side in ("statement", "proof"):
                used = [by_name[n] for n in row["refs"][side] if n in by_name and by_name[n]["kind"] in
                        ("definition", "abbrev", "instance") and not by_name[n]["binders"]]
                for w in used:
                    w.setdefault("witness_for", []).append(row["name"])
                if used:
                    break
    for row in rows:
        if row.get("witness_for"):
            row.setdefault("roles", []).append("witness")
    settle(wanted, by_name)
    open_ = {n for n, w in wanted.items() if w["state"] not in ("proved", "refuted")}
    rests(rows, by_name, wanted, open_)
    for w in wanted.values():
        for n in w["assumes"] + w["assumes_not"]:
            if n in by_name:
                by_name[n].setdefault("assumes", []).append(w["name"])

    tmp = out / ".facts.tmp"
    with tmp.open("w", encoding="utf-8") as fh:
        for row in sorted(rows, key=lambda r: (r["name"], r["file"] or "")):
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    tmp.replace(out / "facts.jsonl")
    tree.write_json(out / "wanted.json", dict(sorted(wanted.items())))
    tree.write_json(out / "headers.json", headers({r["file"] for r in rows if r["file"]}))
    count = {}
    for row in rows:
        for x in [f"kind:{row['kind']}", f"tier:{row['tier']}", *(f"role:{r}" for r in row.get("roles", ()))]:
            count[x] = count.get(x, 0) + 1
    meta = {"schema": SCHEMA, "foundation": pop.index.get("foundation"),
            "declarations": len(rows), "counts": dict(sorted(count.items())),
            "wanted": {s: sum(1 for w in wanted.values() if w["state"] == s) for s in ("open", "proved", "refuted", "undecided")},
            "glossed_primitives": len(glosses),
            "unglossed_primitives": sorted(r["name"] for r in rows if r["kind"] in PRIMITIVE and not r.get("doc")),
            "files": {n: tree.file_sha(out / n) for n in ("facts.jsonl", "wanted.json", "headers.json")}}
    tree.write_json(out / "FACTS.json", meta)
    log(json.dumps({**{k: meta[k] for k in ("declarations", "counts", "wanted", "glossed_primitives")},
                    "secs": {"lean": lean_secs, "all": round(time.time() - t0, 1)}}))      # said, not recorded
    return meta


def headers(files, repo=tree.REPO):
    """file -> the text of its first module comment, for the files of this repository that open with one."""
    out = {}
    for f in sorted(files):
        p = pathlib.Path(repo) / f
        m = re.search(r"/-!(.*?)-/", p.read_text(encoding="utf-8"), re.S) if p.is_file() else None
        if m:
            out[f] = m.group(1).strip()
    return out


def development(module):
    """The development a module belongs to: its first area below the corpus root."""
    parts = [p for p in (module or "").split(".") if p not in ("CascadeMemory", "Cascade")]
    return parts[0] if parts else ""


def roles(row, d, said, an, owner):
    """The roles of one theorem, from the shape of its statement and proof."""
    concl, out = d.get("concl") or {}, []
    kind, unit = concl.get("kind"), d["unit"]
    explicit = any(b == "d" and p for b, p in row["binders"])
    form = said.get("form")

    def head(side):
        h = (concl.get(side) or {}).get("head")
        return owner(h, unit) if h else None

    def plain(side):
        s = concl.get(side) or {}
        return bool(s.get("args")) and all(a.startswith("v") for a in s["args"])

    if kind in ("iff", "eq"):
        left, right = head("lhs"), head("rhs")
        if kind == "iff" and left and right and left != right:
            out.append("equivalence")
        elif (left and plain("lhs")) or (kind == "iff" and right and plain("rhs")):
            out.append("characterization")
        pop = an.pop

        def places(side):
            found = {}
            for c in (concl.get(side) or {}).get("c", ()):
                o = owner(c, unit)
                i = pop.resolve(o, unit) if o else None
                if i is not None:
                    found[development(pop.decls[i].get("module"))] = 1
            return set(found)
        a, b = places("lhs"), places("rhs")
        if a - b and b - a:
            out.append("bridge")
    if form:
        row["form"], row["denies"] = form, said["denies"]
        if form == "separation":
            out += ["limit", "separation"]
        elif form == "not_forall" or not explicit:
            out.append("limit")
        else:
            out.append("obstruction")
    lead = said.get("proof_head")
    if lead and lead != row["name"]:
        o = owner(lead, unit)
        i = an.pop.resolve(o, unit) if o else None
        others = [n for n in row["refs"]["statement"] + row["refs"]["proof"] if n != o]
        def theorem(n):
            j = an.pop.resolve(n, unit)
            return j is not None and an.pop.decls[j]["kind"] == "theorem"
        if i is not None and an.pop.decls[i]["name"] != row["name"] and an.pop.decls[i]["kind"] == "theorem" and not any(theorem(n) for n in others):
            out.append("specialization")
            row["specializes"] = o
    if out:
        row["roles"] = out


def settle(wanted, by_name):
    """Each open statement's state.  Only a whole proof (no `sorry`, standard axioms) of the statement or of its negation counts."""
    def whole(n):
        return n in by_name and by_name[n]["established"] == "proved"
    for w in wanted.values():
        yes, no = [n for n in w["proves"] if whole(n)], [n for n in w["refutes"] if whole(n)]
        w["state"] = "proved" if yes else "refuted" if no else "undecided" if w["undecided"] else "open"
        w["settled_by"] = yes or no
        w["file"], w["line"] = (by_name.get(w["name"]) or {}).get("file"), (by_name.get(w["name"]) or {}).get("line")
        # what may now be used without the hypothesis; a refutation discharges only the negation
        w["dischargeable"] = w["assumes"] if yes else w["assumes_not"] if no else []
        w.pop("record", None)


def rests(rows, by_name, wanted, open_):
    """The open statements each declaration depends on, through statements and proofs, directly or not."""
    if not open_:
        return
    users = {}
    for r in rows:
        for n in r["refs"]["statement"] + r["refs"]["proof"]:
            users.setdefault(n, []).append(r["name"])
    for n in sorted(open_):
        seen, work = set(), [n]
        while work:
            for u in users.get(work.pop(), ()):
                if u not in seen and u not in wanted:
                    seen.add(u)
                    work.append(u)
        for u in seen:
            by_name[u].setdefault("rests_on_open", []).append(n)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--out", default=str(DEFAULT_OUT))
    s = sub.add_parser("show")
    s.add_argument("name")
    s.add_argument("--dir", default=str(DEFAULT_OUT))
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.out)
        return 0
    for line in (pathlib.Path(a.dir) / "facts.jsonl").open(encoding="utf-8"):
        r = json.loads(line)
        if r["name"] == a.name:
            print(json.dumps(r, indent=1, ensure_ascii=False))
            return 0
    print(f"no written declaration {a.name}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
