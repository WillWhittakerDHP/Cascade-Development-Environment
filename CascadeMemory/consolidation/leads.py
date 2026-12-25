#!/usr/bin/env python3
"""What an Architect or a Lexicographer might look at first, read off the corpus mechanically.

    leads.py build [--index DIR] [--facts DIR] [--dump DIR] [--out FILE]

Each row is one thing somebody could examine, with the declarations and files it concerns, so that the server can give
a specialist the few that touch its scope (gateway `leads.py`, which adds the sweep's own candidates: generalizations,
unused hypotheses, repeated constructions).  A row is a lead, never a finding, and says only what was computed:

  Architect
    family          one construction or statement under several names
    not_compiled    a file that does not compile, with its first error or what blocks it
    import          a local import none of the module's declarations refer to, or reach only through its other imports
    only_mathlib    a proved theorem whose statement names nothing of Cascade's: Mathlib may have it
  Lexicographer
    names           a family (as above) whose members' own names differ
    label           a module path or namespace carrying a commission label, or beginning with a role's name
    version         a name that calls itself old, new or a numbered version
    convention      a type named in lower case, a theorem named like a type, or a name outside `Cascade`
    dangling        a name in one of the corpus's namespaces that nothing declares, written in a file of it (a comment
                    or docstring)

`key` changes when what the row rests on changes, which is how a reader who has seen it is not told again.  Material
kept as history (`integrity.json` `historical_dirs`) is left out."""
import argparse
import collections
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import integrity  # noqa: E402
import tree  # noqa: E402

SCHEMA = "CASCADE-LEADS-1"
ROLES = {"architect": ("not_compiled", "family", "import", "only_mathlib"),
         "lexicographer": ("label", "names", "version", "dangling", "convention")}
TYPES = ("structure", "inductive")
VERSION = re.compile(r"(?:[a-z0-9](?:Old|New|V\d+)|_(?:old|new|v\d+))$")
DOTTED = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[\w'!?₀-₉]+)+")
# what an import can supply that no reference in a compiled term shows
UNSEEN = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:scoped\s+|local\s+)?(?:notation|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|"
                    r"elab_rules|declare_syntax_cat|attribute|initialize|register_\w+|simproc)\b|@\[[^\]]*(?:simp|ext|aesop|gcongr|norm)",
                    re.M)


def last(name):
    return name.rsplit(".", 1)[-1]


def generated(name):
    return "«" in name or "_aux_" in name or name.startswith("_private") or last(name).startswith(("inst", "tactic", "term", "command"))


def row(kind, names, files, text, rests, score=1.0):
    return {"kind": kind, "names": sorted(names), "files": sorted(files), "text": text, "score": round(score, 2),
            "key": tree.digest_obj([kind, sorted(names), rests])[:20]}


def families(index, historical):
    """Families with a member this corpus could still merge."""
    for path in sorted(pathlib.Path(index).glob("families.*.json")):
        for f in json.loads(path.read_text(encoding="utf-8")).values():
            live = [m for m in f["members"] if not historical(m["file"])]
            if f["standing"]["status"] == "foundation" or len({m["name"] for m in live}) < 2:
                continue
            names, files = {m["name"] for m in live}, {m["file"] for m in live}
            users = sum(m.get("users") or 0 for m in live)
            shown = sorted(names)[:4]
            score = len(names) + min(users, 50) / 10
            text = (f"{f['class'].replace('_', ' ')}: " + ", ".join(shown) + (f" and {len(names) - 4} more" if len(names) > 4 else "")
                    + f" ({users} uses)")
            yield row("family", names, files, text, f["digest"], score)
            if len({last(n) for n in names}) > 1:
                yield row("names", names, files, text, f["digest"], score)


def not_compiled(dump, historical):
    for u in tree.read_json(pathlib.Path(dump) / "INDEX.json")["units"].values():
        if u["state"] == "ok" or historical(u["file"]):
            continue
        why = ("blocked by " + ", ".join(u["blocked_by"])) if u.get("blocked_by") else \
            " ".join(str((u.get("first_error") or {}).get("text") or u.get("read_error") or u["state"]).split())[:200]
        yield row("not_compiled", [], [u["file"]], f"{u['file']} does not compile: {why}", why, 10)


def imports(dump, historical):
    """Local imports the compiled terms of a module do not need, unless what goes with the import declares syntax,
    attributes or anything else a term does not show."""
    dump = pathlib.Path(dump)
    units = {u: r for u, r in tree.read_json(dump / "INDEX.json")["units"].items() if r["tier"] == "research" and r.get("dump")}
    home, uses = {}, {}
    for u, r in units.items():
        used = set()
        with open(dump / r["dump"], encoding="utf-8") as f:
            for line in f:
                d = json.loads(line)
                home[d["name"]] = u
                used.update((d.get("type") or {}).get("c") or ())
                used.update((d.get("value") or {}).get("c") or ())
        uses[u] = used
    local = {u: [i for i in r.get("imports") or () if i in units] for u, r in units.items()}
    reach_memo = {}

    def reach(u):
        if u not in reach_memo:
            reach_memo[u] = {u}.union(*(reach(i) for i in local[u]))
        return reach_memo[u]
    text = {u: (tree.REPO / r["file"]).read_text(encoding="utf-8") for u, r in units.items()}
    unseen = {u: bool(UNSEEN.search(t)) for u, t in text.items()}
    for u, r in sorted(units.items()):
        if historical(r["file"]) or re.search(r"^#\w", text[u], re.M):     # a command may need what no term shows
            continue
        need = {home[n] for n in uses[u] if n in home} - {u}
        for i in local[u]:
            kept = set().union(set(), *(reach(j) for j in local[u] if j != i))
            if i in need or need - kept:
                continue
            lost = reach(i) - kept
            if any(unseen[x] for x in lost):
                continue
            mod = units[i]["module"]
            how = "reached through its other imports" if not lost else f"{len(lost)} module(s) it would no longer load"
            yield row("import", [], [r["file"]], f"{r['module']} imports {mod}, which none of its terms refer to ({how})",
                      [r["module"], mod], 1 + len(lost))


def from_facts(rows, historical, labels, cfg):
    by_module = collections.defaultdict(list)
    for r in rows:
        if r["tier"] != "research" or historical(r["file"]) or generated(r["name"]):
            continue
        name, kind = last(r["name"]), r["kind"]
        if kind == "theorem" and r.get("established") == "proved" and not r["refs"]["statement"] and r["size"][0] >= 12:
            by_module["only_mathlib", r["file"]].append(r)
        parts = r["name"].split(".")
        if any(VERSION.search(p) for p in parts):
            by_module["version", r["file"]].append(r)
        if parts[0] != "Cascade":
            by_module["convention", r["file"], "outside the namespace Cascade"].append(r)
        elif kind in TYPES and name[:1].islower():
            by_module["convention", r["file"], "types named in lower case"].append(r)
        elif kind == "theorem" and name[:1].isupper() and "_" not in name:
            by_module["convention", r["file"], "theorems named like types"].append(r)
    what = {"only_mathlib": "proved with no notion of Cascade's in the statement, so Mathlib may have it "
                            "(find_related_mathlib_results)",
            "version": "a name that says old, new or a version"}
    for (kind, file, *how), found in sorted(by_module.items()):
        names = [r["name"] for r in found]
        score = max(r["size"][0] for r in found) / 40 if kind == "only_mathlib" else len(names)
        yield row(kind, names, [file], f"{file}: {how[0] if how else what[kind]}: " + ", ".join(names[:3])
                  + (f" and {len(names) - 3} more" if len(names) > 3 else ""), [r["digests"]["statement"] for r in found], score)
    if labels is None:
        return
    files = sorted({r["file"] for r in rows if r["tier"] == "research"})
    decls = collections.defaultdict(list)
    for r in rows:
        if r["tier"] == "research":
            decls[r["file"]].append({"name": r["name"], "authored": True})
    mods, spaces, roles = integrity.label_findings(labels, files, {"corpus": {f: {"decls": d} for f, d in decls.items()}}, cfg)
    for x in mods + spaces:
        yield row("label", [], [x["file"]], f"{x.get('namespace') or x['file']} carries the commission label {x['label']}", x["component"], 10)
    for comp, at in roles.items():
        yield row("label", [], at, f"`{comp}`, in {len(at)} file(s), begins with a role's name", comp, 1)


def dangling(rows, dump, historical):
    """Names that comments of the corpus write in full in one of its namespaces, and that nothing declares."""
    dump = pathlib.Path(dump)
    have = {r["name"] for r in rows}
    for u in tree.read_json(dump / "INDEX.json")["units"].values():
        if u.get("dump"):
            with open(dump / u["dump"], encoding="utf-8") as f:
                have.update(json.loads(line)["name"] for line in f)
    spaces = {".".join(parts[:k]) for parts in (n.split(".") for n in have) for k in range(1, len(parts))}
    known = have | spaces | {r["module"] for r in rows}
    ends = collections.defaultdict(list)
    for n in known:
        ends[last(n)].append(n)
    seen = collections.defaultdict(dict)
    for file in sorted({r["file"] for r in rows if r["tier"] == "research" and not historical(r["file"])}):
        text = (tree.REPO / file).read_text(encoding="utf-8")
        for i, (line, code) in enumerate(zip(text.split("\n"), tree.clean(text).split("\n")), 1):
            for m in DOTTED.finditer(line):
                name = m.group().rstrip("'") if line[:m.start()].endswith("'") else m.group()   # quoted, as Lean's messages do
                space = name.rpartition(".")[0]
                if code[m.start():m.end()].strip() or space not in spaces or space in have or last(name) in ("lean", "md", "json"):
                    continue
                if name not in known and not any(n.endswith("." + name) for n in ends[last(name)]):
                    seen[name].setdefault(file, i)
    for name, at in sorted(seen.items()):
        first = next(iter(at.items()))
        yield row("dangling", [], at, f"{first[0]}:{first[1]} writes {name}, which nothing declares"
                  + (f" (and {len(at) - 1} more files)" if len(at) > 1 else ""), [name, sorted(at)], len(at))


def build(index, facts, dump):
    cfg = integrity.settings()
    historical = lambda f: integrity.historical(f, cfg)  # noqa: E731
    rows = [json.loads(line) for line in open(pathlib.Path(facts) / "facts.jsonl", encoding="utf-8")]
    files = sorted({r["file"] for r in rows if r["tier"] == "research"})
    labels, _, why = integrity.load_labels(tree.REPO, cfg, files, accept_stale=True)
    out = [*families(index, historical), *not_compiled(dump, historical), *imports(dump, historical),
           *from_facts(rows, historical, labels, cfg), *dangling(rows, dump, historical)]
    out.sort(key=lambda r: (r["kind"], -r["score"], r["text"]))
    return {"schema": SCHEMA, "roles": ROLES, "counts": dict(sorted(collections.Counter(r["kind"] for r in out).items())),
            **({"labels_not_read": why} if labels is None else {}), "leads": out}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    b = ap.add_subparsers(dest="cmd", required=True).add_parser("build")
    b.add_argument("--index", default=tree.INDEX)
    b.add_argument("--facts", default=tree.DATA / "facts")
    b.add_argument("--dump", default=tree.DATA / "dump")
    b.add_argument("--out", default=tree.DATA / "leads" / "leads.json")
    a = ap.parse_args(argv)
    doc = build(a.index, a.facts, a.dump)
    pathlib.Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    tree.write_json(pathlib.Path(a.out), doc)
    print(json.dumps(doc["counts"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
