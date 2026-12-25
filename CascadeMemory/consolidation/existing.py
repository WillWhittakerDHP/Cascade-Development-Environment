#!/usr/bin/env python3
"""What already exists: declarations equal or proved equivalent to one you name or are writing, the family each
belongs to and where it stands, and the coverage of the search.  Read-only: nothing here changes a file.

    existing.py name DECLARATION [--callers]   every declaration of that name: its copies (equal canonical
                                               digest), the families it belongs to with their standing,
                                               survivor and callers
    existing.py file PATH.lean [...] [--all] [--summary]
                                               elaborate those files (and the files they import from the
                                               workspace), and report every declaration of theirs that the
                                               indexed population already holds; --summary gives the totals
                                               and one line per declaration instead of the full rows
    existing.py family ID                      one family in full (an id, or the start of one)
    existing.py residuals [--class C] [--standing S] [--limit N] [--offset N]
                                               the families the finder still reports, by class and standing
    existing.py coverage                       what the index covers and leaves out, and its provenance
    existing.py organization [PREFIX] [--depth N] [--name DECL] [--limit N]
                                               the prospective organization of all of Cascade: every indexed
                                               module and declaration under its planned final name (the corpus
                                               under `Cascade.` from its module root `CascadeMemory`, the
                                               foundation under its σ plan `foundation-plan.json`), as areas to
                                               depth N, or the modules under PREFIX, or one declaration's planned
                                               final name and module

Run it with the Lab's `python_script` in any research workspace (script
`CascadeMemory/consolidation/existing.py`, the words above as `args`).  `name`, `family`, `residuals` and
`coverage` read the stored index only (no Lean, about a second).  `file` compiles only the named files and their
local imports and looks their digests up in the index; it never rebuilds the population.  The index is generated
by `index.py build` and pinned to a tree revision and a foundation build: every answer says which.

The Lab shows the END of what a script prints.  A long `file` answer therefore repeats its totals, the indexed
revision and the pointer below in a last block, `totals`; `file --summary` is short enough to arrive whole.

What an answer means.  `copies` are declarations with the same canonical digest: the same construction or
statement once Cascade constants are named by what they are rather than by what they are called.  A family adds
what a compiled theorem relates (a proved equivalence, an alias) and lower-ranked leads (a loose copy, a
relabelled type, the same thing once Cascade's abbreviations are written out, converse or nested hypotheses: `special_case` is where an existing more general statement
shows).  A lead is something to read.  An empty answer says only what this index holds.  For statements of the
adopted build, `search_theorems(match="related")` gives generalizations and specializations by instantiation.

Changing mathematics is a different operation with its own tools and authority (`migrate.py plan | run | verify`,
`tree.py build`); nothing above starts it.

After a change.  When you have changed a definition, a file or a module of the tree, run
`consolidate.py plan TARGET` (same directory; python_script args `["plan", "<file, module or declaration>"]`).
It is read-only: it builds what the change touches, compares it, and says what stands, what would merge and
what `apply` would do.  .claude/specialists/EXISTING_MATHEMATICS.md introduces it.  The `file` answer, and a `name`
answer with a family that is not consolidated, carry this pointer as `after_a_change`.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import shutil
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import index as IX  # noqa: E402
import tree  # noqa: E402

PRIVATE = IX.PRIVATE
OUTSIDE = ("foundation",)                       # standings no change to the corpus consolidates
ROUTINE = ".claude/specialists/EXISTING_MATHEMATICS.md#changing-mathematics-is-separate"


def after_a_change(target):
    """The one pointer from a read-only answer to the routine that acts on a change."""
    return f"consolidate.py plan {target} — read-only: what stands, what would merge, what `apply` would do; {ROUTINE}"


LEAD_CLASSES = ("definitional_copy_loose", "relabelled_type", "same_after_unfolding", "converse_implications", "half_of_iff",
                "duplicate_statement_swapped", "duplicate_statement_loose", "duplicate_statement_reordered",
                "special_case")


def unfolded_digest(row):
    return row[7] if len(row) > 7 else row[4]


class Index:
    """The stored index, loaded on demand."""

    def __init__(self, path=None):
        self.path = pathlib.Path(path).resolve() if path else tree.INDEX
        self.meta = IX.load_meta(self.path)
        self._decls = self._fams = self._by_digest = self._by_loose = self._by_unfolded = self._fam_of = None
        self.units = IX.read_json(self.path / "units.json")["units"]

    def _files(self, prefix):
        return [self.path / n for n in sorted(self.meta["files"]) if n.startswith(prefix + ".")]

    @property
    def decls(self):
        if self._decls is None:
            self._decls = {}
            for p in self._files("declarations"):
                self._decls.update(json.loads(p.read_text(encoding="utf-8")))
        return self._decls

    @property
    def families(self):
        if self._fams is None:
            self._fams = {}
            for p in self._files("families"):
                self._fams.update(json.loads(p.read_text(encoding="utf-8")))
            self._fam_of = {}
            for f in self._fams.values():
                for m in f["members"]:
                    self._fam_of.setdefault((m["name"], m["file"]), []).append(f["id"])
        return self._fams

    def families_of(self, name, file):
        self.families
        return self._fam_of.get((name, file), [])

    def by_digest(self, digest, loose=False):
        if self._by_digest is None:
            self._by_digest, self._by_loose = {}, {}
            for name, rows in self.decls.items():
                for row in rows:
                    if row[6]:
                        self._by_digest.setdefault(row[4], []).append((name, row))
                        if row[5]:
                            self._by_loose.setdefault(row[5], []).append((name, row))
        return (self._by_loose if loose else self._by_digest).get(digest, [])

    def by_unfolded(self, digest):
        """Written declarations by their digest with Cascade's abbreviations written out (a lead, never an identity)."""
        if self._by_unfolded is None:
            self._by_unfolded = {}
            for name, rows in self.decls.items():
                for row in rows:
                    if row[6]:
                        self._by_unfolded.setdefault(unfolded_digest(row), []).append((name, row))
        return self._by_unfolded.get(digest, [])

    def where(self, name, row):
        unit = self.units[row[0]]
        return {"name": PRIVATE.sub("", name), "kind": row[1], "tier": unit["tier"], "file": unit["file"],
                "lines": [row[2], row[3]] if row[2] is not None else None, "digest": row[4]}

    def header(self):
        s, lo = self.meta["source"], self.meta["left_out"]
        h = {"tree": s["tree_root"], "revision": s["revision"], "foundation": s["foundation"],
             "generated_at": self.meta["generated_at"]}
        if lo.get("applied") and lo.get("units"):
            h["not_indexed"] = (f"{lo['units']} units ({lo['written_declarations']} written declarations) that reached "
                                "the tree only from unpublished Lab workspaces are left out: a copy held only there "
                                "is not reported")
        if self.meta.get("not_compiled"):
            h["not_compiled"] = self.meta["not_compiled"]
        if not (tree.REPO / s["tree_root"]).is_dir():
            h["tree_not_in_this_checkout"] = ("the indexed tree is a candidate this checkout does not hold: read its "
                                              "files in a workspace made from the revision above "
                                              "(workspace_create with base set to that commit)")
        return h

    def stale(self):
        """Reasons the stored digests cannot be compared with ones computed here."""
        _, bad = IX.problems(self.path, index_only=True)
        return bad


def brief_family(f, callers=False):
    out = {"id": f["id"], "class": f["class"], "rank": "lead" if f.get("rank") == "lead" else "family",
           "standing": f["standing"],
           "survivor": ({k: f["survivor"][k] for k in ("name", "file", "rule")} if f.get("survivor") else None),
           "scope": f.get("scope"),
           "members": [{k: m.get(k) for k in ("name", "tier", "file", "lines", "kind", "users", "user_files")
                        if m.get(k) is not None} | ({"callers": m.get("callers", {})} if callers else {})
                       for m in f["members"]]}
    if f.get("members_not_shown"):
        out["members_not_shown"] = f["members_not_shown"]
    ev = f.get("evidence")
    if isinstance(ev, dict):
        out["evidence"] = ev.get("kind") or ev
    elif ev:
        out["evidence"] = ev
    return {k: v for k, v in out.items() if v is not None}


def answer_for(ix, name, row, callers=False):
    """One indexed declaration: where it is, its copies, its families."""
    here = ix.where(name, row)
    copies = [ix.where(n, r) for n, r in ix.by_digest(row[4]) if (n, r[0]) != (name, row[0])]
    loose = [ix.where(n, r) for n, r in ix.by_digest(row[5], loose=True)
             if r[4] != row[4]] if row[5] else []
    fams = [brief_family(ix.families[i], callers) for i in ix.families_of(name, here["file"])]
    out = dict(here, copies=copies, families=fams)
    if loose:
        out["loose_copies"] = loose
    return out


def reuse_hint(families):
    if any(f.get("rank") != "lead" and f["standing"]["status"] not in OUTSIDE
           and any(m.get("tier") == "research" for m in f["members"]) for f in families):
        return {"reuse": REUSE}
    return {}


REUSE = ("Check consumers with existing(name=…, callers=true). Consider reusing an equivalent construction "
         "or plan a merge within its proved scope with migrate(action='consolidate', targets=[…]).")


def cmd_name(a, ix):
    want = a.declaration
    rows = [(want, r) for r in ix.decls.get(want, [])]
    how = "exact"
    if not rows:
        suffix = "." + want
        rows = [(n, r) for n, rs in ix.decls.items() if PRIVATE.sub("", n) == want or n.endswith(suffix) for r in rs]
        how = "by last components (no declaration has exactly this name)"
    written = [(n, r) for n, r in rows if r[6]] or rows
    out = {"index": ix.header(), "asked": want, "matched": how if rows else "none",
           "declarations": [answer_for(ix, n, r, a.callers) for n, r in written[:a.limit]]}
    # a family with a member in the tree: the routine says what would merge there
    standing = [d["file"] if d["tier"] == "research" else m["file"] for d in out["declarations"] for f in d["families"]
                 if f["rank"] == "family" and f["standing"].get("status") not in OUTSIDE
                 for m in f["members"] if d["tier"] == "research" or m.get("tier") == "research"]
    if standing:
        out["after_a_change"] = after_a_change(standing[0])
        out["reuse"] = REUSE
    if len(written) > a.limit:
        out["more"] = len(written) - a.limit
    if not rows:
        out["note"] = ("not in the index: a name of Mathlib or Lean, a declaration of a unit that did not compile, or "
                       "Lean written after the indexed revision. `existing.py file PATH` reads a file directly.")
        out["not_searched"] = {
            "files_that_do_not_compile": ix.meta.get("not_compiled", []),
            "unpublished_units_left_out": ix.meta["left_out"].get("units", 0),
            "later_than": ix.meta["source"]["revision"],
            "meaning": "this name was not found in what is indexed; that says nothing about whether the mathematics "
                       "exists under another name or in what is listed here"}
    print(json.dumps(out, indent=1, ensure_ascii=False))
    return 0


def cmd_family(a, ix):
    hits = [f for i, f in ix.families.items() if i == a.id] or [f for i, f in ix.families.items() if i.startswith(a.id)]
    if len(hits) != 1:
        print(json.dumps({"index": ix.header(), "asked": a.id, "found": len(hits),
                          "ids": [f["id"] for f in hits[:20]]}, indent=1))
        return 4
    print(json.dumps({"index": ix.header(), "family": hits[0], **reuse_hint(hits)}, indent=1, ensure_ascii=False))
    return 0


def cmd_residuals(a, ix):
    fams = list(ix.families.values())
    table = ix.meta["counts"]["families_by_class_and_standing"]
    pick = [f for f in fams if (not a.cls or f["class"] == a.cls)
            and (not a.standing or f["standing"]["status"] == a.standing)]
    pick.sort(key=lambda f: (f["class"], f["id"]))
    page = pick[a.offset:a.offset + a.limit]
    print(json.dumps({"index": ix.header(), "by_class_and_standing": table, "selected": len(pick), "offset": a.offset, **reuse_hint(page),
                      "families": [brief_family(f) for f in page],
                      "next_offset": a.offset + a.limit if a.offset + a.limit < len(pick) else None},
                     indent=1, ensure_ascii=False))
    return 0


def cmd_coverage(a, ix):
    m = ix.meta
    print(json.dumps({"index": ix.header(), "source": m["source"], "counts": m["counts"], "left_out": m["left_out"],
                      "limits": m["limits"],
                      "report": str((ix.path / "REPORT.md").relative_to(tree.REPO)) if ix.path.is_relative_to(tree.REPO)
                      else str(ix.path / "REPORT.md"),
                      "index_problems": ix.stale()}, indent=1, ensure_ascii=False))
    return 0


# -- a file being written

def closure(paths):
    """The named files and every workspace file they import, each under the module name it is imported by (the
    research runner's rule: the name as a path from the importing file's directory, then from each parent).
    Returns [(module name, repository-relative path)] in dependency order and the entry modules."""
    repo = tree.REPO
    available = None
    order, seen, active, entries = [], {}, set(), []

    def local(rel, name):
        nonlocal available
        parts = tree.name_parts(name)
        if not parts or parts[0] in ("Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq", "Lake"):
            return None
        target = pathlib.PurePosixPath(*parts[:-1], parts[-1] + ".lean")
        directory = pathlib.PurePosixPath(rel).parent
        for base in [directory, *directory.parents]:
            cand = (base / target).as_posix()
            if (repo / cand).is_file():
                return cand
        return None

    def visit(rel, name):
        if name in seen:
            if seen[name] != rel:
                raise SystemExit(f"two files would be the module {name}: {seen[name]} and {rel}")
            return
        if name in active:
            raise SystemExit(f"import cycle at {name}")
        active.add(name)
        text = (repo / rel).read_text(encoding="utf-8")
        for _, _, dep in tree.import_spans(text):
            path = local(rel, dep)
            if path:
                visit(path, dep)
        active.discard(name)
        seen[name] = rel
        order.append((name, rel))

    for p in paths:
        rel = pathlib.Path(p)
        rel = rel.resolve().relative_to(repo) if rel.is_absolute() else rel
        rel = rel.as_posix()
        if not (repo / rel).is_file() or not rel.endswith(".lean"):
            raise SystemExit(f"no Lean file at {rel} in this workspace")
        name = tree.module_of(pathlib.PurePosixPath(rel).name)
        visit(rel, name)
        entries.append(name)
    return order, entries


def look_up(ix, units, env, exe, tool_key, foundation, dump, show_all=False):
    """The lookup of `file`.  `units` are compiled modules as `finder.read_units` takes them (id, tier, modpath,
    module, olean, file, state), each with `entry` true when its declarations are the ones asked about; the others
    are what those import.  They are read into `dump`, the canonical digests of the entry units' declarations are
    computed with every other Cascade constant at its indexed digest, and each is looked for in the index.
    Returns (one row per declaration the index already holds, or per declaration with `show_all`; how many
    declarations were read; how many had no match).  `consolidate.py plan` calls this on the files of its build."""
    import families
    import finder
    finder.read_units(units, env, exe, tool_key,
                      {"lean": foundation["lean"], "foundation": foundation["build_id"],
                       "foundation_kind": foundation["kind"], "build": None, "maintained_sources": None},
                      dump=dump, jobs=1, say=lambda m: None)
    an = families.Analysis(dump)
    pop, D = an.pop, an.pop.decls
    adopted = {n: rows[0] for n, rows in ix.decls.items() if ix.units[rows[0][0]]["tier"] == "foundation"}

    def indexed(base, digest_of):
        """Digests of the inquiry's units, with every other Cascade constant at its indexed digest."""
        class Indexed(base):
            def const(self, name, unit, place=None):
                if self.pop.resolve(name, unit) is None:
                    return digest_of(adopted[name]) if name in adopted else "n:" + name
                return super().const(name, unit, place)
        return Indexed(pop, lambda tier: True, an.order, an.edges)

    canon = indexed(families.Canon, lambda row: row[4])
    written_out = indexed(families.Unfolded, unfolded_digest)
    entry_units = {pop.unit_no[u["id"]] for u in units if u["entry"]}
    found, quiet = [], 0
    for d in D:
        if d["unit"] not in entry_units or not an.top(d):
            continue
        dig = canon.dig[d["i"]]
        exact = [ix.where(n, r) for n, r in ix.by_digest(dig)]
        loose = []
        if not exact and d["kind"] in IX.DEF_KINDS:
            loose = [ix.where(n, r) for n, r in ix.by_digest(canon.loose(d), loose=True)]
        # a lead: the same once Cascade's abbreviations are written out, where nothing nearer was found
        unfolded = [] if exact or loose else [ix.where(n, r) for n, r in ix.by_unfolded(written_out.dig[d["i"]])]
        if not exact and not loose and not unfolded and not show_all:
            quiet += 1
            continue
        r = d.get("range")
        row = {"name": PRIVATE.sub("", d["name"]), "kind": d["kind"], "file": pop.file[d["unit"]],
               "lines": [r[0], r[1]] if r else None, "digest": dig, "already_exists_as": exact}
        if loose:
            row["loose_copies"] = loose
        if unfolded:
            row["same_after_unfolding"] = unfolded
        fams = {}
        for n, r in ix.by_digest(dig):
            for i in ix.families_of(n, ix.units[r[0]]["file"]):
                fams[i] = brief_family(ix.families[i])
        if fams:
            row["families_of_those"] = list(fams.values())
        if an.sorry[d["i"]]:
            row["sorry"] = True
        found.append(row)
    read = sum(1 for d in D if d["unit"] in entry_units and an.top(d))
    return found, read, quiet


def cmd_file(a, ix):
    import subprocess
    import time
    import finder
    bad = ix.stale()
    if bad and not a.allow_mismatch:
        print(json.dumps({"index": ix.header(), "refused": "digests computed here could not be compared with the index",
                          "problems": bad, "what_to_do": "use a workspace on the index's foundation build and tools, "
                          "or refresh the index (README.md); `name` and `family` still read it"}, indent=1))
        return 3
    env, paths, foundation, project = finder.lean_setup(expect_build=a.expect_build)
    t0 = time.time()
    order, entries = closure(a.paths)
    exe, tool_key = finder.build_tool(env, foundation)
    t_tool = time.time() - t0
    work = tree.DATA / "inquiry"
    work.mkdir(parents=True, exist_ok=True)
    stage = pathlib.Path(tempfile.mkdtemp(prefix="run-", dir=work))
    try:
        env["LEAN_PATH"] = os.pathsep.join([str(stage / "olean"), *paths])
        units, failed = [], None
        for name, rel in order:
            mod = pathlib.PurePosixPath(*tree.name_parts(name)).as_posix()
            src = stage / "src" / (mod + ".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text((tree.REPO / rel).read_text(encoding="utf-8"), encoding="utf-8")
            olean = stage / "olean" / (mod + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", "--json", f"--root={stage / 'src'}", "-o", str(olean), str(src)],
                               env=env, capture_output=True, text=True, cwd=project)
            errors = []
            for line in (p.stdout + p.stderr).splitlines():
                try:
                    msg = json.loads(line)
                except ValueError:
                    continue
                if isinstance(msg, dict) and msg.get("severity") == "error":
                    errors.append({"line": (msg.get("pos") or {}).get("line"), "text": str(msg.get("data", ""))[:400]})
            if p.returncode or errors or not olean.is_file():
                failed = {"file": rel, "module": name, "errors": errors[:5] or [{"text": (p.stderr or p.stdout)[-600:]}]}
                break
            units.append({"id": "inquiry:" + mod, "tier": "research", "modpath": mod, "module": name,
                          "olean": str(olean), "file": rel, "state": "ok", "entry": name in entries})
        if failed:
            print(json.dumps({"index": ix.header(), "refused": "a file does not elaborate, so it has no declarations "
                              "to compare (check it with lean_check first)", "failed": failed}, indent=1, ensure_ascii=False))
            return 2
        t_compile = time.time() - t0 - t_tool
        found, read, quiet = look_up(ix, units, env, exe, tool_key, foundation, stage / "dump", a.all)
        files = [rel for name, rel in order if name in entries]
        totals = {"files": files, "declarations_read": read,
                  "with_an_existing_copy": sum(1 for r in found if r["already_exists_as"]),
                  "with_a_loose_copy_only": sum(1 for r in found if not r["already_exists_as"] and r.get("loose_copies")),
                  "same_after_unfolding_only": sum(1 for r in found if r.get("same_after_unfolding")),
                  "without_a_match": quiet if not a.all else sum(1 for r in found if not r["already_exists_as"]
                                                                 and not r.get("loose_copies")
                                                                 and not r.get("same_after_unfolding"))}
        if a.summary:               # one line per declaration: what it is a copy of, and where
            def line(r):
                copies = r["already_exists_as"] or r.get("loose_copies") or r.get("same_after_unfolding") or []
                return (f"{r['name']} ({r['file']}:{(r['lines'] or ['?'])[0]}): "
                        + ("same digest as " if r["already_exists_as"] else "loose copy of " if r.get("loose_copies")
                           else "with abbreviations written out, the same as " if copies else "")
                        + ", ".join(f"{c['name']} in {c['file']}" for c in copies[:2])
                        + (f" and {len(copies) - 2} more" if len(copies) > 2 else "")
                        + ("" if copies else "no match"))
            declarations = [line(r) for r in found[:a.limit]]
            if len(found) > a.limit:
                declarations.append(f"... and {len(found) - a.limit} more (--limit N, or without --summary for all)")
        else:
            declarations = found
        # The Lab returns the end of the output: the totals and the index are said again after the long list.
        print(json.dumps({"index": ix.header(), **totals,
                          "also_elaborated": [rel for name, rel in order if name not in entries],
                          "declarations": declarations,
                          "seconds": {"reader_tool": round(t_tool, 1), "elaboration": round(t_compile, 1),
                                      "total": round(time.time() - t0, 1)},
                          "index_problems_ignored": bad or None,
                          "note": "a match is equality of canonical digests against the indexed revision; a "
                                  "declaration without one may still be equivalent to an existing one (ask by "
                                  "name for the families of what it uses, or search_theorems match=\"related\")",
                          "totals": dict(totals, index={k: ix.header().get(k) for k in ("tree", "revision", "foundation")}),
                          **({"reuse": REUSE} if totals["with_an_existing_copy"] or totals["same_after_unfolding_only"] else {}),
                          "after_a_change": after_a_change(files[0])},
                         indent=1, ensure_ascii=False))
        return 0
    finally:
        shutil.rmtree(stage, ignore_errors=True)


def cmd_compiled(a, ix):
    """What a finished check asks (CascadeServer/sandbox/elab.py): the same lookup over modules that are compiled
    already, reduced to the declarations that are new or changed and that the index knows in another form.  The dump
    tool comes with the edition, so nothing is compiled here."""
    import finder
    bad = ix.stale()
    if bad:
        print(json.dumps({"refused": "; ".join(bad)}))
        return 3
    env, paths, foundation, _ = finder.lean_setup(expect_build=os.environ.get("CASCADE_BUILD_ID"))
    exe = pathlib.Path(a.tool)
    stage = pathlib.Path(a.stage).resolve()
    env["LEAN_PATH"] = os.pathsep.join([str(stage), *paths])
    units = []
    for m in a.module:
        name, _, file = m.partition("=")
        mod = pathlib.PurePosixPath(*tree.name_parts(name)).as_posix()
        units.append({"id": "inquiry:" + mod, "tier": "research", "modpath": mod, "module": name, "file": file,
                      "olean": str(stage / (mod + ".olean")), "state": "ok", "entry": name in a.entry})
    with tempfile.TemporaryDirectory(prefix="leads-") as tmp:
        found, read, _ = look_up(ix, units, env, exe, exe.parent.name, foundation, pathlib.Path(tmp) / "dump", True)
    rows, changed = [], []
    for r in found:
        if any(c["name"] == r["name"] for c in r["already_exists_as"]):
            continue                                        # it stands in the corpus exactly like this
        changed.append(r["name"])
        copies = r["already_exists_as"]
        loose = [c for c in r.get("loose_copies") or [] if c["name"] != r["name"]]
        unfolded = [c for c in r.get("same_after_unfolding") or [] if c["name"] != r["name"]]
        if copies or loose or unfolded:
            rows.append({"name": r["name"], "kind": r["kind"], "file": r["file"], "line": (r["lines"] or [None])[0],
                         "digest": r["digest"], "same": [[c["name"], c["file"]] for c in copies],
                         "nearly": [[c["name"], c["file"]] for c in loose],
                         "unfolded": [[c["name"], c["file"]] for c in unfolded]})
    print(json.dumps({"revision": ix.header()["revision"], "read": read, "changed": changed, "rows": rows}, ensure_ascii=False))
    return 0


FOUNDATION_PLAN = HERE / "foundation-plan.json"
CORPUS_ROOT, FINAL_ROOT = "CascadeMemory", "Cascade"


def unit_module(unit):
    """The module a unit names: the foundation's from its id, the corpus's from its file (module root `.`)."""
    uid = unit["id"].split(":", 1)[1]
    if unit["tier"] == "foundation":
        return uid.replace("/", ".")
    f = unit["file"]
    return f[:-5].replace("/", ".") if f.endswith(".lean") else uid.replace("/", ".")


def planned(ix, plan_path=FOUNDATION_PLAN):
    """Every indexed declaration with its planned final name and module.  The foundation follows its σ plan through
    relocate's own expansion (the one `plan-check` certifies); the corpus already carries final declaration names
    and takes `Cascade` for its temporary module root."""
    import relocate as RL
    plan = json.loads(pathlib.Path(plan_path).read_text(encoding="utf-8"))
    rows, corpus = [], []
    for name, entries in ix.decls.items():
        for row in entries:
            unit = ix.units[row[0]]
            r = {"name": name, "module": unit_module(unit), "kind": row[1], "own": "authored", "parent": None,
                 "private": name.startswith("_private."), "td": None, "vd": None, "tc": [], "tier": unit["tier"],
                 "unit": unit["id"], "file": unit["file"], "written": bool(row[6])}
            (rows if unit["tier"] == "foundation" else corpus).append(r)
    ex = RL.Expansion(rows, RL.plan_map(plan))
    out = []
    for r in rows:
        out.append(dict(r, final=ex.new.get(r["name"], r["name"]), final_module=ex.module(r["module"]),
                        planned=True))
    for r in corpus:
        m = r["module"]
        fm = FINAL_ROOT + m[len(CORPUS_ROOT):] if m == CORPUS_ROOT or m.startswith(CORPUS_ROOT + ".") else m
        out.append(dict(r, final=r["name"], final_module=fm, planned=False))
    return plan, out


def cmd_organization(a, ix):
    plan, rows = planned(ix)
    head = {"index": ix.header(), "plan": {"file": "CascadeMemory/consolidation/foundation-plan.json",
                                           "schema": plan.get("schema"), "foundation": plan.get("foundation")},
            "reading": "final names: the corpus's are its own (module root CascadeMemory -> Cascade); the "
                       "foundation's are planned by foundation-plan.json and not yet enacted (a plan, checked "
                       "against 1.0.1 by relocate.py plan-check, that changes nothing in the foundation)"}
    PRIV = PRIVATE
    if a.name:
        want = a.name
        hits = [r for r in rows if r["name"] == want or r["final"] == want or PRIV.sub("", r["name"]) == want]
        print(json.dumps(dict(head, declaration=[
            {"name": PRIV.sub("", r["name"]), "final": PRIV.sub("", r["final"]), "module": r["module"],
             "final_module": r["final_module"], "tier": r["tier"], "kind": r["kind"],
             "status": "planned (foundation σ plan)" if r["planned"] else "current (corpus)"} for r in hits]
            or f"{want}: not in the index"), indent=1, ensure_ascii=False))
        return 0 if hits else 1
    written = [r for r in rows if r["written"]]
    if a.prefix:
        pre = a.prefix.rstrip(".")
        mods = {}
        for r in written:
            fm = r["final_module"]
            if fm == pre or fm.startswith(pre + "."):
                m = mods.setdefault(fm, {"final_module": fm, "now": set(), "tier": set(), "declarations": 0,
                                         "namespaces": collections.Counter()})
                m["now"].add(r["module"]); m["tier"].add(r["tier"]); m["declarations"] += 1
                m["namespaces"][".".join(PRIV.sub("", r["final"]).split(".")[:-1]) or "(root)"] += 1
        listed = [{"final_module": m["final_module"], "now": sorted(m["now"]), "tier": sorted(m["tier"]),
                   "declarations": m["declarations"],
                   "namespaces": [f"{k} ({v})" for k, v in m["namespaces"].most_common(4)]}
                  for m in sorted(mods.values(), key=lambda m: m["final_module"])]
        more = len(listed) - a.limit
        print(json.dumps(dict(head, prefix=pre, modules=listed[:a.limit],
                              more=f"{more} more modules (--limit N)" if more > 0 else None,
                              totals={"modules": len(listed), "declarations": sum(m["declarations"] for m in listed)}),
                         indent=1, ensure_ascii=False))
        return 0
    areas = {}
    for r in written:
        parts = r["final_module"].split(".")
        key = ".".join(parts[:a.depth])
        ar = areas.setdefault(key, {"area": key, "modules": set(), "declarations": 0,
                                    "by_tier": collections.Counter()})
        ar["modules"].add(r["final_module"]); ar["declarations"] += 1; ar["by_tier"][r["tier"]] += 1
    listed = [{"area": v["area"], "modules": len(v["modules"]), "declarations": v["declarations"],
               "by_tier": dict(v["by_tier"])} for v in sorted(areas.values(), key=lambda v: v["area"])]
    print(json.dumps(dict(head, depth=a.depth, areas=listed,
                          totals={"areas": len(listed), "modules": len({r["final_module"] for r in written}),
                                  "declarations": len(written),
                                  "planned_renames": sum(1 for r in written if r["planned"] and r["final"] != r["name"]),
                                  "planned_module_moves": len({r["module"] for r in written
                                                               if r["planned"] and r["final_module"] != r["module"]})},
                          next="existing.py organization PREFIX (the modules of one area) or --name DECL"),
                     indent=1, ensure_ascii=False))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--index", help="the index directory (default: the one in this checkout)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("name"); p.add_argument("declaration"); p.add_argument("--callers", action="store_true")
    p.add_argument("--limit", type=int, default=10)
    p = sub.add_parser("file"); p.add_argument("paths", nargs="+"); p.add_argument("--all", action="store_true")
    p.add_argument("--summary", action="store_true", help="the totals and one line per declaration (the Lab shows the "
                                                          "end of an answer; this one is short enough to arrive whole)")
    p.add_argument("--limit", type=int, default=40, help="with --summary: how many declarations to list (default 40)")
    p.add_argument("--expect-build"); p.add_argument("--allow-mismatch", action="store_true",
                                                     help="compare even though the index was built on another "
                                                          "foundation build or by other tool versions")
    p = sub.add_parser("compiled"); p.add_argument("stage"); p.add_argument("--module", action="append", default=[])
    p.add_argument("--entry", action="append", default=[]); p.add_argument("--tool", required=True)
    p = sub.add_parser("family"); p.add_argument("id")
    p = sub.add_parser("residuals"); p.add_argument("--class", dest="cls"); p.add_argument("--standing")
    p.add_argument("--limit", type=int, default=20); p.add_argument("--offset", type=int, default=0)
    sub.add_parser("coverage")
    p = sub.add_parser("organization"); p.add_argument("prefix", nargs="?")
    p.add_argument("--depth", type=int, default=2); p.add_argument("--name"); p.add_argument("--limit", type=int, default=60)
    a = ap.parse_args(argv)
    ix = Index(a.index)
    return {"name": cmd_name, "file": cmd_file, "compiled": cmd_compiled, "family": cmd_family, "residuals": cmd_residuals,
            "coverage": cmd_coverage, "organization": cmd_organization}[a.cmd](a, ix)


if __name__ == "__main__":
    sys.exit(main())
