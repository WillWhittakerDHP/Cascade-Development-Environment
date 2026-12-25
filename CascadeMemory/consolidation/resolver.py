#!/usr/bin/env python3
"""The shared resolver: which declaration of the corpus a citation names now.

    resolver.py build [--facts DIR] [--out FILE]    the generated table, from the facts
    resolver.py ask NAME [--digest D] [--table FILE]

A citation is a declaration's name, and where it was recorded also the digest of its statement and of its definition
closure. The closure digest holds no names, so a citation is followed by it alone; the statement digest names the
constants a statement uses, so it says only whether the declaration of the cited name is still what was cited. The
answer comes from the corpus as it is:

    identity      the one declaration that has the cited closure digest, under the cited name or another; where none
                  has it, the declaration of the cited name
    unresolved    everything else, with the reason: several have the closure digest and none of them the cited name

That a single declaration has the digest does not show that it is the cited one: another with the same content may have
stood beside it. The check before a change joins main (assess.py) refuses the change that would leave only that other.

`statement` says whether the declaration found is what was cited (`same`, `changed`, `unknown`). A review, examination
or conclusion stands at the digest it examined: `identity` with `changed` never carries it over.

`same(a, b)` is the question exposure and eligibility ask: True or False when both are settled, None when either is
not. A name whose cited digest is not its present one may have been given to other mathematics, so it never settles
that two citations differ. A caller that protects independence treats None as True.

The table is generated and belongs to a corpus edition. `Resolver` reads it with the standard library alone: the bank
runs a copy of this file.
"""
import argparse
import json
import pathlib
import re
import sys

SCHEMA = "CASCADE-RESOLVER-2"
HERE = pathlib.Path(__file__).resolve().parent


class Resolver:
    """The table, read once. `table`: a path or the parsed document."""

    def __init__(self, table):
        doc = table if isinstance(table, dict) else json.loads(pathlib.Path(table).read_text(encoding="utf-8"))
        if doc.get("schema") != SCHEMA:
            raise ValueError(f"not a resolver table ({doc.get('schema')})")
        self.present, self.having = doc["present"], {}       # `having`: closure digest -> the names that have it
        for name, rows in self.present.items():
            for r in rows:
                if r[3]:
                    self.having.setdefault(r[3], set()).add(name)

    def _here(self, name, given):
        """The present declaration(s) of a name, and how the cited digests compare. The same closure is the same
        mathematics whatever its constants are called; with no closure cited, the statement has to be as it was."""
        rows = self.present[name]
        out = {"name": name}
        if len(rows) == 1:
            module, file, statement, closure, gloss = rows[0]
            out.update(module=module, file=file, digests={"statement": statement, "closure": closure, "gloss": gloss})
        else:
            out["modules"] = [r[0] for r in rows]
        known = any(r[2] or r[3] for r in rows)
        same = any(r[3] in given or given <= {r[2]} for r in rows)
        out["statement"] = "unknown" if not given or not known else "same" if same else "changed"
        return out

    def resolve(self, name, digests=None):
        """What the cited declaration is now. `digests`: its statement and closure digests as cited, those there are."""
        given = {d for d in ([digests] if isinstance(digests, str) else digests or ()) if d}
        asked = {"name": name}
        if not isinstance(name, str) or not name or re.search(r"[\s*{},]", name):
            return {"asked": asked, "status": "unresolved", "why": "a list or a pattern names no one declaration"}
        having = sorted({n for d in given for n in self.having.get(d, ())})
        if name in having or name in self.present and not having:
            return {"asked": asked, "status": "identity", "now": self._here(name, given)}
        if len(having) == 1:
            return {"asked": asked, "status": "identity", "now": self._here(having[0], given), "by": "the cited closure digest"}
        if having:
            return {"asked": asked, "status": "unresolved", "candidates": having[:12],
                    "why": "several declarations have the cited closure digest, and none of them this name"}
        return {"asked": asked, "status": "unresolved", "why": "no declaration of the served corpus has this name"
                + (" or a cited closure digest" if given else "")}

    def known(self, name, digests=None):
        """ValueError where the citation names no declaration of the corpus."""
        got = self.resolve(name, digests)
        if got["status"] != "identity":
            raise ValueError(got["why"])

    def cite(self, name):
        """`Name@statement digest`: how a store keeps a citation so that it stays readable through later changes.
        ValueError where the name is not one declaration of the served corpus."""
        got = self.resolve(name)
        digest = ((got.get("now") or {}).get("digests") or {}).get("statement")
        if not digest:
            raise ValueError(got.get("why") or "several declarations have this name")
        return f"{got['now']['name']}@{digest}"

    def same(self, a, b):
        """Do two citations name one piece of mathematics, for provenance and exposure? Each is a name or a dict of
        `resolve` arguments. None when that is not settled."""
        a, b = ({"name": x} if isinstance(x, str) else {k: x[k] for k in ("name", "digests") if x.get(k)} for x in (a, b))
        ra, rb = self.resolve(**a), self.resolve(**b)
        if "now" in ra and "now" in rb:
            if ra["now"]["name"] == rb["now"]["name"]:
                return True
            return None if "changed" in (ra["now"]["statement"], rb["now"]["statement"]) else False
        return True if a == b else None


class Served:
    """The table a service reads, reopened when a new edition replaces it. `get()` is None while there is none, and
    the caller then treats every comparison as unsettled."""

    def __init__(self, path, log=None):
        self.path, self.log, self.stamp, self.table, self.error = pathlib.Path(path), log or (lambda m: None), None, None, None

    def get(self):
        try:
            st = self.path.stat()
            stamp = (st.st_dev, st.st_ino, st.st_mtime_ns, st.st_size)
            if stamp != self.stamp:
                self.table = None
                self.table, self.stamp, self.error = Resolver(self.path), stamp, None
        except (OSError, ValueError, KeyError) as e:
            self.table = self.stamp = None
            if str(e) != self.error:
                self.error = str(e)
                self.log(f"no resolver table ({type(e).__name__}): citations are unsettled")
        return self.table


# -- the generated table

def build(facts, out):
    present = {}
    with open(pathlib.Path(facts) / "facts.jsonl", encoding="utf-8") as stream:
        for line in stream:
            d = json.loads(line)
            g = d.get("digests") or {}
            present.setdefault(d["name"], []).append([d["module"], d["file"], g.get("statement"), g.get("closure"), g.get("gloss")])
    out = pathlib.Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps({"schema": SCHEMA, "present": present}, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n", encoding="utf-8")
    tmp.replace(out)
    print(json.dumps({"resolver": str(out), "bytes": out.stat().st_size, "present": len(present)}))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build"); b.add_argument("--facts"); b.add_argument("--out")
    q = sub.add_parser("ask"); q.add_argument("name"); q.add_argument("--digest"); q.add_argument("--table")
    a = ap.parse_args(argv)
    if a.cmd == "ask" and a.table:
        table = a.table
    else:
        sys.path.insert(0, str(HERE))
        import tree
        table = tree.DATA / "resolver" / "resolver.json"
        if a.cmd == "build":
            return build(a.facts or tree.DATA / "facts", a.out or table)
    print(json.dumps(Resolver(table).resolve(a.name, a.digest), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
