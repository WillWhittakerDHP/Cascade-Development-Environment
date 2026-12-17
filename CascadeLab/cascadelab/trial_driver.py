"""Runs ONE alternative of an implementation trial in its own process (CE-24).  Not imported by the Lab; started as
`python3 -I -B trial_driver.py ALTERNATIVE` by `cascadelab trial run`, which writes the request on stdin.

The alternative receives exactly what the request passes: `initial` and `limits` once, through make(), then each
operation alone, through apply().  It never receives the reference, the workload file, the demand or the source
situation after loading, so a "hidden reread of the source" is impossible through the interface.  The process is not
otherwise confined (on the research server the job sandbox confines it to the workspace).

Python alternative (file.py):  make(initial, limits) -> state;  apply(state, op) -> state;
                                observe(state, query) -> outcome  (see outcomes.py);  optional size(state) -> int
SQL alternative (file.sql.json, CASCADELAB-TRIAL-SQL-1):
  {"ddl": "CREATE TABLE ...", "load": {"sql": "INSERT INTO g VALUES (?, ?)"},  one execution per initial row
   "ops": {"delete": "DELETE FROM g WHERE x = ? AND y = ?"},      the op's arguments are bound in order
   "observe": {"counts": "SELECT x, COUNT(*) FROM g GROUP BY x ORDER BY x"},
   "outcome": "determination"}                                    rows become the value, as lists
  SQL runs under the Lab's SQLite authorizer (no ATTACH, PRAGMA or transaction control).

Request:  {"initial": ..., "limits": {...}, "ops": [[name, arg, ...], ...], "query": q}
Reply:    {"checkpoints": [outcome after make, outcome after op 1, ...], "sizes": [...]?, "error": text?}
"""
import importlib.util
import json
import sqlite3
import sys
import traceback
from pathlib import Path

LAB = Path(__file__).resolve().parent.parent


def python_alt(path):
    spec = importlib.util.spec_from_file_location("trial_alternative", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class SqlAlt:
    def __init__(self, path):
        self.spec = json.loads(Path(path).read_text())
        sys.path.insert(0, str(LAB))
        from cascadelab.sql.core import Guard
        self.guard = Guard()

    def make(self, initial, limits):
        db = sqlite3.connect(":memory:", isolation_level=None)
        db.set_authorizer(self.guard)
        db.executescript(self.spec["ddl"])
        ld = self.spec.get("load") or {}
        if ld:
            db.executemany(ld["sql"], [tuple(r) for r in initial])
        return db

    def apply(self, db, op):
        sql = (self.spec.get("ops") or {}).get(op[0])
        if sql is None:
            raise ValueError(f"no SQL for operation {op[0]!r}")
        db.execute(sql, tuple(op[1:]))
        return db

    def observe(self, db, query):
        sql = (self.spec.get("observe") or {}).get(query)
        if sql is None:
            return {"kind": "error", "why": f"no SQL for query {query!r}"}
        rows = [list(r) for r in db.execute(sql).fetchall()]
        return {"kind": self.spec.get("outcome", "determination"), "value": rows}

    def size(self, db):
        return sum(db.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                   for (t,) in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall())


def main():
    path = sys.argv[1]
    req = json.loads(sys.stdin.read())
    alt = SqlAlt(path) if path.endswith(".sql.json") else python_alt(path)
    out = {"checkpoints": [], "sizes": []}
    size = getattr(alt, "size", None)
    try:
        st = alt.make(req["initial"], req.get("limits") or {})
        out["checkpoints"].append(alt.observe(st, req["query"]))
        if size:
            out["sizes"].append(size(st))
        for op in req.get("ops") or []:
            st = alt.apply(st, list(op))
            out["checkpoints"].append(alt.observe(st, req["query"]))
            if size:
                out["sizes"].append(size(st))
    except Exception as e:                      # the alternative's own failure is data, not a runner failure
        out["error"] = f"{type(e).__name__}: {e}"
        out["traceback"] = traceback.format_exc()[-2000:]
    if not size:
        out.pop("sizes")
    sys.stdout.write(json.dumps(out))


if __name__ == "__main__":
    main()
