"""SQL experiments: format, execution, comparison, interpretation, replay and diff (CE-12).

Experiment format, CASCADELAB-SQL-1 (JSON). Paths are relative to the experiment file's directory and must stay
inside it.

  title          text
  universe       {sort: [value, ...]}                         values are integers or strings
  situation      {"relations": {R: {"sorts": [sort, ...], "rows": [[v, ...], ...], "bag": false}},
                  "maps": {m: {"from": sort, "to": sort, "pairs": [[k, v], ...]}}}
  realizations   {name: {"file": "prebuilt.sqlite"?, "ddl": "SQL"?, "load": [LOAD, ...]?}}
      LOAD       {"table": t, "from": R, "columns": [COL, ...], "mode": "rows" | "distinct" | "count"}
                   COL: i (column i of R) | {"map": m, "col": i} | {"const": v};
                   rows: one row per tuple (with its multiplicity); distinct: one per distinct projected row;
                   count: distinct projected rows with their multiplicity appended as a last column
               | {"sql": "INSERT ..."} | {"custom": "file.py:function"}  (encoding: function(situation) -> {table: rows})
  steps          [{"id": s, "payload": {k: v}?, "for_each": {k: [v, ...]}?,
                   "situation": {"insert": {R: [ROW, ...]}, "delete": {R: [ROW, ...]}}?,
                   "supplies": {fact: {"contains": [R, ROW]}}?,
                   "realizations": {name: {"sql": "...", "receives": "retained" | "payload" | "source",
                                           "uses": [fact, ...]?}
                                        | {"custom": "file.py:function", "receives": ..., "uses": [...]?}
                                        | "skip"}}]
                   ROW: [v, ...] or {"payload": k} (the payload's list value). for_each expands one step per value,
                   with ids s[v] and the value bound in the payload under k.
  script         [step id, ...]                               default: every step in order
  observations   {o: {"sql": {name: "SELECT ..."}, "order": [[col, "asc" | "desc"], ...]?}}
  checkpoints    ["initial", step id, ...]                    default: initial and after every script step
  compare        {c: {"observation": o, "realizations": [a, b], "structure": "sequence" | "bag" | "set",
                      "equality": "typed" | "sql-distinct", "at": [checkpoint, ...]?, "expect": EXPECT?}}
  interpretations {i: {"observation": o, "realization": name,
                       "decode": {"columns": [i, ...], "as": "set" | "bag"} | {"custom": "file.py:function", "as": ...},
                       "reference": {"ra": TERM} | {"custom": "file.py:function"},
                       "assumes": [{"name": n, "eq" | "subset": [TERM, TERM]} | {"name": n, "empty": TERM}]?,
                       "at": [...]?, "expect": EXPECT?}}
                   EXPECT: "agree" | "disagree" | "assumption_failed", or {checkpoint: that}
  custom_code_deterministic   true when the experiment's custom code is declared deterministic
  explore        see explore.py

Reference algebra TERM (set or bag, by the interpretation's "as"):
  ["rel", R] | ["project", T, [i, ...]] | ["select", T, [A, B]] with A, B = ["col", i] | ["const", v]
  | ["join", T, U, [[i, j], ...]] | ["extend", T, m, i] | ["union", T, U] | ["diff", T, U] | ["count", T]

Execution contract (see the brief):
  * Every realization starts from its declared initial state, built afresh in memory.
  * A step runs per realization in one transaction. Experiment SQL may not attach, detach, pragma or control
    transactions (SQLite authorizer). If a statement fails, the whole step is rolled back and later checkpoints
    observe the state before it. rowcount per statement is sqlite3_changes(): rows directly changed by that
    INSERT/UPDATE/DELETE, not a change log.
  * receives: retained = own database only; payload = also the payload as bound parameters; source = also the
    situation before the step, attached read-only as schema `source` (tables named after the relations, columns
    c0, c1, ...; maps as map_<m>(k, v)). Facts in `uses` are computed by the runner from the situation and bound
    as parameters; they are recorded as supplied from the source. Reads of `source` are logged by table.
  * Custom functions receive only their permitted inputs. They run in-process and are not confined.
  * Observations run read-only. Rows are kept as returned, each cell with its storage class.
"""
import copy
import hashlib
import importlib.util
import itertools
import json
import os
import sqlite3
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

SCHEMA = "CASCADELAB-SQL-1"
RESULT_SCHEMA = "CASCADELAB-SQL-RESULT-1"
STRUCTURES = ("sequence", "bag", "set")
EQUALITIES = ("typed", "sql-distinct")
RECEIVES = ("retained", "payload", "source")
NONDETERMINISTIC = {"random", "randomblob", "date", "time", "datetime", "julianday", "strftime", "unixepoch",
                    "current_date", "current_time", "current_timestamp"}
POLICY = {
    "transaction": "each step per realization in one transaction; any failing statement rolls the whole step back; "
                   "later checkpoints observe the state before the step",
    "refused_in_experiment_sql": ["ATTACH", "DETACH", "PRAGMA", "BEGIN/COMMIT/ROLLBACK", "SAVEPOINT"],
    "rowcount": "sqlite3_changes() per statement: rows directly changed by that INSERT/UPDATE/DELETE (not trigger "
                "effects, not a change log); -1 for other statements",
    "observations": "read-only; rows as returned; each cell with its storage class",
    "information_access": "enforced for SQL by what the runner attaches and binds, and by the authorizer; custom "
                          "code receives only its permitted inputs but runs in-process and is not confined",
    "dependence_on_source": "not tested in this version: `available` and `source_tables_read` are reported, "
                            "dependence is not",
    "order": "a sequence comparison needs the observation's declared ORDER BY keys; the runner checks the returned "
             "rows are sorted by them (SQLite's default ordering: NULL < numbers < text < blob, NULLs first "
             "ascending) and treats rows tied on the keys as a bag; nothing is inferred from query plans",
    "sql_distinct_equality": "NULL equals NULL, integers and reals compare numerically, text by BINARY collation; "
                             "other column collations are not modelled",
}


class SpecError(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ loading

def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _inside(base, rel):
    p = (Path(base) / rel).resolve()
    if Path(base).resolve() not in p.parents and p != Path(base).resolve():
        raise SpecError(f"{rel}: paths must stay inside the experiment's directory")
    return p


def load_experiment(path, situation_override=None):
    path = Path(path)
    raw = path.read_bytes()
    try:
        x = json.loads(raw)
    except ValueError as e:
        raise SpecError(f"not JSON: {e}")
    if not isinstance(x, dict) or x.get("schema") != SCHEMA:
        raise SpecError(f"schema must be {SCHEMA}")
    x = copy.deepcopy(x)
    meta = {"path": str(path), "sha256": hashlib.sha256(raw).hexdigest(), "base": str(path.parent),
            "situation_override": None}
    if situation_override:
        so = json.loads(Path(situation_override).read_text())
        for r, v in (so.get("relations") or {}).items():
            x.setdefault("situation", {}).setdefault("relations", {})[r] = v
        meta["situation_override"] = {"path": str(situation_override), "sha256": _sha(situation_override)}
    validate(x)
    x["steps"] = expand_steps(x.get("steps") or [])
    return x, meta


def validate(x):
    uni = x.get("universe") or {}
    for s, vs in uni.items():
        if not isinstance(vs, list) or not all(_value_ok(v) for v in vs):
            raise SpecError(f"universe {s}: a list of integers or strings")
    sit = x.get("situation") or {}
    for r, d in (sit.get("relations") or {}).items():
        if not isinstance(d, dict) or not isinstance(d.get("sorts"), list):
            raise SpecError(f"relation {r}: needs sorts")
        for s in d["sorts"]:
            if s not in uni:
                raise SpecError(f"relation {r}: sort {s!r} is not in the universe")
        rows = d.get("rows") or []
        for row in rows:
            if not isinstance(row, list) or len(row) != len(d["sorts"]):
                raise SpecError(f"relation {r}: row {row!r} has the wrong length")
            for v, s in zip(row, d["sorts"]):
                if v not in uni[s]:
                    raise SpecError(f"relation {r}: {v!r} is not in sort {s}")
        if not d.get("bag") and len({json.dumps(r_) for r_ in rows}) != len(rows):
            raise SpecError(f"relation {r}: a set relation lists a row twice (declare bag: true for multiplicities)")
    for m, d in (sit.get("maps") or {}).items():
        if not isinstance(d.get("pairs"), list):
            raise SpecError(f"map {m}: needs pairs")
    if not isinstance(x.get("realizations"), dict) or not x["realizations"]:
        raise SpecError("realizations: at least one")
    for name, rz in x["realizations"].items():
        for ld in rz.get("load") or []:
            if not any(k in ld for k in ("table", "sql", "custom")):
                raise SpecError(f"realization {name}: a load needs table, sql or custom")
            if "table" in ld and ld.get("mode", "rows") not in ("rows", "distinct", "count"):
                raise SpecError(f"realization {name}: load mode must be rows, distinct or count")
    for st in x.get("steps") or []:
        if not isinstance(st, dict) or not st.get("id"):
            raise SpecError("every step needs an id")
        for name, how in (st.get("realizations") or {}).items():
            if name not in x["realizations"]:
                raise SpecError(f"step {st['id']}: unknown realization {name}")
            if how != "skip" and (not isinstance(how, dict) or how.get("receives", "payload") not in RECEIVES):
                raise SpecError(f"step {st['id']}: {name}: receives must be one of {', '.join(RECEIVES)}")
            if how != "skip" and not ("sql" in how or "custom" in how):
                raise SpecError(f"step {st['id']}: {name}: needs sql or custom (or \"skip\")")
    for c, d in (x.get("compare") or {}).items():
        if d.get("structure") not in STRUCTURES or d.get("equality") not in EQUALITIES:
            raise SpecError(f"compare {c}: structure in {STRUCTURES}, equality in {EQUALITIES}")
        if len(d.get("realizations") or []) != 2:
            raise SpecError(f"compare {c}: exactly two realizations")
        if d.get("observation") not in (x.get("observations") or {}):
            raise SpecError(f"compare {c}: unknown observation")
    for i, d in (x.get("interpretations") or {}).items():
        if d.get("observation") not in (x.get("observations") or {}):
            raise SpecError(f"interpretation {i}: unknown observation")
        if d.get("realization") not in x["realizations"]:
            raise SpecError(f"interpretation {i}: unknown realization")
        if (d.get("decode") or {}).get("as") not in ("set", "bag"):
            raise SpecError(f"interpretation {i}: decode.as must be set or bag")
        if not ("ra" in (d.get("reference") or {}) or "custom" in (d.get("reference") or {})):
            raise SpecError(f"interpretation {i}: reference needs ra or custom")


def _value_ok(v):
    return (isinstance(v, int) and not isinstance(v, bool)) or isinstance(v, str)


def expand_steps(steps):
    out = []
    for st in steps:
        fe = st.get("for_each")
        if not fe:
            out.append(st)
            continue
        keys = sorted(fe)
        for combo in itertools.product(*(fe[k] for k in keys)):
            s2 = copy.deepcopy({k: v for k, v in st.items() if k != "for_each"})
            s2["payload"] = dict(st.get("payload") or {}, **dict(zip(keys, combo)))
            label = ";".join(",".join(map(str, v)) if isinstance(v, list) else str(v) for v in combo)
            s2["id"] = f"{st['id']}[{label}]"
            s2["template"] = st["id"]
            out.append(s2)
    ids = [s["id"] for s in out]
    if len(set(ids)) != len(ids):
        raise SpecError("step ids must be distinct after for_each expansion")
    return out


def custom(base, ref, cache):
    if not isinstance(ref, str) or ":" not in ref:
        raise SpecError(f"custom: 'file.py:function', got {ref!r}")
    f, fn = ref.rsplit(":", 1)
    p = _inside(base, f)
    if not p.is_file():
        raise SpecError(f"custom: no file {f}")
    key = str(p)
    if key not in cache:
        spec = importlib.util.spec_from_file_location(f"cascadelab_sql_custom_{len(cache)}", p)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        cache[key] = (mod, _sha(p), f)
    mod, sha, rel = cache[key]
    if not callable(getattr(mod, fn, None)):
        raise SpecError(f"custom: {f} has no function {fn}")
    return getattr(mod, fn), {"file": rel, "function": fn, "sha256": sha}


# ------------------------------------------------------------------------------------------------ situation

class Situation:
    """Finite relations (Counters of tuples; a set relation has multiplicities 1) and maps."""

    def __init__(self, x):
        sit = x.get("situation") or {}
        self.decl = {r: {"sorts": d["sorts"], "bag": bool(d.get("bag"))} for r, d in (sit.get("relations") or {}).items()}
        self.rel = {r: Counter(tuple(row) for row in (d.get("rows") or [])) for r, d in (sit.get("relations") or {}).items()}
        self.maps = {m: {k: v for k, v in d["pairs"]} for m, d in (sit.get("maps") or {}).items()}

    def copy(self):
        s = Situation.__new__(Situation)
        s.decl, s.maps = self.decl, self.maps
        s.rel = {r: Counter(c) for r, c in self.rel.items()}
        return s

    def row(self, row, payload):
        if isinstance(row, dict) and "payload" in row:
            v = payload.get(row["payload"])
            if not isinstance(v, list):
                raise SpecError(f"row reference to payload {row['payload']!r}: not a list")
            return tuple(v)
        return tuple(row)

    def apply(self, change, payload):
        for r, rows in (change.get("insert") or {}).items():
            for row in rows:
                t = self.row(row, payload)
                if self.decl[r]["bag"] or self.rel[r][t] == 0:
                    self.rel[r][t] += 1
        for r, rows in (change.get("delete") or {}).items():
            for row in rows:
                t = self.row(row, payload)
                if self.rel[r][t] > 0:
                    self.rel[r][t] -= 1
                    if self.rel[r][t] == 0:
                        del self.rel[r][t]

    def as_json(self):
        return {r: [list(t) for t, n in sorted(c.items(), key=lambda kv: _sortkey(kv[0])) for _ in range(n)]
                for r, c in sorted(self.rel.items())}

    def plain(self):
        """What custom encodings and references receive."""
        return {"relations": {r: [list(t) for t, n in sorted(c.items(), key=lambda kv: _sortkey(kv[0])) for _ in range(n)]
                              for r, c in self.rel.items()},
                "maps": {m: [[k, v] for k, v in d.items()] for m, d in self.maps.items()}}


def _sortkey(t):
    return tuple((0, v) if isinstance(v, int) else (1, str(v)) for v in t)


# ------------------------------------------------------------------------------------------------ reference algebra

def ra(term, sit, bag):
    """Evaluate a reference-algebra term over the situation; returns a Counter of tuples."""
    def norm(c):
        c = Counter({k: v for k, v in c.items() if v > 0})
        return c if bag else Counter({k: 1 for k in c})
    if not isinstance(term, list) or not term:
        raise SpecError(f"reference term: {term!r}")
    op = term[0]
    if op == "rel":
        if term[1] not in sit.rel:
            raise SpecError(f"reference: no relation {term[1]}")
        return norm(sit.rel[term[1]])
    if op == "project":
        out = Counter()
        for t, n in ra(term[1], sit, bag).items():
            out[tuple(t[i] for i in term[2])] += n
        return norm(out)
    if op == "select":
        a, b = term[2]
        val = lambda t, s: t[s[1]] if s[0] == "col" else s[1]  # noqa: E731
        return norm(Counter({t: n for t, n in ra(term[1], sit, bag).items() if val(t, a) == val(t, b)}))
    if op == "join":
        L, R = ra(term[1], sit, bag), ra(term[2], sit, bag)
        out = Counter()
        for (lt, ln), (rt, rn) in itertools.product(L.items(), R.items()):
            if all(lt[i] == rt[j] for i, j in term[3]):
                out[lt + rt] += ln * rn
        return norm(out)
    if op == "extend":
        m = sit.maps.get(term[2])
        if m is None:
            raise SpecError(f"reference: no map {term[2]}")
        out = Counter()
        for t, n in ra(term[1], sit, bag).items():
            if t[term[3]] not in m:
                raise SpecError(f"reference: map {term[2]} has no value for {t[term[3]]!r}")
            out[t + (m[t[term[3]]],)] += n
        return norm(out)
    if op == "union":
        return norm(ra(term[1], sit, bag) + ra(term[2], sit, bag))
    if op == "diff":
        return norm(ra(term[1], sit, bag) - ra(term[2], sit, bag))
    if op == "count":
        c = ra(term[1], sit, bag)
        return Counter({(sum(c.values()),): 1})
    raise SpecError(f"reference: unknown operation {op!r}")


# ------------------------------------------------------------------------------------------------ SQLite

def split_sql(text):
    out, buf = [], ""
    for ch in text:
        buf += ch
        if ch == ";" and sqlite3.complete_statement(buf):
            if buf.strip(" \n\t;"):
                out.append(buf.strip())
            buf = ""
    if buf.strip():
        if not sqlite3.complete_statement(buf + ";"):
            raise SpecError(f"incomplete SQL statement: {buf.strip()[:80]}")
        out.append(buf.strip())
    return out


A = sqlite3
WRITES = {A.SQLITE_INSERT, A.SQLITE_UPDATE, A.SQLITE_DELETE, A.SQLITE_CREATE_TABLE, A.SQLITE_CREATE_INDEX,
          A.SQLITE_CREATE_VIEW, A.SQLITE_CREATE_TRIGGER, A.SQLITE_DROP_TABLE, A.SQLITE_DROP_INDEX,
          A.SQLITE_DROP_VIEW, A.SQLITE_DROP_TRIGGER, A.SQLITE_ALTER_TABLE, A.SQLITE_CREATE_TEMP_TABLE,
          A.SQLITE_CREATE_TEMP_VIEW, A.SQLITE_CREATE_TEMP_INDEX, A.SQLITE_CREATE_TEMP_TRIGGER,
          A.SQLITE_DROP_TEMP_TABLE, A.SQLITE_DROP_TEMP_VIEW, A.SQLITE_DROP_TEMP_INDEX, A.SQLITE_DROP_TEMP_TRIGGER}
ALWAYS_REFUSED = {A.SQLITE_ATTACH, A.SQLITE_DETACH, A.SQLITE_PRAGMA, A.SQLITE_TRANSACTION, A.SQLITE_SAVEPOINT}


class Guard:
    """The authorizer for experiment SQL: refuses attach/detach/pragma/transaction control always, writes when
    read-only, reads of `source` unless allowed; logs source tables read and functions called."""

    def __init__(self):
        self.read_only, self.source_ok = False, False
        self.source_read, self.functions, self.refused = set(), set(), []

    def __call__(self, action, a1, a2, db, trig):
        if action in ALWAYS_REFUSED:
            self.refused.append({"action": _action_name(action), "arg": a1})
            return A.SQLITE_DENY
        if self.read_only and action in WRITES:
            self.refused.append({"action": _action_name(action), "arg": a1})
            return A.SQLITE_DENY
        if action == A.SQLITE_READ and db == "source":
            if not self.source_ok:
                self.refused.append({"action": "READ source", "arg": a1})
                return A.SQLITE_DENY
            self.source_read.add(a1)
        if action in WRITES and db == "source":
            return A.SQLITE_DENY
        if action == A.SQLITE_FUNCTION and a2:
            self.functions.add(a2.lower())
        return A.SQLITE_OK


def _action_name(code):
    for k in dir(A):
        if k.startswith("SQLITE_") and getattr(A, k) == code and k not in ("SQLITE_OK", "SQLITE_DENY", "SQLITE_IGNORE"):
            return k[7:]
    return str(code)


def cell(v):
    if v is None:
        return ["null", None]
    if isinstance(v, bool):
        return ["integer", int(v)]
    if isinstance(v, int):
        return ["integer", v]
    if isinstance(v, float):
        return ["real", repr(v)]
    if isinstance(v, str):
        return ["text", v]
    if isinstance(v, (bytes, bytearray, memoryview)):
        return ["blob", bytes(v).hex()]
    return ["unknown", repr(v)]


def _params(payload, supplied, receives, uses):
    if receives == "retained":
        p = {}
    else:
        p = {}
        for k, v in (payload or {}).items():
            if isinstance(v, list):
                for i, e in enumerate(v):
                    p[f"{k}{i}"] = e
            else:
                p[k] = v
    for f in uses or []:
        p[f] = supplied[f]
    return p


def _error(e):
    cls = ("constraint" if isinstance(e, sqlite3.IntegrityError) else
           "operational" if isinstance(e, sqlite3.OperationalError) else
           "binding" if isinstance(e, sqlite3.ProgrammingError) else type(e).__name__)
    return {"class": cls, "message": str(e)}


class Realization:
    def __init__(self, name, spec, x, meta, sit, codecache):
        self.name, self.spec = name, spec
        self.conn = sqlite3.connect(":memory:", uri=True, isolation_level=None)
        self.guard = Guard()
        self.build = {"statements": [], "loads": [], "prebuilt": None, "custom": []}
        base = meta["base"]
        if spec.get("file"):
            p = _inside(base, spec["file"])
            src = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
            src.backup(self.conn)
            src.close()
            self.build["prebuilt"] = {"file": spec["file"], "sha256": _sha(p)}
        self.conn.set_authorizer(self.guard)
        try:
            for st in split_sql(spec.get("ddl") or ""):
                self.conn.execute(st)
                self.build["statements"].append(st)
            for ld in spec.get("load") or []:
                self._load(ld, x, sit, base, codecache)
        except sqlite3.Error as e:
            raise SpecError(f"realization {name}: building it failed: {e}")
        finally:
            self.conn.set_authorizer(None)

    def _insert(self, table, rows):
        if not rows:
            return
        n = len(rows[0])
        q = f'INSERT INTO "{table}" VALUES ({",".join("?" * n)})'
        self.conn.executemany(q, rows)

    def _load(self, ld, x, sit, base, codecache):
        if "sql" in ld:
            for st in split_sql(ld["sql"]):
                self.conn.execute(st)
            self.build["loads"].append({"sql": ld["sql"]})
            return
        if "custom" in ld:
            fn, ident = custom(base, ld["custom"], codecache)
            tables = fn(sit.plain())
            for t, rows in sorted(tables.items()):
                self._insert(t, [list(r) for r in rows])
            self.build["custom"].append(dict(ident, role="encoding", inputs=["situation"]))
            self.build["loads"].append({"custom": ld["custom"]})
            return
        r = ld["from"]
        if r not in sit.rel:
            raise SpecError(f"load {ld['table']}: no relation {r}")

        def col(t, c):
            if isinstance(c, int):
                return t[c]
            if "map" in c:
                return sit.maps[c["map"]][t[c["col"]]]
            return c["const"]
        proj = Counter()
        for t, n in sit.rel[r].items():
            proj[tuple(col(t, c) for c in ld["columns"])] += n
        mode = ld.get("mode", "rows")
        keys = sorted(proj, key=_sortkey)
        if mode == "rows":
            rows = [list(k) for k in keys for _ in range(proj[k])]
        elif mode == "distinct":
            rows = [list(k) for k in keys]
        else:
            rows = [list(k) + [proj[k]] for k in keys]
        self._insert(ld["table"], rows)
        self.build["loads"].append({"table": ld["table"], "from": r, "mode": mode, "rows": len(rows)})

    def step(self, st, how, sit_before, supplied, base, codecache, tmp):
        rec = {"step": st["id"], "receives": how.get("receives", "payload")}
        receives = rec["receives"]
        uses = how.get("uses") or []
        for f in uses:
            if f not in supplied:
                raise SpecError(f"step {st['id']}: {self.name} uses {f!r}, which the step does not supply")
        rec["available"] = {"own_database": True, "payload": receives in ("payload", "source"),
                            "source": receives == "source", "supplied_from_source": sorted(uses)}
        attached = False
        if receives == "source":
            path = _source_db(sit_before, tmp)
            self.conn.execute("ATTACH DATABASE ? AS source", (f"file:{path}?mode=ro",))
            attached = True
        self.conn.execute("BEGIN")
        g = self.guard
        g.read_only, g.source_ok = False, receives == "source"
        g.source_read, g.refused = set(), []
        self.conn.set_authorizer(g)
        stmts, outcome, err = [], "committed", None
        try:
            if "sql" in how:
                p = _params(st.get("payload"), supplied, receives, uses)
                for i, s in enumerate(split_sql(how["sql"])):
                    try:
                        cur = self.conn.execute(s, p)
                        stmts.append({"sql": s, "rowcount": cur.rowcount})
                    except sqlite3.Error as e:
                        stmts.append({"sql": s, "error": _error(e)})
                        err = dict(_error(e), statement=i)
                        break
            else:
                fn, ident = custom(base, how["custom"], codecache)
                inputs = {"payload": st.get("payload") if receives != "retained" else None,
                          "source": sit_before.plain() if receives == "source" else None,
                          "supplied": {f: supplied[f] for f in uses}}
                rec["custom"] = dict(ident, role="updater", inputs=["own connection"] + [k for k, v in inputs.items() if v])
                try:
                    fn(self.conn, inputs)
                except Exception as e:  # noqa: BLE001 — a failing updater is an outcome, like failing SQL
                    err = {"class": "python", "message": f"{type(e).__name__}: {e}"}
        finally:
            self.conn.set_authorizer(None)
        if err:
            self.conn.execute("ROLLBACK")
            outcome = "rolled_back"
        else:
            self.conn.execute("COMMIT")
        if attached:
            self.conn.execute("DETACH DATABASE source")
        rec.update(statements=stmts, outcome=outcome, error=err, source_tables_read=sorted(g.source_read),
                   refused_by_authorizer=g.refused)
        return rec

    def observe(self, sql):
        g = self.guard
        g.read_only, g.source_ok, g.refused = True, False, []
        self.conn.set_authorizer(g)
        try:
            cur = self.conn.execute(sql)
            rows = cur.fetchall()
            cols = [d[0] for d in cur.description or []]
            return {"columns": cols, "rows": [[cell(v) for v in r] for r in rows]}
        except sqlite3.Error as e:
            return {"error": _error(e), "refused_by_authorizer": g.refused}
        finally:
            self.conn.set_authorizer(None)


def _source_db(sit, tmp):
    fd, path = tempfile.mkstemp(suffix=".sqlite", dir=tmp)
    os.close(fd)
    c = sqlite3.connect(path)
    for r, d in sit.decl.items():
        cols = ", ".join(f"c{i}" for i in range(len(d["sorts"])))
        c.execute(f'CREATE TABLE "{r}" ({cols})')
        rows = [list(t) for t, n in sorted(sit.rel[r].items(), key=lambda kv: _sortkey(kv[0])) for _ in range(n)]
        if rows:
            c.executemany(f'INSERT INTO "{r}" VALUES ({",".join("?" * len(d["sorts"]))})', rows)
    for m, d in sit.maps.items():
        c.execute(f'CREATE TABLE "map_{m}" (k, v)')
        c.executemany(f'INSERT INTO "map_{m}" VALUES (?, ?)', list(d.items()))
    c.commit()
    c.close()
    return path


# ------------------------------------------------------------------------------------------------ comparison

def key(c, equality):
    cls, v = c
    if equality == "typed":
        return (cls, v)
    if cls == "null":
        return ("null",)
    if cls == "integer":
        return ("num", Fraction(v))
    if cls == "real":
        f = float(v)
        return ("num", Fraction(f)) if f == f and f not in (float("inf"), float("-inf")) else ("real", v)
    return (cls, v)


def _order_key(c):
    cls, v = c
    rank = {"null": 0, "integer": 1, "real": 1, "text": 2, "blob": 3}.get(cls, 4)
    if cls in ("integer", "real"):
        return (rank, Fraction(float(v)) if cls == "real" else Fraction(v))
    return (rank, v if v is not None else 0)


def order_check(obs, order):
    """Is the returned sequence sorted by the declared keys? Returns (ok, tie groups as index lists)."""
    rows = obs["rows"]

    def k(r):
        out = []
        for col, d in order:
            ok = _order_key(r[col])
            out.append(ok if d == "asc" else _Desc(ok))
        return tuple(out)
    ks = [k(r) for r in rows]
    ok = all(ks[i] <= ks[i + 1] for i in range(len(ks) - 1))
    groups, cur = [], []
    for i, kk in enumerate(ks):
        if cur and ks[cur[-1]] != kk:
            groups.append(cur)
            cur = []
        cur.append(i)
    if cur:
        groups.append(cur)
    return ok, groups


class _Desc:
    def __init__(self, k):
        self.k = k

    def __lt__(self, o):
        return o.k < self.k

    def __le__(self, o):
        return o.k <= self.k

    def __eq__(self, o):
        return self.k == o.k


def compare_obs(L, R, structure, equality, order):
    """Compare two raw observations. Returns {"verdict", "reason"?, "witness"?}."""
    if "error" in L or "error" in R:
        if "error" in L and "error" in R:
            same = L["error"]["class"] == R["error"]["class"]
            return {"verdict": "agree" if same else "disagree", "basis": "both failed",
                    "errors": [L["error"], R["error"]]}
        return {"verdict": "disagree", "basis": "one side failed", "errors": [L.get("error"), R.get("error")]}
    kl = [tuple(key(c, equality) for c in r) for r in L["rows"]]
    kr = [tuple(key(c, equality) for c in r) for r in R["rows"]]
    if structure == "sequence":
        if not order:
            return {"verdict": "not_compared", "reason": "no ordering basis declared on the observation"}
        okl, gl = order_check(L, order)
        okr, gr = order_check(R, order)
        if not (okl and okr):
            return {"verdict": "not_compared", "reason": "returned rows are not sorted by the declared keys",
                    "sorted": [okl, okr]}
        sl = [Counter(kl[i] for i in g) for g in gl]
        sr = [Counter(kr[i] for i in g) for g in gr]
        if sl == sr:
            return {"verdict": "agree", "ties": sum(1 for g in gl if len(g) > 1)}
        pos = next((i for i, (a, b) in enumerate(zip(sl, sr)) if a != b), min(len(sl), len(sr)))
        return {"verdict": "disagree", "witness": {"first_differing_group": pos}}
    cl, cr = Counter(kl), Counter(kr)
    if structure == "set":
        cl, cr = Counter(set(kl)), Counter(set(kr))
    if cl == cr:
        return {"verdict": "agree"}
    rep = {}
    for r, kk in zip(L["rows"] + R["rows"], kl + kr):
        rep.setdefault(kk, r)
    diff = [{"row": rep[k], "left": cl[k], "right": cr[k]} for k in sorted(set(cl) | set(cr), key=repr) if cl[k] != cr[k]]
    return {"verdict": "disagree", "witness": diff[:20], "differing_rows": len(diff)}


def all_levels(L, R, order):
    return {f"{s}/{e}": compare_obs(L, R, s, e, order)["verdict"] for s in STRUCTURES for e in EQUALITIES}


# ------------------------------------------------------------------------------------------------ interpretation

def decode(obs, dec, base, codecache, idents):
    """Decoded value as a Counter of tuples, or (None, reason). The decoder receives the rows only."""
    if "error" in obs:
        return None, f"the observation failed: {obs['error']['message']}"
    if "custom" in dec:
        fn, ident = custom(base, dec["custom"], codecache)
        idents.append(dict(ident, role="decoder", inputs=["observation rows"]))
        out = Counter(tuple(t) for t in fn([list(r) for r in obs["rows"]]))
    else:
        out = Counter()
        for r in obs["rows"]:
            t = []
            for c in dec["columns"]:
                if c >= len(r):
                    return None, f"column {c} is not in the observation"
                cls, v = r[c]
                if cls == "integer" or cls == "text":
                    t.append(v)
                else:
                    return None, f"a {cls.upper()} cell has no counterpart in the reference"
            out[tuple(t)] += 1
    if dec["as"] == "set":
        out = Counter({k: 1 for k in out})
    return out, None


def interpret(d, obs, sit, base, codecache):
    idents = []
    dec, reason = decode(obs, d["decode"], base, codecache, idents)
    bag = d["decode"]["as"] == "bag"
    out = {"custom": idents}
    if "custom" in d["reference"]:
        fn, ident = custom(base, d["reference"]["custom"], codecache)
        idents.append(dict(ident, role="reference", inputs=["situation"]))
        ref = Counter(tuple(t) for t in fn(sit.plain()))
        if not bag:
            ref = Counter({k: 1 for k in ref})
        out["reference_method"] = "custom"
    else:
        ref = ra(d["reference"]["ra"], sit, bag)
        out["reference_method"] = "reference algebra (" + ("bag" if bag else "set") + ")"
    out["reference"] = sorted([list(t), n] for t, n in ref.items())
    assumptions = []
    for a in d.get("assumes") or []:
        if "eq" in a:
            ok = ra(a["eq"][0], sit, False) == ra(a["eq"][1], sit, False)
        elif "subset" in a:
            ok = not (ra(a["subset"][0], sit, False) - ra(a["subset"][1], sit, False))
        elif "empty" in a:
            ok = not ra(a["empty"], sit, False)
        else:
            raise SpecError(f"assumption {a.get('name')}: eq, subset or empty")
        assumptions.append({"name": a.get("name"), "holds": ok})
    out["assumptions"] = assumptions
    if dec is None:
        out.update(verdict="not_compared", reason=reason)
        return out
    out["decoded"] = sorted([list(t), n] for t, n in dec.items())
    raw = "agree" if dec == ref else "disagree"
    out["raw"] = raw
    if raw == "disagree":
        out["witness"] = {"decoded_only": sorted(list(t) for t in (dec - ref)),
                          "reference_only": sorted(list(t) for t in (ref - dec))}
    out["verdict"] = "assumption_failed" if any(not a["holds"] for a in assumptions) else raw
    return out


# ------------------------------------------------------------------------------------------------ running

def supplied_facts(st, sit):
    out = {}
    for f, d in (st.get("supplies") or {}).items():
        if "contains" not in d:
            raise SpecError(f"step {st['id']}: supply {f}: only `contains` in this version")
        r, row = d["contains"]
        out[f] = 1 if sit.rel[r][sit.row(row, st.get("payload") or {})] > 0 else 0
    return out


def execute(x, meta, script=None, keep=None, only=None):
    """Run the experiment once from its initial state. `only`: names of compares/interpretations to evaluate
    (exploration); None evaluates all and keeps every observation."""
    steps = {s["id"]: s for s in x["steps"]}
    script = list(script if script is not None else x.get("script") or [s["id"] for s in x["steps"]])
    for s in script:
        if s not in steps:
            raise SpecError(f"script: unknown step {s}")
    labels = ["initial"]
    seen = Counter()
    for s in script:
        seen[s] += 1
        labels.append(s if seen[s] == 1 else f"{s}#{seen[s]}")
    want = x.get("checkpoints") or labels
    for c in want:
        if c not in labels:
            raise SpecError(f"checkpoint {c} is not in the script")
    codecache = {}
    sit = Situation(x)
    base = meta["base"]
    rz = {n: Realization(n, s, x, meta, sit, codecache) for n, s in sorted(x["realizations"].items())}
    obs_spec = x.get("observations") or {}
    observations, situations, steprecs = {}, {}, {n: [] for n in rz}

    def checkpoint(label):
        if label not in want:
            return
        situations[label] = sit.copy()
        observations[label] = {o: {n: rz[n].observe(q) for n, q in sorted(d["sql"].items()) if n in rz}
                               for o, d in sorted(obs_spec.items())}
    checkpoint("initial")
    tmp = tempfile.mkdtemp(prefix="cascadelab-sql-")
    try:
        for s, label in zip(script, labels[1:]):
            st = steps[s]
            sup = supplied_facts(st, sit)
            for n, how in sorted((st.get("realizations") or {}).items()):
                if how == "skip":
                    steprecs[n].append({"step": label, "skipped": True})
                    continue
                r = rz[n].step(st, how, sit, sup, base, codecache, tmp)
                r["step"] = label
                steprecs[n].append(r)
            for n in rz:
                if n not in (st.get("realizations") or {}):
                    steprecs[n].append({"step": label, "not_in_step": True})
            sit.apply(st.get("situation") or {}, st.get("payload") or {})
            checkpoint(label)
    finally:
        for f in Path(tmp).glob("*"):
            f.unlink()
        os.rmdir(tmp)
    if keep:
        Path(keep).mkdir(parents=True, exist_ok=True)
        for n, r in rz.items():
            dst = sqlite3.connect(str(Path(keep) / f"{n}.sqlite"))
            r.conn.backup(dst)
            dst.close()
    comps = {}
    for c, d in sorted((x.get("compare") or {}).items()):
        if only is not None and c not in only:
            continue
        order = obs_spec[d["observation"]].get("order")
        a, b = d["realizations"]
        per = {}
        for label in d.get("at") or want:
            if label not in observations:
                continue
            o = observations[label][d["observation"]]
            if a not in o or b not in o:
                per[label] = {"verdict": "not_compared", "reason": "not observed by " + (a if a not in o else b)}
                continue
            res = compare_obs(o[a], o[b], d["structure"], d["equality"], order)
            res["levels"] = all_levels(o[a], o[b], order)
            per[label] = res
        comps[c] = {"observation": d["observation"], "realizations": [a, b], "structure": d["structure"],
                    "equality": d["equality"], "at": per, "warrant": "executed"}
    interps = {}
    for i, d in sorted((x.get("interpretations") or {}).items()):
        if only is not None and i not in only:
            continue
        per = {}
        for label in d.get("at") or want:
            if label not in observations:
                continue
            o = observations[label][d["observation"]]
            if d["realization"] not in o:
                per[label] = {"verdict": "not_compared", "reason": f"{d['realization']} does not answer this observation"}
                continue
            res = interpret(d, o[d["realization"]], situations[label], base, codecache)
            res["warrant"] = ("agrees_with_reference" if res["verdict"] == "agree" else
                              "executed")
            per[label] = res
        interps[i] = {"observation": d["observation"], "realization": d["realization"], "at": per}
    funcs = sorted(set().union(*(r.guard.functions for r in rz.values())))
    custom_used = sorted({json.dumps({"file": v[2], "sha256": v[1]}) for v in codecache.values()})
    det = {"sql_functions_called": funcs, "nondeterministic_calls": sorted(set(funcs) & NONDETERMINISTIC),
           "custom_code": [json.loads(c) for c in custom_used],
           "custom_code_declared_deterministic": bool(x.get("custom_code_deterministic"))}
    det["controlled"] = not det["nondeterministic_calls"] and (not custom_used or det["custom_code_declared_deterministic"])
    for r in rz.values():
        r.conn.close()
    return {"script": script, "checkpoints": [c for c in labels if c in want],
            "builds": {n: r.build for n, r in rz.items()}, "steps": steprecs,
            "situations": {k: v.as_json() for k, v in situations.items()},
            "observations": observations if only is None else None,
            "compare": comps, "interpretations": interps, "determinism": det}


def expectations(x, res):
    met, failed, unperformed = [], [], []
    for kind, items in (("compare", res["compare"]), ("interpretations", res["interpretations"])):
        for name, d in items.items():
            exp = (x.get(kind) or {}).get(name, {}).get("expect")
            if exp is None:
                continue
            for label, r in d["at"].items():
                want = exp.get(label) if isinstance(exp, dict) else exp
                if want is None:
                    continue
                item = {"kind": kind, "name": name, "at": label, "expected": want, "got": r["verdict"]}
                if r["verdict"] == "not_compared":
                    unperformed.append(item)
                elif r["verdict"] == want:
                    met.append(item)
                else:
                    failed.append(item)
    return {"met": len(met), "failed": failed, "unperformed": unperformed}


def environment():
    from .. import LAB_ID
    return {"engine": "sqlite", "sqlite_version": sqlite3.sqlite_version, "python": sys.version.split()[0],
            "lab": LAB_ID}


def run_path(path, situation=None, keep=None):
    x, meta = load_experiment(path, situation)
    res = execute(x, meta, keep=keep)
    ex = expectations(x, res)
    code = 1 if ex["failed"] else 2 if ex["unperformed"] else 0
    return {"schema": RESULT_SCHEMA, "title": x.get("title"),
            "experiment": {"path": meta["path"], "sha256": meta["sha256"],
                           "parts_sha256": {k: hashlib.sha256(json.dumps(x.get(k), sort_keys=True).encode()).hexdigest()[:16]
                                            for k in ("universe", "situation", "realizations", "steps", "script",
                                                      "observations", "compare", "interpretations")},
                           "situation_override": meta["situation_override"]},
            "environment": environment(), "policy": POLICY, **res, "expectations": ex, "exit": code}


def summary(r):
    """A short reading of a run result (what the CLI prints with --out)."""
    lines = {"title": r.get("title"), "exit": r["exit"], "compare": {}, "interpretations": {}}
    for c, d in r["compare"].items():
        lines["compare"][c] = {k: v["verdict"] for k, v in d["at"].items()}
    for i, d in r["interpretations"].items():
        lines["interpretations"][i] = {k: v["verdict"] for k, v in d["at"].items()}
    lines["expectations"] = {"met": r["expectations"]["met"], "failed": r["expectations"]["failed"],
                             "unperformed": r["expectations"]["unperformed"]}
    lines["controlled"] = r["determinism"]["controlled"]
    return lines


# ------------------------------------------------------------------------------------------------ replay, diff

REPLAYED = ("script", "checkpoints", "builds", "steps", "situations", "observations", "compare", "interpretations")


def replay(result_path, experiment=None):
    old = json.loads(Path(result_path).read_text())
    exp = experiment or old["experiment"]["path"]
    checks = {"experiment": _sha(exp) == old["experiment"]["sha256"]}
    sov = old["experiment"].get("situation_override")
    if sov:
        checks["situation_override"] = Path(sov["path"]).is_file() and _sha(sov["path"]) == sov["sha256"]
    base = Path(exp).parent
    for c in old["determinism"]["custom_code"]:
        p = base / c["file"]
        checks[f"custom:{c['file']}"] = p.is_file() and _sha(p) == c["sha256"]
    for n, b in old["builds"].items():
        if b.get("prebuilt"):
            p = base / b["prebuilt"]["file"]
            checks[f"prebuilt:{b['prebuilt']['file']}"] = p.is_file() and _sha(p) == b["prebuilt"]["sha256"]
    if not all(checks.values()):
        return {"replayed": False, "inputs": checks, "reason": "an input's digest differs from the result's"}, 2
    new = run_path(exp, sov["path"] if sov else None)
    env_same = new["environment"] == old["environment"]
    diffs = [k for k in REPLAYED if new.get(k) != old.get(k)]
    out = {"replayed": True, "inputs": checks, "environment_same": env_same, "environment": new["environment"],
           "identical": not diffs, "differing_parts": diffs}
    if "observations" in diffs:
        out["first_differing_observation"] = _first_diff(old["observations"], new["observations"])
    return out, (0 if not diffs else 1)


def _first_diff(a, b, path=""):
    if type(a) is not type(b):
        return {"at": path, "old": a, "new": b}
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                return _first_diff(a.get(k), b.get(k), f"{path}/{k}")
    if isinstance(a, list) and a != b:
        return {"at": path, "old": a, "new": b}
    return None if a == b else {"at": path, "old": a, "new": b}


def diff(p1, p2):
    a, b = json.loads(Path(p1).read_text()), json.loads(Path(p2).read_text())
    parts = {k: ("same" if a["experiment"]["parts_sha256"].get(k) == b["experiment"]["parts_sha256"].get(k) else "differs")
             for k in sorted(set(a["experiment"]["parts_sha256"]) | set(b["experiment"]["parts_sha256"]))}
    verdicts = {}
    for kind in ("compare", "interpretations"):
        for n in sorted(set(a[kind]) | set(b[kind])):
            for label in sorted(set(a[kind].get(n, {}).get("at", {})) | set(b[kind].get(n, {}).get("at", {}))):
                va = a[kind].get(n, {}).get("at", {}).get(label, {}).get("verdict")
                vb = b[kind].get(n, {}).get("at", {}).get(label, {}).get("verdict")
                if va != vb:
                    verdicts[f"{kind}/{n}@{label}"] = [va, vb]
    obs = []
    for label in sorted(set(a.get("observations") or {}) | set(b.get("observations") or {})):
        oa, ob = (a.get("observations") or {}).get(label, {}), (b.get("observations") or {}).get(label, {})
        for o in sorted(set(oa) | set(ob)):
            for n in sorted(set(oa.get(o, {})) | set(ob.get(o, {}))):
                if oa.get(o, {}).get(n) != ob.get(o, {}).get(n):
                    obs.append(f"{label}/{o}/{n}")
    return {"experiment_parts": parts, "environment_same": a["environment"] == b["environment"],
            "differing_verdicts": verdicts, "differing_observations": obs}
