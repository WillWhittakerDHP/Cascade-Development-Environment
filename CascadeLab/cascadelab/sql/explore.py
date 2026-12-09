"""`cascadelab sql explore`: every situation over a declared domain, every word (step sequence) up to a length.

The experiment's `explore` part:

  explore  {"relations": {R: {"candidates": "all" | [[v, ...], ...], "max_multiplicity": k}},
            "alphabet": [step id or for_each template id, ...],    default: every step
            "max_len": L,                                         default 1
            "select_initial": [compare name, ...],                 comparisons that must agree in the initial state
            "targets": [name, ...] or {name: {"select_initial": [...]}},   default: every comparison and interpretation
            "ceiling": N}                                         default 200000 runs

Relations not listed keep their declared rows. A set relation ranges over every subset of its candidate rows ("all":
the product of its sorts); a bag relation needs max_multiplicity and ranges over every multiplicity 0..k per row.
Each run starts from the initial state. A target separates on a run when its verdict at the run's last checkpoint is
`disagree` (for an interpretation, `assumption_failed` is counted separately and is not a separation). The result
reports, per target, the shortest separating word within the domain, and the first situation in the stated order
(total rows, then lexicographic) that shows it at that length. No other minimality is claimed.

Exhaustive results are given only for controlled experiments (no nondeterministic SQL functions recorded; custom code
declared deterministic); otherwise the run is refused unless --allow-uncontrolled, and the result is labelled so.
"""
import copy
import itertools
import json
import random

from . import core

EXPLORE_SCHEMA = "CASCADELAB-SQL-EXPLORE-1"


class Refused(Exception):
    pass


def situations(x):
    ex = x.get("explore") or {}
    sit = x.get("situation") or {}
    rels = sit.get("relations") or {}
    uni = x.get("universe") or {}
    choices = {}
    for r, d in (ex.get("relations") or {}).items():
        if r not in rels:
            raise core.SpecError(f"explore: no relation {r}")
        cand = d.get("candidates", "all")
        if cand == "all":
            cand = [list(t) for t in itertools.product(*(uni[s] for s in rels[r]["sorts"]))]
        if rels[r].get("bag"):
            k = d.get("max_multiplicity")
            if not isinstance(k, int) or k < 1:
                raise core.SpecError(f"explore: bag relation {r} needs max_multiplicity")
            opts = [[row for row, m in zip(cand, ms) for _ in range(m)]
                    for ms in itertools.product(range(k + 1), repeat=len(cand))]
        else:
            opts = [[row for row, b in zip(cand, bits) if b] for bits in itertools.product((0, 1), repeat=len(cand))]
        choices[r] = opts
    names = sorted(choices)
    out = []
    for combo in itertools.product(*(choices[r] for r in names)):
        out.append(dict(zip(names, combo)))
    out.sort(key=lambda s: (sum(len(v) for v in s.values()), json.dumps(s, sort_keys=True)))
    return out, {r: len(v) for r, v in choices.items()}


def alphabet(x):
    ex = x.get("explore") or {}
    ids = [s["id"] for s in x["steps"]]
    want = ex.get("alphabet")
    if not want:
        return ids
    out = []
    for a in want:
        hit = [s["id"] for s in x["steps"] if s["id"] == a or s.get("template") == a]
        if not hit:
            raise core.SpecError(f"explore: alphabet entry {a!r} is not a step")
        out += hit
    return out


def _with(x, sit):
    y = copy.deepcopy(x)
    for r, rows in sit.items():
        y["situation"]["relations"][r]["rows"] = rows
    y.pop("checkpoints", None)
    for kind in ("compare", "interpretations"):
        for d in (y.get(kind) or {}).values():
            d.pop("at", None)
            d.pop("expect", None)
    return y


def explore_path(path, max_len=None, sample=None, seed=0, allow_uncontrolled=False, ceiling=None):
    x, meta = core.load_experiment(path)
    ex = x.get("explore") or {}
    L = max_len if max_len is not None else ex.get("max_len", 1)
    sits, sizes = situations(x)
    alph = alphabet(x)
    tspec = ex.get("targets") or sorted(list(x.get("compare") or {}) + list(x.get("interpretations") or {}))
    if isinstance(tspec, list):
        tspec = {t: {} for t in tspec}
    sel_all = ex.get("select_initial") or []
    sel = {t: (d or {}).get("select_initial", sel_all) for t, d in tspec.items()}
    targets = sorted(tspec)
    for t in targets + [c for v in sel.values() for c in v]:
        if t not in (x.get("compare") or {}) and t not in (x.get("interpretations") or {}):
            raise core.SpecError(f"explore: unknown target or selection {t}")
    words = [list(w) for n in range(L + 1) for w in itertools.product(alph, repeat=n)]
    total = len(sits) * len(words)
    cap = ceiling or ex.get("ceiling", 200000)
    label = "exhaustive"
    rng = random.Random(seed)
    if sample:
        label = "sampled"
    elif total > cap:
        raise Refused(f"{total} runs exceed the ceiling {cap}; narrow the domain, raise the ceiling, or --sample N")
    only = set(targets) | {c for v in sel.values() for c in v}
    stats = {t: {} for t in targets}
    first = {t: None for t in targets}
    selected = {t: 0 for t in targets}
    controlled = True
    runs = 0
    initial = {}

    def verdict_of(res, t):
        d = res["compare"].get(t) or res["interpretations"].get(t)
        return d["at"][res["checkpoints"][-1]]

    def one(si, w):
        nonlocal runs, controlled
        res = core.execute(_with(x, sits[si]), meta, script=w, only=only)
        runs += 1
        if not res["determinism"]["controlled"]:
            controlled = False
            if not allow_uncontrolled:
                raise Refused("the experiment is not controlled: " + json.dumps(res["determinism"]))
        return res

    if sample:
        order = sorted({(rng.randrange(len(sits)), rng.randrange(len(words))) for _ in range(sample)},
                       key=lambda p: (len(words[p[1]]), p[0], p[1]))
    else:                                                # length, then situation, then word
        order = [(si, wi) for n in range(L + 1) for si in range(len(sits))
                 for wi in range(len(words)) if len(words[wi]) == n]
    for si, wi in order:
        if si not in initial:
            r0 = one(si, [])
            initial[si] = (r0, {t: all(verdict_of(r0, c)["verdict"] == "agree" for c in sel[t]) for t in targets})
            for t in targets:
                selected[t] += initial[si][1][t]
        r0, ok = initial[si]
        w = words[wi]
        res = None
        for t in targets:
            if not ok[t]:
                continue
            if res is None:
                res = r0 if not w else one(si, w)
            v = verdict_of(res, t)
            row = stats[t].setdefault(str(len(w)), {"runs": 0})
            row["runs"] += 1
            row[v["verdict"]] = row.get(v["verdict"], 0) + 1
            if v["verdict"] == "disagree" and first[t] is None:
                first[t] = {"length": len(w), "situation": sits[si], "word": w, "detail": v}
    if not controlled:
        label = "uncontrolled"
    out = {}
    for t in targets:
        f = first[t]
        if f:
            claim = (f"shortest separating word within the declared domain has length {f['length']}; the situation is "
                     f"the first in order (total rows, then lexicographic) that separates at that length"
                     if label == "exhaustive" else f"a separation found by {label} search (no minimality claimed)")
        else:
            claim = (f"no separation for any selected situation and any word up to length {L}" +
                     (" (exhaustive within the declared domain)" if label == "exhaustive" else f" ({label})"))
        out[t] = {"select_initial": sel[t], "situations_selected": selected[t], "by_length": stats[t],
                  "first_separation": f, "claim": claim}
    return {"schema": EXPLORE_SCHEMA, "title": x.get("title"),
            "experiment": {"path": meta["path"], "sha256": meta["sha256"]}, "environment": core.environment(),
            "label": label, "seed": seed if sample else None,
            "domain": {"relations": sizes, "situations": len(sits), "alphabet": alph, "max_len": L, "runs": runs,
                       "order": "word length, then situation (total rows, then lexicographic), then word (alphabet order)"},
            "targets": out}
