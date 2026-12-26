"""Structural candidates (CASCADE-SWEEP-1 runs): the sweep's ranked leads, kept reproducibly.

A run sweeps the adopted build's own statements together with the research corpus of the served edition
(edition.py; the adopted build alone until one is served) and the corpus's open statements (`Cascade.Wanted`), deterministically (sweep.run): no model reads anything. Its identity is the digest of its inputs
(build, the population's content digest, sweep and matcher code, questions), so the same inputs never run twice and a
run file can be reproduced from them.

    STATE/sweep/runs/<run>.json     inputs and every ranked candidate (kind, fingerprint, score, members, detail)
    STATE/sweep/latest.json         the newest run's id

A candidate's fingerprint is its kind and its members' names and statement keys, so a candidate whose statements
change comes back as new. The runs are all that is kept: everybody who asks is given the same candidates, whoever saw
them before. A candidate is a lead for a person to examine, never a finding: nothing here accepts an equivalence, or
changes mathematics.
"""
from __future__ import annotations

import asyncio, hashlib, json
from pathlib import Path

from . import core as C, edition as ED, facts as F, sweep as SW

ROOT = C.STATE / "sweep"
RUNS = ROOT / "runs"
LATEST = ROOT / "latest.json"
NOTE = ("Structural leads from a deterministic sweep of the one current population: the adopted build's own statements "
        "and the research corpus's (corpus research), and the corpus's open statements. "
        "A lead is something to read, never a finding: matching is syntactic on elaborated statements (modulo binder "
        "names and instances), nothing is unfolded, and an equivalence or generalization is a hypothesis until a "
        "person reads both statements. A lead with a `trial` was tried in Lean: `kernel` means the changed proof was "
        "accepted, `refused` that this replacement does not work, not that nothing relates the two.")
_LOCK = asyncio.Lock()
_READ_CACHE: dict = {}


def _cached_json(path):
    """A JSON file, parsed once per file identity (mtime, size)."""
    try:
        s = path.stat()
    except OSError:
        return None
    ident = (s.st_mtime_ns, s.st_size)
    hit = _READ_CACHE.get(path)
    if hit and hit[0] == ident:
        return hit[1]
    try:
        val = json.loads(path.read_text())
    except (OSError, ValueError):
        return None
    _READ_CACHE[path] = (ident, val)
    return val


def _code_digest():
    h = hashlib.sha256()
    for f in ("sweep.py", "structure.py", "candidates.py"):
        h.update((Path(__file__).with_name(f)).read_bytes())
    return h.hexdigest()[:16]


def latest_run():
    if ED.PIN.get():
        return None                              # the sweep is of the production corpus (trials.py)
    lt = _cached_json(LATEST)
    return _cached_json(RUNS / f"{lt['run']}.json") if lt and lt.get("run") else None


def open_questions():
    """The corpus's unsettled open statements (`Cascade.Wanted`), as the sweep reads them."""
    f, _ = F.load()
    if f is None:
        return []
    return [{"id": n, "title": w["statement"], "tree": w["tree"],
             "known": sorted({x for rel in ("proves", "refutes", "assumes", "assumes_not", "conditional", "conditional_not",
                                            "equivalent", "equivalent_not") for x in w[rel]})}
            for n, w in sorted(f.wanted.items()) if w["state"] in ("open", "undecided")]


def _with_facts(decls):
    """Each record with what the corpus facts say of it: whether somebody wrote it, which of its binders are
    propositions, how large its body is and what it denies. Unchanged when no facts are served."""
    f, _ = F.load()
    if f is None:
        return decls, None
    for d in decls:
        r = f.get(d["name"])
        d["written"] = r is not None
        if r:
            d.update(props="".join(str(p) for _, p in r["binders"]), body=r["size"][1], denies=r.get("denies"),
                     body_keys=[k for k in (r["digests"]["closure"], r.get("body_key")) if k])
    return decls, f.meta["files"]["facts.jsonl"]


def from_proofs(decls):
    """What the served edition found in proofs (its `reasoning/`), as candidates, and what the run says of it. A reuse
    Lean's kernel refused stays in the list, last, with the reason; one that would be circular is left out."""
    d, doc = ED.served()
    got = ED._read(d / "reasoning/leads.json") if d else None
    if not got:
        failed = (((doc or {}).get("stages") or {}).get("reasoning") or {}).get("failed")
        return [], {"absent": failed or "the served edition has no reading of proofs"}
    by_name = {r["name"]: r for r in decls}
    out = []
    for x in got["leads"]:
        trial = (x.get("trial") or {}).get("result")
        if trial == "circular":
            continue
        members = [{"name": n, "corpus": (by_name.get(n) or {}).get("corpus") or "research",
                    "module": got["modules"].get(n) or (by_name.get(n) or {}).get("module"),
                    "type": (by_name.get(n) or {}).get("type")} for n in x["names"]]
        out.append({"kind": x["kind"], "fingerprint": x["id"], "members": members,
                    "score": round((1 if trial == "refused" else SW.PROOF_WEIGHT[x["kind"]]) + min(x["score"], 2000) / 1000, 2),
                    "detail": {k: v for k, v in x.items() if k not in ("id", "kind", "names", "score", "concl", "prem")}})
    meta = got["meta"]
    return out, {"digest": doc["stages"]["reasoning"]["output"], **{k: meta[k] for k in ("read", "found", "kept", "trials")},
                 "left_out": len(meta["left_out"]), "theorems_left_out": len(meta["theorems_left_out"])}


def _inputs(ident):
    """The sweep's declaration records and what they are: the one current population (the adopted build's own and the
    corpus's, each declaration once), or, until a corpus edition is served, the adopted build alone."""
    from . import inspect as I, population as PO
    idx, state = I.ref_index(ident)
    if idx is None or idx.struct is None:
        raise C.GatewayError(f"no structural index for {ident.get('name')} ({state.get('state')}: {state.get('why')})")
    decls = []
    for (corpus, name), tree, meta in idx._struct_recs:
        d = idx.decls.get(name) or {}
        decls.append({"corpus": corpus, "name": name, "stree": tree, "unused": meta.get("unused") or [],
                      "kind": d.get("kind"), "module": d.get("module"), "type": d.get("type"),
                      "value_refs": d.get("value_refs")})
    pop, label = PO.state(I.population_dir(), ident["build_id"])
    if pop is not None:
        # the tier alone: a revision in the label would make every candidate new at every commit
        decls += [{"corpus": m["tier"], **{k: m.get(k) for k in ("name", "stree", "kind", "module", "type",
                                                                 "value_refs", "file", "line")},
                   "unused": m.get("unused") or []} for _, _, m in pop.recs if m["tier"] != "foundation"]
        decls, facts = _with_facts(decls)
        return idx, decls, {"population": "current", "facts": facts, "corpus_revision": label.get("revision"),
                            "structure": (pop.meta.get("structure") or {}).get("sha256")}
    return idx, decls, {"population": "adopted"}


async def run_sweep(force=False, log=print):
    """Sweep now unless a run with the same inputs exists; returns the run's summary."""
    from . import inspect as I
    async with _LOCK:
        bname, ident = I.resolve_build(None, None)
        questions = await asyncio.to_thread(open_questions)
        idx, decls, source = await asyncio.to_thread(_inputs, ident)
        found, proofs = await asyncio.to_thread(from_proofs, decls)
        qd = hashlib.sha256(json.dumps(questions, sort_keys=True).encode()).hexdigest()[:16]
        inputs = {"build": bname, "build_id": ident["build_id"], **source,
                  "corpus_declarations": sum(1 for d in decls if not d["corpus"].startswith("adopted")),
                  "proofs": proofs, "code": _code_digest(), "questions": qd, "question_count": len(questions)}
        # a revision that changed no declaration calls for no new run: the structure digest identifies the content
        rid = hashlib.sha256(json.dumps({k: v for k, v in inputs.items() if k != "corpus_revision"},
                                        sort_keys=True).encode()).hexdigest()[:16]
        if not force and (RUNS / f"{rid}.json").exists():
            run = json.loads((RUNS / f"{rid}.json").read_text())
            C.atomic_json(LATEST, {"run": rid, "at": run["at"]})
            return summary(run, unchanged=True)
        roots = set(I.LIBRARY_ROOTS)
        res = await asyncio.to_thread(SW.run, decls, roots, 2000, lambda m: None, questions)
        res["candidates"] = sorted(res["candidates"] + found, key=lambda c: (-c["score"], c["kind"], c["fingerprint"]))
        res["counts"] = {**res["counts"], **{k: n for k, n in (proofs.get("found") or {}).items() if n}}
        run = {"schema": SW.SCHEMA, "run": rid, "at": C.now(), "inputs": inputs, **res}
        RUNS.mkdir(parents=True, exist_ok=True)
        C.atomic_json(RUNS / f"{rid}.json", run)
        C.atomic_json(LATEST, {"run": rid, "at": run["at"]})
        log(f"sweep {rid}: {len(run['candidates'])} candidates in {res['secs']} s")
        return summary(run)


def summary(run, unchanged=False):
    return {"run": run["run"], "at": run["at"], "inputs": run["inputs"], "counts": run["counts"],
            "edition": ED.stamp(run["inputs"].get("build_id")),
            "candidates": len(run["candidates"]), "secs": run.get("secs"),
            **({"unchanged": True} if unchanged else {})}


def _matches(c, query):
    if not query:
        return True
    q = query.lower()
    return any(q in (m["name"] or "").lower() or q in (m.get("module") or "").lower() for m in c["members"]) or \
        q in json.dumps(c.get("detail") or {}).lower()


def list_candidates(kind=None, query=None, limit=20, offset=0):
    """Ranked candidates of the latest run."""
    run = latest_run()
    if run is None:
        return {"run": None, "results": [], "note": "no sweep has run yet on this server"}
    kinds = {**SW.KIND_WEIGHT, **SW.PROOF_WEIGHT}
    if kind is not None and kind not in kinds:
        raise C.GatewayError(f"kind: one of {', '.join(kinds)}")
    limit = max(1, min(int(limit or 20), 100))
    offset = max(0, int(offset or 0))
    rows = [c for c in run["candidates"] if (kind is None or c["kind"] == kind) and _matches(c, query)]
    return {"run": run["run"], "at": run["at"], "inputs": run["inputs"], "edition": ED.stamp(run["inputs"].get("build_id")),
            "kind": kind, "total": len(rows), "offset": offset,
            "results": [{**c, "members": [{k: v for k, v in m.items() if v is not None} for m in c["members"]]}
                        for c in rows[offset:offset + limit]],
            "note": NOTE}


def for_names(names, limit=5):
    """Candidates of the latest run that involve any of `names` (for surfacing beside a declaration)."""
    run = latest_run()
    if run is None or not names:
        return []
    want = set(names)
    out = []
    for c in run["candidates"]:
        if any(m["name"] in want for m in c["members"]):
            out.append({"kind": c["kind"], "fingerprint": c["fingerprint"], "score": c["score"],
                        "members": [f"{m['name']} ({m['corpus'].split(':')[0]})" for m in c["members"]][:6]})
            if len(out) >= limit:
                break
    return out


def for_text(text, limit=5):
    """Candidates whose members' names contain a word of `text` that names a declaration component (≥ 4 letters),
    for surfacing at commission preparation."""
    import re
    run = latest_run()
    if run is None or not text:
        return []
    words = {w.lower() for w in re.findall(r"[A-Za-z][A-Za-z0-9_]{3,}", text)} - STOP
    if not words:
        return []
    out = []
    for c in run["candidates"]:
        comps = {p.lower() for m in c["members"] for p in re.split(r"[._]", m["name"]) if p}
        hit = sorted(words & comps)
        if hit:
            out.append({"kind": c["kind"], "fingerprint": c["fingerprint"], "score": c["score"],
                        "matched": hit[:5],
                        "members": [f"{m['name']} ({m['corpus'].split(':')[0]})" for m in c["members"]][:6]})
            if len(out) >= limit:
                break
    return out


STOP = {"theorem", "lemma", "with", "that", "this", "from", "into", "what", "when", "which", "where", "does",
        "have", "about", "there", "their", "these", "those", "under", "over", "between", "commission", "question",
        "result", "results", "proof", "prove", "show", "cascade", "lean", "case", "cases", "true", "false", "some",
        "each", "every", "same", "other", "than", "then", "also", "only", "must", "should", "would", "could"}
