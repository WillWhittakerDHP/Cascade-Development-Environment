"""Book I differential run: N CLI vs independent oracle, plus representation-change checks.

For each document: write the exact N JSON, run N (each file in its own process, so one fatal file
error cannot hide the others), run the oracle, compare full comparable fields, and — if transforms
are requested — run the transformed document through N and compare with the original's N reply
under the transform's stated expectation.  Everything raw is preserved in the run directory.
"""
import json
from pathlib import Path

from .. import native
from ..env import sha256_file
from ..run import new_run_dir, preserve
from . import authority, oracle, transform
from .compare import compare, _n_poss
from .schema import precheck


def run_n(path, mode, run_dir, tag):
    res = native.ask_files([path], mode=mode)
    preserve(run_dir, f"{tag}.{mode}", res, inputs=[path])
    return res


def _n_key(reply):
    """Comparable N answer for transform checks (answer class only)."""
    if reply.get("class") != "answer":
        return {"class": reply.get("class"), "kind": reply.get("kind")}
    if reply["setting"] == "polar":
        return {"polar": _n_poss(reply["answer"])}
    return {"which": [(e["description"], _n_poss(e["status"])) for e in reply["answer"]]}


def _pair(replies, queries):
    """Pair N reply lines with queries BY POSITION (N prints one line per query, in order).
    Names are checked, never used for pairing; missing lines are reported."""
    out = []
    for i, q in enumerate(queries):
        rep = replies[i] if i < len(replies) else None
        if rep is not None and (rep.get("name") or "") != (q.get("name") or ""):
            rep = dict(rep, name_mismatch=True)
        out.append((i, q, rep))
    return out


def differential(docs, modes=("default",), transforms=(), max_worlds=200_000, run_dir=None):
    run_dir = Path(run_dir) if run_dir else new_run_dir("book1diff")
    (run_dir / "docs").mkdir(exist_ok=True)
    report = {"run_dir": str(run_dir), "items": [], "summary": {}}
    counts = {}

    def bump(k):
        counts[k] = counts.get(k, 0) + 1

    for entry in docs:
        name, doc = entry[0], entry[1]
        p = run_dir / "docs" / f"{name}.json"
        if len(entry) > 2 and entry[2] is not None:
            p.write_bytes(entry[2])          # user's file: exact bytes go to N, the authority and the record
        else:
            p.write_text(json.dumps(doc))    # generated document
        qs = doc["queries"]
        item = {"name": name, "file_sha256": sha256_file(p), "precheck": precheck(doc), "modes": {}}
        # N's parser is the authority (M9): the oracle is evaluated only on queries N accepted.
        auth = authority.native_status(p)
        item["native_authority"] = {k: auth[k] for k in ("status", "exec_class", "fatal_file_error", "per_query")}
        oracle_replies = []
        for i, q in enumerate(qs):
            pq = auth["per_query"][i] if i < len(auth["per_query"]) else {"status": auth["status"]}
            if pq["status"] != authority.ACCEPTED:
                oracle_replies.append({"class": "not_evaluated", "native_authority": pq["status"], "n_message": pq.get("n_message")})
                bump(f"authority:{pq['status']}")
                continue
            try:
                oracle_replies.append(oracle.ask(doc["input"], q, max_worlds))
            except Exception as e:  # noqa: BLE001 — oracle crash on an N-accepted input: execution failure, reported
                oracle_replies.append({"class": "oracle_error", "why": f"{type(e).__name__}: {e}"})
                bump("oracle_error")
        item["oracle"] = oracle_replies
        for mode in modes:
            res = run_n(p, mode, run_dir, name)
            m = {"cmd": res["cmd"], "cwd": res["cwd"], "exec_class": res["exec_class"], "exit": res["exit"],
                 "fatal": res["fatal_file_error"], "wall_s": res["wall_s"], "comparisons": []}
            if res["exec_class"] != "ok":
                bump(f"{mode}:exec_{res['exec_class']}")
            for i, q, rep in _pair(res["replies"], qs):
                if rep is None:
                    bump(f"{mode}:missing_reply")
                    m["comparisons"].append({"query_index": i, "query": q.get("name"), "status": "missing_reply"})
                    continue
                if rep.get("name_mismatch"):
                    bump(f"{mode}:name_mismatch")
                if oracle_replies[i].get("class") in ("not_evaluated", "oracle_error"):
                    c = {"status": "not_compared", "why": f"oracle {oracle_replies[i]['class']} "
                                                          f"({oracle_replies[i].get('native_authority') or oracle_replies[i].get('why')})"}
                elif mode == "reference":
                    c = _compare_reference(rep, oracle_replies[i])
                else:
                    c = compare(rep, oracle_replies[i])
                c.update(query_index=i, query=q.get("name"), n_raw=rep["raw"])
                m["comparisons"].append(c)
                bump(f"{mode}:{c['status']}")
            item["modes"][mode] = m
        item["transforms"] = []
        if transforms:
            bres = run_n(p, "default", run_dir, name + ".base")
            if bres["exec_class"] != "ok":
                bump(f"transform:base_exec_{bres['exec_class']}")
            base = {i: rep for i, _, rep in _pair(bres["replies"], qs)}
        for tname, seed in transforms:
            try:
                tdoc, info = getattr(transform, tname)(doc, seed)
            except ValueError as e:
                bump("transform:inapplicable")
                item["transforms"].append({"transform": tname, "seed": seed, "status": "inapplicable", "why": str(e)})
                continue
            tag = seed if isinstance(seed, int) else "map"
            tp = run_dir / "docs" / f"{name}.{tname}.{tag}.json"
            tp.write_text(json.dumps(tdoc))
            tres = run_n(tp, "default", run_dir, f"{name}.{tname}.{tag}")
            if tres["exec_class"] != "ok":
                bump(f"transform:exec_{tres['exec_class']}")
                item["transforms"].append({"transform": tname, "seed": seed, "status": f"exec_{tres['exec_class']}",
                                           "fatal": tres["fatal_file_error"], "cmd": tres["cmd"]})
            wmap = transform.expected_which_map(info)
            for i, q, rep in _pair(tres["replies"], tdoc["queries"]):
                b = base.get(i)
                if rep is None or b is None:
                    bump("transform:missing_reply")
                    item["transforms"].append({"transform": tname, "seed": seed, "query_index": i, "status": "missing_reply"})
                    continue
                kb, kt = _n_key(b), _n_key(rep)
                if wmap and "which" in kt and "which" in kb:
                    same = sorted((wmap[x], v) for x, v in kt["which"]) == sorted(kb["which"])
                else:
                    same = kb == kt
                if same:
                    st = "invariant"
                elif _is_resource(b) or _is_resource(rep):
                    st = "resource_change"          # an allowance outcome changed: not a semantic change
                else:
                    st = "CHANGED"
                bump(f"transform:{st}")
                item["transforms"].append({"transform": tname, "seed": seed, "map": info.get("map"), "expect": info["expect"],
                                           "query_index": i, "query": q.get("name"), "status": st, "base": kb,
                                           "transformed": kt, "route_base": b.get("route"),
                                           "route_transformed": rep.get("route")})
        report["items"].append(item)
    report["summary"] = counts
    report["failing"] = sorted(k for k in counts if any(x in k for x in ("disagree", "CHANGED", "exec_", "missing_reply", "inapplicable",
                                                                         "name_mismatch", "authority:file_rejected",
                                                                         "authority:missing_reply", "authority:execution_failed",
                                                                         "authority:unrecognized_reply", "oracle_error")))
    (run_dir / "report.json").write_text(json.dumps(report, indent=1, default=str))
    return report


def rows(report):
    """One flat row per (document, query, mode) — docket X-1 (CL-01 T1 friction F3).  Nothing is dropped from the
    report; rows are a projection of it (fields named below), with `compare_status` exactly as compared."""
    out = []
    for it in report["items"]:
        auth = (it.get("native_authority") or {}).get("per_query") or []
        for mode, m in it["modes"].items():
            for c in m["comparisons"]:
                i = c.get("query_index")
                raw = c.get("n_raw") or {}
                o = it["oracle"][i] if i is not None and i < len(it["oracle"]) else {}
                out.append({
                    "doc": it["name"], "file_sha256": it["file_sha256"], "query_index": i, "query": c.get("query"), "mode": mode,
                    "native_authority": auth[i]["status"] if i is not None and i < len(auth) else None,
                    "n_class": c.get("n_class") or ("parser_boundary" if "parserBoundary" in raw else None),
                    "n_setting": raw.get("setting"), "n_answer": raw.get("answer"), "n_route": raw.get("route"),
                    "n_refusal": raw.get("refusal"), "n_parser_boundary": raw.get("parserBoundary"), "n_policy": raw.get("policy"),
                    "oracle_class": o.get("class"), "oracle_outcome": o.get("outcome"), "oracle_possible": o.get("possible"),
                    "oracle_status": o.get("status"), "oracle_witnesses": o.get("witnesses"),
                    "compare_status": c.get("status"), "compare_field": c.get("field"), "projection": c.get("projection"),
                    "cmd": m.get("cmd"), "cwd": m.get("cwd")})
    return out


def _is_resource(rep):
    return rep.get("class") == "refusal" and any((t.get("decline") or {}).get("reason") == "resource"
                                                for t in (rep.get("tried") or []))


def _compare_reference(rep, o):
    """--reference outcomes: compare verdicts only; exhausted/unsupported are not answers."""
    from ..native import verdict_view
    if rep.get("class") != "reference" or rep.get("outcome") in ("exhausted", "unsupported"):
        return {"status": "not_compared", "why": f"reference outcome {rep.get('outcome')}", "projection": ["instrumentation"]}
    if o.get("class") != "answer" or o.get("setting") != "polar":
        return {"status": "not_compared", "why": f"oracle class {o.get('class')}"}
    v = verdict_view(rep)
    ok = (v["outcome"], v.get("possible")) == (o["outcome"], o["possible"])
    return {"status": "agree" if ok else "disagree", "field": "reference.outcome+possible",
            "n": v, "oracle": {"outcome": o["outcome"], "possible": o["possible"]}, "projection": ["instrumentation"]}
