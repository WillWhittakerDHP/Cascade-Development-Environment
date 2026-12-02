"""N's CLI JSON field sets (mirrors N `Cascade/Json.lean` checkKeys) and an explicit legacy converter.

The pre-check here only explains what N will reject; N's parser remains the authority and its
messages are kept verbatim.  `convert_legacy` turns an old Book I case file into N's schema and
returns a translation log: every dropped or renamed field is listed, nothing is silently ignored.
Old `budget` is NOT mapped to N's `allowance` unless asked (`budget_as_allowance=True`): the two
are different resource notions (old evaluator budget vs N state allowance per route search).
"""
import copy

FILE_KEYS = {"input", "query", "queries", "allowance"}
INPUT_KEYS = {"nDesc", "cands", "org", "reports", "policy", "constraints", "laws"}
ORG_KEYS = {"n", "sub", "mu", "comp", "edges"}
REPORT_KEYS = {"source", "desc", "attr", "claim"}
LAW_KEYS = {"arity", "body"}
POLAR_KEYS = {"name", "kind", "presup", "body"}
WHICH_KEYS = {"name", "kind", "qual", "body"}


def precheck(doc):
    """Return a list of (path, problem) N's driver/parser is expected to reject."""
    probs = []

    def unknown(path, obj, allowed):
        if not isinstance(obj, dict):
            probs.append((path, "expected an object"))
            return
        for k in obj:
            if k not in allowed:
                probs.append((path, f"unknown field '{k}'"))

    unknown("file", doc, FILE_KEYS)
    inp = doc.get("input", {})
    unknown("input", inp, INPUT_KEYS)
    unknown("org", inp.get("org", {}), ORG_KEYS)
    for i, r in enumerate(inp.get("reports", [])):
        unknown(f"report[{i}]", r, REPORT_KEYS)
    for i, l in enumerate(inp.get("laws", [])):
        unknown(f"law[{i}]", l, LAW_KEYS)
    qs = doc.get("queries") or ([doc["query"]] if "query" in doc else [])
    for i, q in enumerate(qs):
        kind = q.get("kind", "polar")
        if kind == "polar":
            unknown(f"query[{i}]", q, POLAR_KEYS)
        elif kind == "which":
            unknown(f"query[{i}]", q, WHICH_KEYS)
        else:
            probs.append((f"query[{i}]", f"kind '{kind}' is outside the JSON adapter (parser boundary)"))
    return probs


def convert_legacy(doc, budget_as_allowance=False):
    """Old Book I case → (N document, sidecar, translation log)."""
    out = copy.deepcopy(doc)
    log, sidecar = [], {}
    for k in list(out):
        if k not in FILE_KEYS:
            v = out.pop(k)
            if k == "budget" and budget_as_allowance and v is not None:
                out["allowance"] = v
                log.append({"field": "budget", "action": "mapped_to_allowance", "value": v,
                            "caveat": "old evaluator budget ≠ N state allowance; resource behaviour may differ"})
            else:
                sidecar[k] = v
                log.append({"field": k, "action": "moved_to_sidecar"})
    if "query" in out and "queries" not in out:
        out["queries"] = [out.pop("query")]          # CL-02 critique m3: a single legacy `query` is cleaned too
        log.append({"field": "query", "action": "renamed_to_queries"})
    if budget_as_allowance and "allowance" in doc and "budget" in doc:
        log.append({"field": "allowance", "action": "overwritten_by_budget", "old_value": doc["allowance"]})
    qs = out.get("queries") or []
    sidecar["expect"] = {}
    for qi, q in enumerate(qs):
        allowed = WHICH_KEYS if q.get("kind") == "which" else POLAR_KEYS
        for k in list(q):
            if k not in allowed:
                v = q.pop(k)
                if k == "expect":
                    sidecar["expect"][f"{qi}:{q.get('name', '')}"] = v      # keyed by index: duplicate names keep every value
                    log.append({"field": f"query[{q.get('name','')}].expect", "action": "moved_to_sidecar",
                                "note": "historical hand expectation (old semantics); not an N oracle"})
                else:
                    sidecar.setdefault("query_extra", {})[f"{qi}:{q.get('name','')}.{k}"] = v
                    log.append({"field": f"query[{q.get('name','')}].{k}", "action": "moved_to_sidecar"})
    return out, sidecar, log
