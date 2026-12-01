"""Native parse authority for Book I documents (CL-02 repair of critique M9).

N's own CLI parser (`Cascade/Json.lean`, via the compiled `cascade` driver) decides which queries of a
document were accepted.  The Lab does not duplicate the parser: it runs N on the exact file and reads
the result.  Per query:

  accepted         N parsed the query and replied (answer or refusal) — the oracle may be compared
  parser_boundary  N's JSON adapter rejected the query (message kept); never a semantic question here
  file_rejected    N rejected the whole file (JSON error, non-natural number, unknown field …)
  missing_reply    N exited without a line for this query
  execution_failed N could not be run (no toolchain/build, timeout) — authority unknown

Only `accepted` queries may be evaluated by the independent oracle in an N-backed comparison.  The
standalone `oracle --unvalidated` mode remains available for exploration and labels every reply
`native_authority: unvalidated`.
"""
import json
from decimal import Decimal, InvalidOperation
from pathlib import Path

from .. import native

ACCEPTED = "accepted"


def _num(s):
    """JSON number with a fraction/exponent: integral values (N's parser accepts e.g. `3e0`, `0.3e1`) become int,
    exactly; others stay float.  Only used on documents N has accepted, so N decides which forms are naturals."""
    try:
        d = Decimal(s)
        if d == d.to_integral_value():
            return int(d)
    except InvalidOperation:
        pass
    return float(s)


def load_doc(text):
    return json.loads(text, parse_float=_num)


def native_status(path, timeout=600):
    path = Path(path)
    try:
        doc = json.loads(path.read_text())
        queries = doc.get("queries") or ([doc["query"]] if isinstance(doc, dict) and "query" in doc else [])
    except (json.JSONDecodeError, UnicodeDecodeError, AttributeError) as e:
        doc, queries = None, None
        local_error = f"{type(e).__name__}: {e}"
    else:
        local_error = None
    res = native.ask_files([path], mode="default", timeout=timeout)
    out = {"file": str(path), "cmd": res["cmd"], "cwd": res["cwd"], "exec_class": res["exec_class"], "exit": res["exit"],
           "fatal_file_error": res["fatal_file_error"], "local_json_error": local_error, "per_query": []}
    if res["exec_class"] in ("env_error", "timeout"):
        out["status"] = "execution_failed"
        return out
    reps = res["replies"]
    if res["exec_class"] != "ok" and not reps:
        out["status"] = "file_rejected"
        n = len(queries) if queries is not None else 0
        out["per_query"] = [{"index": i, "status": "file_rejected", "n_message": res["fatal_file_error"]} for i in range(n)]
        return out
    out["status"] = "processed"
    for i in range(len(queries or [])):
        r = reps[i] if i < len(reps) else None
        if r is None:
            out["per_query"].append({"index": i, "status": "missing_reply"})
        elif r["class"] == "parser_boundary":
            out["per_query"].append({"index": i, "status": "parser_boundary", "n_message": r.get("message")})
        elif r["class"] in ("answer", "refusal"):
            out["per_query"].append({"index": i, "status": ACCEPTED, "n_class": r["class"]})
        else:
            out["per_query"].append({"index": i, "status": "unrecognized_reply", "raw": r.get("raw")})
    return out
