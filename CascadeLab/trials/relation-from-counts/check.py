"""Caller-supplied check for relation-from-counts: a witness is acceptable when it is a set of pairs drawn from the
declared values whose counts by x and by y are the requested ones.  Any such family passes; the check builds no
solver."""
import importlib.util
from pathlib import Path

_spec = importlib.util.spec_from_file_location("rfc_common", Path(__file__).with_name("common.py"))
_c = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_c)


def acceptable(inp, witness):
    init = inp["initial"]
    rows = [list(r) for r in witness]
    if len({tuple(r) for r in rows}) != len(rows):
        return {"ok": False, "why": "a pair is listed twice"}
    if any(r[0] not in init["xs"] or r[1] not in init["ys"] for r in rows):
        return {"ok": False, "why": "a pair uses a value outside the declared ones"}
    ok = _c.counts(rows, 0) == sorted(init["by_x"]) and _c.counts(rows, 1) == sorted(init["by_y"])
    return {"ok": ok, "why": "counts by x and by y as requested" if ok else
            f"counts {_c.counts(rows, 0)} / {_c.counts(rows, 1)} differ from the request"}
