"""What a method's result is, and what a comparison may conclude from it (CE-24).

Shared by the Toy Box (`cascadelab toy`) and implementation trials (`cascadelab trial`).  A method answers a demand
with an OUTCOME, a JSON object with a `kind` and the fields that kind needs:

  determination  {"kind": "determination", "value": V}        the demand has exactly this answer
  witness        {"kind": "witness", "value": W}              W is offered as an acceptable answer; another
                                                              acceptable W' may also succeed (judged by a check)
  alternatives   {"kind": "alternatives", "values": [V, ...]} exactly these answers remain possible
  exclusion      {"kind": "exclusion", "value": V}            V is ruled out (nothing more is claimed)
  bound          {"kind": "bound", "lower": L?, "upper": U?}  the answer lies within these limits
  obstruction    {"kind": "obstruction", "certificate": {"exhaustive": true, "searched": n, "domain": n, ...}}
                                                              no acceptable answer exists, with a certificate
  stopped        {"kind": "stopped", "reason": "budget" | "timeout" | "interrupted", "searched": n?, ...}
                                                              the method stopped before deciding; NEVER an
                                                              obstruction, never a failure of the demand
  error          {"kind": "error", "why": text}               the method failed to run

`judge(success, got, reference, check)` compares an outcome by the demand's success criterion and returns
{"verdict": pass | fail | inconclusive | error | not_comparable, "why": ...}:

  success = {"by": "equal"}         got and reference are both determinations (or both alternatives) with equal
                                    canonical values
  success = {"by": "check"}         got is a witness accepted by the caller-supplied check (a function
                                    check(input, witness) -> bool or {"ok": bool, "why": ...}); a reference is not
                                    needed and distinct witnesses can all pass
  success = {"by": "kind"}          got has the reference's kind and value (e.g. both certified obstructions)

A `stopped` outcome is `inconclusive` under every criterion.  An `obstruction` whose certificate does not show an
exhaustive search of the whole declared domain is judged `not_comparable` (an uncertified claim of impossibility).
"""
import json

KINDS = ("determination", "witness", "alternatives", "exclusion", "bound", "obstruction", "stopped", "error")
VERDICTS = ("pass", "fail", "inconclusive", "error", "not_comparable")


def canon(v):
    """Canonical JSON text of a value: key order and list order of `alternatives` do not matter."""
    return json.dumps(v, sort_keys=True, separators=(",", ":"))


def valid(o):
    if not isinstance(o, dict) or o.get("kind") not in KINDS:
        return f"an outcome is an object whose kind is one of {', '.join(KINDS)}"
    k = o["kind"]
    if k in ("determination", "witness", "exclusion") and "value" not in o:
        return f"a {k} needs a value"
    if k == "alternatives" and not isinstance(o.get("values"), list):
        return "alternatives need a list of values"
    if k == "bound" and "lower" not in o and "upper" not in o:
        return "a bound needs lower or upper"
    if k == "obstruction" and not isinstance(o.get("certificate"), dict):
        return "an obstruction needs a certificate"
    return None


def _count(v):
    return isinstance(v, int) and not isinstance(v, bool) and v > 0


def certified(o, reference=None):
    """Exhaustive over a non-empty declared domain; when the reference states its domain, the same domain."""
    c = o.get("certificate") or {}
    ok = c.get("exhaustive") is True and _count(c.get("domain")) and c.get("searched") == c.get("domain")
    rd = ((reference or {}).get("certificate") or {}).get("domain")
    return ok and (rd is None or rd == c.get("domain"))


def judge(success, got, reference=None, check=None, check_input=None):
    by = (success or {}).get("by", "equal")
    bad = valid(got)
    if bad:
        return {"verdict": "error", "why": f"malformed outcome: {bad}"}
    k = got["kind"]
    if k == "error":
        return {"verdict": "error", "why": got.get("why", "the method failed")}
    if k == "stopped":
        return {"verdict": "inconclusive", "why": f"the method stopped ({got.get('reason', 'unstated')}) before "
                                                   "deciding; this is not an obstruction and not a failure"}
    if k == "obstruction" and not certified(got, reference):
        return {"verdict": "not_comparable", "why": "an obstruction without a certificate of exhaustive search "
                                                     "over the whole declared (and the reference's) domain"}
    if by == "check":
        if k != "witness":
            rk = (reference or {}).get("kind")
            if k == "obstruction" and rk == "obstruction":
                return {"verdict": "pass", "why": "both certify that no acceptable answer exists"}
            if k == "obstruction" and rk == "witness":
                return {"verdict": "fail", "why": "claims no acceptable answer exists; the reference found one"}
            return {"verdict": "not_comparable", "why": f"the demand asks for a witness; got {k}"}
        if check is None:
            return {"verdict": "error", "why": "success by check, but no check was supplied"}
        try:
            r = check(check_input, got["value"])
        except Exception as e:              # the check could not judge this witness: an error, not a verdict
            return {"verdict": "error", "why": f"the check raised {type(e).__name__}: {e}"}
        ok, why = (r.get("ok"), r.get("why")) if isinstance(r, dict) else (bool(r), None)
        return {"verdict": "pass" if ok else "fail", "why": why or ("the check accepts this witness" if ok
                                                                     else "the check rejects this witness")}
    if reference is None:
        return {"verdict": "error", "why": "no reference outcome to compare with"}
    rk = reference.get("kind")
    if by == "kind" or k != "determination" or rk != "determination":
        if k != rk:
            return {"verdict": "fail", "why": f"got {k}, the reference gives {rk}"}
        if k == "alternatives":
            same = sorted(map(canon, got["values"])) == sorted(map(canon, reference["values"]))
        elif k == "bound":
            same = (got.get("lower"), got.get("upper")) == (reference.get("lower"), reference.get("upper"))
        elif k == "obstruction":
            same = True
        else:
            same = canon(got.get("value")) == canon(reference.get("value"))
        return {"verdict": "pass" if same else "fail", "why": "same kind and value" if same else "same kind, "
                                                                                                   "different value"}
    same = canon(got["value"]) == canon(reference["value"])
    return {"verdict": "pass" if same else "fail", "why": "equal to the reference" if same
            else "differs from the reference"}
