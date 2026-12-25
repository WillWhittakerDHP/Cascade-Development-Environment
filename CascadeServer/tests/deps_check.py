#!/usr/bin/env python3
"""Known-answer fixtures and the extractor cross-check for e2e step `deps` (decision sheet B1, 6 Dec 2026).

usage (stdin is a REST reply, {"ok":…, "result":…}):
  deps_check.py builds                      < status reply        → verified builds, ordinary build last
  deps_check.py fixtures                                          → fixture ids, one per line
  deps_check.py request FIXTURE BUILD                             → the trace_dependencies request body
  deps_check.py label FIXTURE                                     → what the fixture checks
  deps_check.py expect FIXTURE              < trace reply         → exit 0 when the known answer is present
  deps_check.py lab-args FIXTURE                                  → the `cascadelab dir` arguments, JSON
  deps_check.py cross FIXTURE GATEWAY.json LAB.json               → exit 0 when the two extractors agree
  deps_check.py whole                                             → fixtures that ask a whole-library question
  deps_check.py pair FIXTURE INDEX.json PROBE.json                → exit 0 when the served index (answered_from
                                                                    "index") and the probe give the same answer

The fixtures are declarations of Cascade 1.0.0 and 1.0.1. When a release renames them, update FIXTURES (the release
runbook says so). The cross-check compares the gateway probe with CascadeLab's DeclTrace, which are independent
implementations; a disagreement fails e2e. Both are restricted to Cascade's own declarations. DeclTrace does not
expand matchers (`T.match_n`), so a gateway reference reached only through a matcher, and the matcher names
DeclTrace reports, are set aside on each side; nothing else is.
"""
import json
import re
import sys

FIXTURES = {
    "uses-aux": {
        "label": "uses: a lemma used only inside a recursive proof's generated _f",
        "request": {"name": "Cascade.DescriptionCount.choice_count_interval"},
        "expect": lambda r: r["complete"] and r["value"] == "proof term" and any(
            x["name"] == "Cascade.DescriptionCount.cntR_mono" and x["in_value"] and x.get("via")
            for x in r["direct_references"]),
        "lab": ["dir", "uses", "Cascade.DescriptionCount.choice_count_interval", "--limit", "500"],
    },
    "uses-opaque": {
        "label": "uses: an opaque constant's value",
        "request": {"name": "Audit.hidden"},
        "expect": lambda r: r["complete"] and r["value"] == "opaque value" and any(
            x["name"] == "Cascade.Answer.mentioned_agree" and x["in_value"] for x in r["direct_references"]),
        "lab": ["dir", "uses", "Audit.hidden", "--limit", "500"],
    },
    "uses-private": {
        "label": "uses: a private lemma in a proof, named",
        "request": {"name": "Cascade.FinHigraph.walkLen_of_rankF"},
        "expect": lambda r: r["complete"] and any(
            x.get("private") and x["user_name"] == "Cascade.FinHigraph.foldr_max_witness"
            for x in r["direct_references"]),
        "lab": ["dir", "uses", "Cascade.FinHigraph.walkLen_of_rankF", "--limit", "500"],
    },
    "usedby-proof": {
        "label": "used_by: a proof-level user (the defect answered [])",
        "request": {"name": "Cascade.DescriptionCount.cntR_mono", "direction": "used_by"},
        "expect": lambda r: any(h["name"] == "Cascade.DescriptionCount.choice_count_interval" and h["in_value"]
                                for h in r["used_by"]),
        "lab": ["dir", "used-by", "Cascade.DescriptionCount.cntR_mono", "--limit", "500"],
    },
    "usedby-transitive": {
        "label": "used_by transitive: a user through an opaque intermediary, with distance and path",
        "request": {"name": "Cascade.Answer.mentioned_agree", "direction": "used_by", "transitive": True,
                    "limit": 2000},
        "expect": lambda r: any(h["name"] == "Audit.opaqueAgree" and h["distance"] == 2 and
                                h["through"] == "Audit.hidden" for h in r["used_by"]),
    },
    "uses-transitive": {
        "label": "uses transitive: an indirect lemma at its distance",
        "request": {"name": "Cascade.DescriptionCount.intervalCounts_exact", "transitive": True, "limit": 2000},
        "expect": lambda r: r["complete"] and any(x["name"] == "Cascade.DescriptionCount.cntR_mono" and
                                                  x["distance"] == 3 for x in r["reached"]),
    },
}

MATCHER = re.compile(r"(^|\.)match_\d+(_\d+)?$")


PRIVATE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")


def own_name(name):
    """A Cascade-own declaration name, private names by their user name (DeclTrace before CascadeLab 1.12.0 wrote
    "private:<user name>"; since then, the constant's own name)."""
    if name.startswith("private:"):
        return name[len("private:"):]
    m = PRIVATE.match(name)
    return m.group(2) if m else name


def gateway_set(r, through_matchers=True):
    if "direct_references" in r:
        out = set()
        for x in r["direct_references"]:
            if not str(x.get("package", "")).startswith("cascade"):
                continue
            if not through_matchers and any(MATCHER.search(v) for v in x.get("via", [])):
                continue                      # reached through a matcher, which DeclTrace before 1.12.0 did not expand
            out.add(x.get("user_name") or x["name"])
        return out
    return {own_name(h["name"]) for h in r["used_by"]}


def lab_set(d):
    names = (d.get("type_refs", []) + d.get("value_refs", [])) if "value_refs" in d or "type_refs" in d \
        else [h["name"] for h in d.get("used_by", [])]
    return {own_name(n) for n in names if not MATCHER.search(n)}


def main(argv):
    cmd = argv[1]
    if cmd == "builds":
        d = json.load(sys.stdin)
        c = d["result"]["cascade"]
        ordinary = c["ordinary_build"]
        ok = [b for b, v in c["builds"].items() if v.get("server_status") == "verified-build"]
        print(" ".join(sorted(b for b in ok if b != ordinary) + [ordinary]))
        return 0
    if cmd == "fixtures":
        print("\n".join(FIXTURES))
        return 0
    if cmd == "whole":
        print("\n".join(k for k, f in FIXTURES.items()
                        if f["request"].get("direction") == "used_by" or f["request"].get("transitive")))
        return 0
    f = FIXTURES[argv[2]]
    if cmd == "request":
        print(json.dumps({**f["request"], "build": argv[3]}))
        return 0
    if cmd == "label":
        print(f["label"])
        return 0
    if cmd == "request-probe":
        print(json.dumps({**f["request"], "build": argv[3], "method": "probe", "limit": 5000}))
        return 0
    if cmd == "request-index":
        print(json.dumps({**f["request"], "build": argv[3], "method": "index", "limit": 5000}))
        return 0
    if cmd == "pair":
        a, b = json.load(open(argv[3])), json.load(open(argv[4]))
        if not (a.get("ok") and b.get("ok")):
            print("one side failed: " + str(a.get("error") or b.get("error"))[:400])
            return 1
        ra, rb = a["result"], b["result"]
        if ra.get("answered_from") != "index" or rb.get("answered_from") != "probe":
            print(f"answered_from {ra.get('answered_from')} / {rb.get('answered_from')}; index: {ra.get('index')}")
            return 1
        key = "used_by" if "used_by" in ra else "reached"
        sig = lambda r: {(h["name"], h.get("in_type"), h.get("in_value"), h.get("distance")) for h in r[key]}
        if ra.get("truncated") or rb.get("truncated"):
            print("truncated; raise the limit")
            return 1
        if sig(ra) != sig(rb):
            print(f"index only: {sorted(sig(ra) - sig(rb))[:10]}; probe only: {sorted(sig(rb) - sig(ra))[:10]}")
            return 1
        print(f"agree on {len(sig(ra))} results")
        return 0
    if cmd == "lab-args":
        print(json.dumps(f.get("lab") or []))
        return 0
    if cmd == "expect":
        d = json.load(sys.stdin)
        if not d.get("ok"):
            print(str(d.get("error"))[:600])
            return 1
        try:
            return 0 if f["expect"](d["result"]) else 1
        except (KeyError, TypeError) as e:
            print(f"reply lacks {e}")
            return 1
    if cmd == "cross":
        g = json.load(open(argv[3]))
        lab = json.load(open(argv[4]))
        if not g.get("ok"):
            print(f"the gateway failed to answer: {str(g.get('error'))[:300]}")
            return 1
        if not lab.get("ok") or lab["result"]["job"]["exit"]:
            r = lab.get("result") or {}
            print(f"CascadeLab failed to answer: {str(lab.get('error') or r.get('stderr_tail') or r.get('stdout'))[:300]}")
            return 1
        ls = lab_set(json.loads(lab["result"]["stdout"]))
        # CascadeLab 1.12.0's DeclTrace looks through matchers as the gateway does; earlier ones did not
        gs = gateway_set(g["result"])
        if gs != ls and gateway_set(g["result"], through_matchers=False) == ls:
            gs = ls
        if gs != ls:
            print(f"gateway only: {sorted(gs - ls)[:20]}; DeclTrace only: {sorted(ls - gs)[:20]}")
            return 1
        print(f"agree on {len(gs)} declarations")
        return 0
    raise SystemExit(f"unknown command {cmd}")


if __name__ == "__main__":
    sys.exit(main(sys.argv))
