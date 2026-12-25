"""Compare N's full replies with the independent oracle, logging every projection explicitly.

Comparable fields (N CLI default/strict mode vs oracle):
  polar answer     outcome + full possible-answer set (N `underdetermined.possible`, `determined.answer`)
  which answer     per declared description, in index order: outcome + possible set
  invalid refusal  N `refusal.invalid.decline.reason` (malformed/outOfScope) vs oracle validation class
Fields N has and the oracle does not (never compared, always preserved raw): route label,
allDeclined route list with reasons, policy, timings.  An N `allDeclined` refusal (e.g. allowance)
is compared to nothing: it is a refusal, and the oracle answer is recorded beside it.
Oracle `resource` (cap) is compared to nothing.  Every comparison returns `projection` naming
what was projected away.
"""


def _n_poss(ans):
    o = ans.get("outcome")
    if o == "determined":
        return o, [ans["answer"]]
    if o == "underdetermined":
        return o, sorted(ans["possible"])
    if o == "noAdmissible":
        return o, []
    return o, None


def compare(n_reply, o_reply):
    proj = ["route", "policy", "ns_parse", "ns_ask"]
    res = {"projection": proj, "n_class": n_reply.get("class"), "oracle_class": o_reply.get("class")}
    nc, oc = n_reply.get("class"), o_reply.get("class")
    if nc == "parser_boundary":
        res.update(status="not_compared", why="N parser boundary: question never reached a setting")
        return res
    if oc == "resource":
        res.update(status="not_compared", why="oracle cap reached (resource, not an answer)")
        return res
    if nc == "refusal" and n_reply.get("kind") == "allDeclined":
        res.update(status="not_compared", why="N refused (allDeclined); refusal reasons preserved",
                   tried=n_reply.get("tried"))
        return res
    if nc == "refusal" and n_reply.get("kind") == "invalid":
        nreason = (n_reply.get("decline") or {}).get("reason")
        if oc == "refusal":
            ok = nreason == o_reply.get("decline")
            res.update(status="agree" if ok else "disagree", n=nreason, oracle=o_reply.get("decline"),
                       field="invalid.decline.reason")
        else:
            res.update(status="disagree", n=f"invalid/{nreason}", oracle=oc, field="class")
        return res
    if nc == "answer" and oc == "answer":
        if n_reply.get("setting") != o_reply.get("setting"):
            res.update(status="disagree", field="setting")
            return res
        if n_reply["setting"] == "polar":
            no, npos = _n_poss(n_reply["answer"])
            ok = (no == o_reply["outcome"] and npos == o_reply["possible"])
            res.update(status="agree" if ok else "disagree", field="polar.outcome+possible",
                       n={"outcome": no, "possible": npos},
                       oracle={"outcome": o_reply["outcome"], "possible": o_reply["possible"]},
                       oracle_witnesses=o_reply.get("witnesses"))
            return res
        nst = n_reply["answer"]
        ost = o_reply["status"]
        diffs = []
        if [e["description"] for e in nst] != [e["description"] for e in ost]:
            diffs.append({"field": "which.description_order",
                          "n": [e["description"] for e in nst], "oracle": [e["description"] for e in ost]})
        for ne, oe in zip(nst, ost):
            no, npos = _n_poss(ne["status"])
            if (no, npos) != (oe["outcome"], oe["possible"]):
                diffs.append({"description": ne["description"], "n": {"outcome": no, "possible": npos},
                              "oracle": {"outcome": oe["outcome"], "possible": oe["possible"]}})
        res.update(status="agree" if not diffs else "disagree", field="which.status[*]", diffs=diffs)
        return res
    res.update(status="disagree", field="class", n=nc, oracle=oc)
    return res
