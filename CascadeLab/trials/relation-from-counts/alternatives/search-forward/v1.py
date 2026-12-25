"""search-forward: enumerate subsets of xs x ys smallest first, cells in increasing order,
honouring limits["budget"] (the number of subsets it may examine).  Returns the first acceptable family (a witness;
a different one from its rival's when several exist), a certified obstruction after examining every subset, or a
stopped outcome when the budget runs out first: never an obstruction it has not earned."""
import itertools


def make(initial, limits):
    return {"req": initial, "budget": (limits or {}).get("budget")}


def apply(state, op):
    raise ValueError("no operations")


def _counts(rows, i):
    c = {}
    for r in rows:
        c[r[i]] = c.get(r[i], 0) + 1
    return sorted([k, n] for k, n in c.items())


def observe(state, query):
    req, budget = state["req"], state["budget"]
    cells = [[x, y] for x in req["xs"] for y in req["ys"]]
    sizes = range(len(cells) + 1)
    want = (sorted(map(list, req["by_x"])), sorted(map(list, req["by_y"])))
    n = 0
    for k in sizes:
        for combo in itertools.combinations(cells, k):
            if budget is not None and n >= budget:
                return {"kind": "stopped", "reason": "budget", "searched": n, "domain": 2 ** len(cells)}
            n += 1
            if (_counts(combo, 0), _counts(combo, 1)) == want:
                return {"kind": "witness", "value": sorted(list(r) for r in combo)}
    return {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": n, "domain": 2 ** len(cells)}}
