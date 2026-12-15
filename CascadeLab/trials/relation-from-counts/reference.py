"""Reference for relation-from-counts: exhaustive search over every subset of xs x ys, in a fixed order, ignoring
any budget.  Returns the first acceptable family as a witness, or a certified obstruction when none exists."""
import itertools
from collections import Counter


def make(initial, limits):
    return initial


def apply(state, op):
    raise ValueError("relation-from-counts has no operations")


def observe(req, query):
    cells = [[x, y] for x in req["xs"] for y in req["ys"]]
    want = (sorted(map(list, req["by_x"])), sorted(map(list, req["by_y"])))
    n = 0
    for k in range(len(cells) + 1):
        for combo in itertools.combinations(cells, k):
            n += 1
            got = (sorted([a, c] for a, c in Counter(r[0] for r in combo).items()),
                   sorted([b, c] for b, c in Counter(r[1] for r in combo).items()))
            if got == want:
                return {"kind": "witness", "value": [list(r) for r in combo]}
    return {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": n, "domain": 2 ** len(cells),
                                                   "method": "every subset of xs x ys"}}
