"""counts-only v2: v1's update rule, NARROWED to the demand counts-after-present-deletions.  Nothing in the code
changed: what changed is the promise.  The caller guarantees each deletion names a present pair; the updater is still
given only the request.  Under that promise the unconditional decrement is exact (grounds/CountsDelete.lean proves it
for a Lean model of this rule).  Against the original demand v1 stays the record of the failure (witness: the family
{(0, 1)} and the request delete (0, 0))."""


def make(initial, limits):
    n = {}
    for x, _ in initial:
        n[x] = n.get(x, 0) + 1
    return n


def apply(n, op):
    if op[0] == "delete":
        n[op[1]] = n.get(op[1], 0) - 1
    return n


def observe(n, query):
    return {"kind": "determination", "value": sorted([x, c] for x, c in n.items() if c > 0)}


def size(n):
    return len(n)
