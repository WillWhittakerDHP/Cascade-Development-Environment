"""counts-only v1: DELIBERATELY FAILING SHORTCUT.  Keeps only the count at each x.  delete(x, y) is given only the
request, not whether (x, y) was present, and it has no way to reread the source, so it decrements the count at x
unconditionally.  Right whenever the pair was present; wrong when it was not (e.g. the crossed family)."""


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
