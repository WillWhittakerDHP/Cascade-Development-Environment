"""Function realization, independent of the SQL one and of the reference's representation: an adjacency map
x -> set of y, updated in place; counts are the sizes of the non-empty sets."""


def make(initial, limits):
    adj = {}
    for x, y in initial:
        adj.setdefault(x, set()).add(y)
    return adj


def apply(adj, op):
    if op[0] == "delete":
        _, x, y = op
        ys = adj.get(x)
        if ys is not None:
            ys.discard(y)
            if not ys:
                del adj[x]
    return adj


def observe(adj, query):
    return {"kind": "determination", "value": sorted([x, len(ys)] for x, ys in adj.items())}


def size(adj):
    return sum(len(ys) for ys in adj.values())
