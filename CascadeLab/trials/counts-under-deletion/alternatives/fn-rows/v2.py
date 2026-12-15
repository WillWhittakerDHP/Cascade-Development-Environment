"""fn-rows@2: a flat set of pairs plus a maintained count by x. A deletion decrements the count only when the
pair was actually in the set, so the counts stay exact for deletions of absent pairs."""


def make(initial, limits):
    pairs = set()
    counts = {}
    for x, y in initial:
        if (x, y) not in pairs:
            pairs.add((x, y))
            counts[x] = counts.get(x, 0) + 1
    return {"pairs": pairs, "counts": counts}


def apply(state, op):
    if op[0] == "delete":
        _, x, y = op
        if (x, y) in state["pairs"]:
            state["pairs"].discard((x, y))
            n = state["counts"][x] - 1
            if n:
                state["counts"][x] = n
            else:
                del state["counts"][x]
    return state


def observe(state, query):
    return {"kind": "determination", "value": sorted([x, n] for x, n in state["counts"].items())}


def size(state):
    return len(state["pairs"]) + len(state["counts"])
