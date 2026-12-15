"""Reference for counts-under-deletion: the explicit finite semantics, written to be obviously right.

The state is the set of pairs itself.  delete(x, y) removes the pair if it is there and changes nothing otherwise.
counts answers, for every x with at least one pair, how many pairs have that x: [[x, n], ...] sorted, n > 0.
"""


def make(initial, limits):
    return frozenset(tuple(p) for p in initial)


def apply(state, op):
    if op[0] != "delete":
        raise ValueError(f"unknown operation {op[0]!r}")
    return state - {(op[1], op[2])}


def observe(state, query):
    if query != "counts":
        return {"kind": "error", "why": f"unknown query {query!r}"}
    xs = sorted({x for x, _ in state})
    return {"kind": "determination", "value": [[x, sum(1 for a, _ in state if a == x)] for x in xs]}


def lawful(precondition, state, op):
    """'present': the deletion request names a pair that is in the family at that moment."""
    if precondition == "present":
        return (op[1], op[2]) in state
    raise ValueError(f"unknown precondition {precondition!r}")
