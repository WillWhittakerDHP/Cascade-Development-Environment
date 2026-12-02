"""Finite binary relations: explicit sets, closure, image/pushforward, grouping of records.

Generic, independently organized primitives for Book II-style bounded checks (supplied
connections, incidence, redescription).  Generalized from the recovered `finite_checks*.py` and
`record_determines_reach.py` (Second Draft return): explicit-set operations on one side and bitset
reachability on the other, so the two can check each other.  Nothing here adds adjacency or closure
to a supplied relation unless the caller asks for that operation by name; results always say which
operation produced them.
"""
import itertools


def compose(R, S):
    return {(a, c) for (a, b) in R for (b2, c) in S if b == b2}


def _check_domain(R, carrier):
    """Pairs must lie in carrier × carrier (CL-02 critique m9: no negative-index aliasing, no silent drops)."""
    cs = set(carrier)
    bad = [p for p in R if p[0] not in cs or p[1] not in cs]
    if bad:
        raise ValueError(f"relation pairs outside the carrier: {sorted(bad)[:5]}")


def refl_trans_closure_sets(R, carrier):
    """Explicit fixed point (transparent)."""
    _check_domain(R, carrier)
    C = {(x, x) for x in carrier} | set(R)
    while True:
        N = C | compose(C, C)
        if N == C:
            return C
        C = N


def refl_trans_closure_bits(R, n):
    """Bitset Warshall over 0..n-1 (independent organization)."""
    _check_domain(R, range(n))
    m = [1 << i for i in range(n)]
    for (a, b) in R:
        m[a] |= 1 << b
    for k in range(n):
        for i in range(n):
            if m[i] >> k & 1:
                m[i] |= m[k]
    return {(i, j) for i in range(n) for j in range(n) if m[i] >> j & 1}


def image(f, R):
    """Pushforward of a relation along a map (dict)."""
    return {(f[a], f[b]) for (a, b) in R}


def preimage_classes(f, carrier):
    cls = {}
    for x in carrier:
        cls.setdefault(f[x], []).append(x)
    return cls


def all_relations(carrier, reflexive=None, cap=1 << 16):
    """Every binary relation on a small carrier (optionally forcing/forbidding the diagonal)."""
    pairs = [(a, b) for a in carrier for b in carrier]
    if reflexive is not None:
        pairs = [p for p in pairs if p[0] != p[1]]
    if 2 ** len(pairs) > cap:
        raise OverflowError(f"2^{len(pairs)} relations exceed cap {cap}")
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        R = {p for p, b in zip(pairs, bits) if b}
        if reflexive:
            R |= {(x, x) for x in carrier}
        yield R


def determined_by(records, fine_value):
    """Group objects by a coarse record; report whether the fine value is constant on each group.

    records: {obj: hashable record}; fine_value: {obj: value}.  Returns (determined, witness pair).
    """
    seen = {}
    for o, r in records.items():
        if r in seen and fine_value[seen[r]] != fine_value[o]:
            return False, (seen[r], o)
        seen.setdefault(r, o)
    return True, None
