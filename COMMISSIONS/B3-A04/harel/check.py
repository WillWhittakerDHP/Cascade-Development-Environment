#!/usr/bin/env python3
"""B3-A04 finite check, independent of Lean and of CascadeLab.

Re-derives by enumeration, from the hierarchy alone (not from the Lean encodings):

1. the Harel-Naamad legal configurations of Fig. 19's hierarchy are exactly the six
   {Y, A, D, a, d} with a in {B, C}, d in {E, F, G};
2. the label-ordered product meaning of Y under the tag model is the same six pairs, and their
   entry sets are pairwise distinct;
3. no disjoint model over a one-element domain gives Y a value;
4. beta (C -> B, guard in(G)) preserves legality; the unguarded variant on the same edge differs;
5. "after beta, in B?" does not factor through the A-mode and does factor through
   (A-mode, in(G)); every factoring view separates (C,G) from (C,E) and (C,F);
6. with A-evidence only, the present question is determined and the result question is not.

Run: python3 -I -B COMMISSIONS/B3-A04/harel/check.py
"""
from itertools import product

Y, A, D, B, C, E, F, G = range(8)
SUB = {Y: [A, D], A: [B, C], D: [E, F, G]}
COMP = {Y: {A: 0, D: 1}}  # A and D are unpartitioned


def sub(x):
    return SUB.get(x, [])


def partitioned(x):
    return len(set(COMP.get(x, {}).get(y, 0) for y in sub(x))) >= 2


def legal(S):
    if Y not in S:
        return False
    for x in S:
        if sub(x) and not partitioned(x) and sum(y in S for y in sub(x)) != 1:
            return False
        if partitioned(x) and not all(y in S for y in sub(x)):
            return False
    return all(y == Y or any(y in sub(x) for x in S) for y in S)


def meaning(x, mu):
    """Label-ordered meaning (Cascade's OrdMeans), written independently."""
    if not sub(x):
        return [("atom", d) for d in mu(x)]
    if partitioned(x):
        labels = []
        for y in sub(x):
            c = COMP[x][y]
            if c not in labels:
                labels.append(c)
        cols = [[v for y in sub(x) if COMP[x][y] == c for v in meaning(y, mu)] for c in labels]
        return [("tup", t) for t in product(*cols)]
    return [v for y in sub(x) for v in meaning(y, mu)]


def entries(v):
    return {v[1]} if v[0] == "atom" else set().union(*(entries(w) for w in v[1]))


def main():
    nodes = range(8)
    legals = [frozenset(S) for m in range(256) for S in [{x for x in nodes if m >> x & 1}] if legal(S)]
    expected = {frozenset({Y, A, D, a, d}) for a in (B, C) for d in (E, F, G)}
    assert set(legals) == expected and len(legals) == 6, legals
    print("1. legal configurations: 6, = {Y,A,D,a,d}")

    vals = meaning(Y, lambda x: [x])
    pairs = {tuple(w[1] for w in v[1]) for v in vals}
    assert pairs == {(a, d) for a in (B, C) for d in (E, F, G)} and len(vals) == 6
    ents = [frozenset(entries(v)) for v in vals]
    assert len(set(ents)) == 6
    assert {frozenset(S) & frozenset({B, C, E, F, G}) for S in legals} == set(ents)
    print("2. tag-model meaning of Y = 6 configurations; entry sets = basic configurations")

    atoms = [x for x in nodes if not sub(x)]
    for bits in product([False, True], repeat=len(atoms)):
        held = [a for a, b in zip(atoms, bits) if b]
        if len(held) > 1:
            continue  # violates disjointness over a one-element domain
        mu = lambda x, held=held: ["*"] if x in held else []
        assert meaning(Y, mu) == []
    print("3. every disjoint one-element model: Y means nothing")

    def fire(S, src, tgt, guard):
        if src in S and (guard is None or guard in S):
            return (S - {src}) | {tgt}, True
        return S, False

    for S in legals:
        assert legal(fire(S, C, B, G)[0])
    S_CE = frozenset({Y, A, D, C, E})
    assert fire(S_CE, C, B, G)[0] != fire(S_CE, C, B, None)[0]
    print("4. beta preserves legality; unguarded variant on the same edge differs at (C,E)")

    cfgs = [(a, d) for a in (B, C) for d in (E, F, G)]
    step = {c: (fire(frozenset({Y, A, D, *c}), C, B, G)) for c in cfgs}
    after_B = {c: B in step[c][0] for c in cfgs}

    def factors(view):
        table = {}
        for c in cfgs:
            k = view(c)
            if table.setdefault(k, after_B[c]) != after_B[c]:
                return False
        return True

    assert not factors(lambda c: c[0])
    assert factors(lambda c: (c[0], c[1] == G))
    # every partition of the six configurations through which the question factors
    # separates (C,G) from (C,E) and (C,F)
    def partitions(xs):
        if not xs:
            yield []
            return
        first, rest = xs[0], xs[1:]
        for p in partitions(rest):
            yield [[first]] + p
            for i in range(len(p)):
                yield p[:i] + [[first] + p[i]] + p[i + 1:]
    count = 0
    for p in partitions(cfgs):
        block = {c: i for i, b in enumerate(p) for c in b}
        if factors(lambda c: block[c]):
            count += 1
            assert block[(C, G)] != block[(C, E)] and block[(C, G)] != block[(C, F)]
    print(f"5. A-mode insufficient; (A-mode, in G) sufficient; {count} factoring partitions all separate (C,G)")

    fam = [c for c in cfgs if c[0] == C]
    assert {c[0] == C for c in fam} == {True}
    assert {after_B[c] for c in fam} == {True, False}
    assert {after_B[c] for c in fam if c[1] == G} == {True}
    assert {after_B[c] for c in fam if c[1] != G} == {False}
    print("6. A-evidence: present determined, result open; guard evidence settles it")


if __name__ == "__main__":
    main()
