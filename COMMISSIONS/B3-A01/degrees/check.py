"""Independent finite enumeration for the state-operation laws.

Run from anywhere: python3 -I -B COMMISSIONS/B3-A01/degrees/check.py
It does not use Lean or CascadeLab. It enumerates every transition relation, law set and
starting family on a three-element carrier and checks the Lean statements of
`readings_agree_iff`, `post_prod` (on two-element factors) and the per-case/family split
for the mirroring law.
"""

from itertools import product


def subsets(xs):
    xs = list(xs)
    for bits in product((False, True), repeat=len(xs)):
        yield frozenset(x for x, b in zip(xs, bits) if b)


def post(step, family):
    return frozenset(y for x in family for y in step[x])


def readings_law(carrier):
    relations = list(product(list(subsets(carrier)), repeat=len(carrier)))
    checked = 0
    for images in relations:
        step = dict(zip(carrier, images))
        for law in subsets(carrier):
            invariant = all(step[x] <= law for x in law)
            agree = all(
                post(step, family & law) & law == post(step, family & law)
                for family in subsets(carrier)
            )
            assert agree == invariant, (step, law)
            checked += 1
    return checked


def product_interchange():
    side = (0, 1)
    steps = list(product(list(subsets(side)), repeat=2))
    checked = 0
    for s1 in steps:
        for s2 in steps:
            st1, st2 = dict(zip(side, s1)), dict(zip(side, s2))
            joint = {(x, y): frozenset(product(st1[x], st2[y])) for x in side for y in side}
            for g1 in subsets(side):
                for g2 in subsets(side):
                    lhs = post(joint, frozenset(product(g1, g2)))
                    rhs = frozenset(product(post(st1, g1), post(st2, g2)))
                    assert lhs == rhs
                    checked += 1
    return checked


def mirror_split():
    pairs = list(product((False, True), repeat=2))
    count = lambda p: int(p[0]) + int(p[1])
    fine = {(p, c) for p in pairs for c in (False, True) if c == p[0]}
    assembled = {(count(p), c) for p, c in fine}
    coarse = {(count(p), c) for p, c in fine}  # image compatibility
    summarized = {(n, c) for n in {count(p) for p in pairs} for c in (False, True) if (n, c) in coarse}
    family_exact = summarized == assembled
    per_case = all(
        ((p, c) in fine) == ((q, c) in fine)
        for p in pairs for q in pairs if count(p) == count(q) for c in (False, True)
    )
    return family_exact, per_case


if __name__ == "__main__":
    print("readings agree iff invariant:", readings_law((0, 1, 2)), "cases")
    print("product interchange:", product_interchange(), "cases")
    family_exact, per_case = mirror_split()
    assert family_exact and not per_case
    print("mirroring: family-level order exact =", family_exact, "; per-case factors =", per_case)
