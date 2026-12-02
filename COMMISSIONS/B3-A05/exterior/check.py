#!/usr/bin/env python3
"""B3-A05 finite check, independent of Lean and of CascadeLab.

Re-derives the decisive comparisons of Drain.lean by enumerating the admitted family from the
local meanings, the organization and the two laws.  It does not read the Lean encodings.

Checks:
1. every hidden assignment is admitted; faulty ones included;
2. untested "no odor" leaves the trap seal and the whole open;
3. tested "no odor" settles the whole and the seal, leaves trap tolerance and vent open;
4. tested "odor" settles non-isolation, leaves which part fails open;
5. a misaligned test (charge on another occasion) does not settle the whole;
6. "isolates iff every part closed" fails; all-parts-acceptable implies isolation only for the
   outdoor vent organization;
7. no single-valued interface amalgamates the whole family: the kernel of any interface would
   have to equate the untested-quiet and tested-quiet exterior records, which glue to an
   inadmissible situation (checked as: some matching pair fails to glue for the natural fixture
   interface, and the charge relation is non-difunctional);
8. on the tested and untested subfamilies, the fixture interface amalgamates.

A second section re-derives the revised model of Redundant.lean (trap and check valve in series):
non-partwise whole, tested-quiet settles the whole while both series members stay open, a valve
observation resolves the seal, the detection-limit asymmetry, organization dependence, and the
later-occasion question settled only with the tolerance.

Run: python3 -I -B COMMISSIONS/B3-A05/exterior/check.py
"""
from itertools import product

DEPTHS = range(4)
PLUGS = ("seated", "loose")
VENTS = ("clear", "blocked")
SEWERS = ("charged", "quiet")
INSIDE = list(product(DEPTHS, PLUGS, VENTS, SEWERS))
OUTSIDE = list(product((False, True), (False, True)))  # (test, odor)


def passes(part, x):
    d, p, v, _ = x
    return {"trap": d == 0, "cleanout": p == "loose", "vent": v == "clear"}[part]


ORG_OUT = [["trap"], ["cleanout"]]
ORG_IN = [["trap"], ["cleanout"], ["vent"]]


def isolates(org, x):
    return all(any(not passes(p, x) for p in route) for route in org)


def gas(org, x):
    return x[3] == "charged" and not isolates(org, x)


def lawful(org, x, y):
    test, odor = y
    return odor == gas(org, x) and (not test or x[3] == "charged")


def fam(org, pred=lambda x, y: True):
    return [(x, y) for x in INSIDE for y in OUTSIDE if lawful(org, x, y) and pred(x, y)]


def field(F, q):
    return {q(x, y) for x, y in F}


trap_sealed = lambda x, y: x[0] != 0
trap_ok = lambda x, y: x[0] >= 2
whole = lambda x, y: isolates(ORG_OUT, x)
part_ok = lambda x: x[0] >= 2 and x[1] == "seated" and x[2] == "clear"

# 1
assert all(any(lawful(ORG_OUT, x, y) for y in OUTSIDE) for x in INSIDE)
assert any(not part_ok(x) for x, _ in fam(ORG_OUT))

# 2
E0 = fam(ORG_OUT, lambda x, y: y == (False, False))
assert field(E0, trap_sealed) == {True, False} and field(E0, whole) == {True, False}

# 3
E1 = fam(ORG_OUT, lambda x, y: y == (True, False))
assert field(E1, whole) == {True} and field(E1, trap_sealed) == {True}
assert field(E1, trap_ok) == {True, False} and field(E1, lambda x, y: x[2]) == set(VENTS)

# 4
E2 = fam(ORG_OUT, lambda x, y: y == (True, True))
assert field(E2, whole) == {False}
assert field(E2, trap_sealed) == {True, False} and field(E2, lambda x, y: x[1]) == set(PLUGS)

# 5 misaligned: sewer at reading occasion free; charge constrains another occasion's sewer
mis = [(x, sa) for x in INSIDE for sa in SEWERS
       if (not gas(ORG_OUT, x)) and sa == "charged"]  # test=True, odor=False
assert {isolates(ORG_OUT, x) for x, _ in mis} == {True, False}

# 5b detection limit: odor only implies gas; a tested negative no longer settles the whole
lim = [x for x in INSIDE if x[3] == "charged"]  # tested, no odor: any charged x is admitted
assert {isolates(ORG_OUT, x) for x in lim} == {True, False}
assert {isolates(ORG_OUT, x) for x in INSIDE if x[3] == "charged" and gas(ORG_OUT, x)} == {False}

# 6
assert any(isolates(ORG_OUT, x) and not all(not passes(p, x) for p in ("trap", "cleanout", "vent"))
           for x in INSIDE)
assert all(isolates(ORG_OUT, x) for x in INSIDE if part_ok(x))
assert any(part_ok(x) and not isolates(ORG_IN, x) for x in INSIDE)

# 7 obstruction on the whole family, for the fixture interface and in general
G = fam(ORG_OUT)
ins = {x for x, _ in G}
outs = {y for _, y in G}
bad = [(x, y2) for (x, y1) in G for (x2, y2) in G
       if gas(ORG_OUT, x) == y2[1] and not lawful(ORG_OUT, x, y2)]
assert bad, "fixture interface should fail to amalgamate"
# any single-valued interface: compat forces kappa((F,F)) = iota(x) = kappa((T,F)) via x charged
# and isolated; then quiet-x with (T,F) must glue but is inadmissible.
xq = (0, "seated", "clear", "quiet")
xc = (2, "seated", "clear", "charged")
assert lawful(ORG_OUT, xq, (False, False)) and lawful(ORG_OUT, xc, (False, False))
assert lawful(ORG_OUT, xc, (True, False)) and not lawful(ORG_OUT, xq, (True, False))
K = lambda t, s: (not t) or s
assert K(1, 1) and K(0, 1) and K(0, 0) and not K(1, 0)  # x=1,x'=0,y=1,y'=0 breaks difunctionality

# 8 subfamilies amalgamate along the fixture value
for t in (False, True):
    Gt = [(x, y) for x, y in G if y[0] == t]
    for (x, _y) in Gt:
        for (_x2, y2) in Gt:
            if gas(ORG_OUT, x) == y2[1]:
                assert lawful(ORG_OUT, x, y2)

# ---------------------------------------------------------------------------------------------
# Revised model (Redundant.lean): trap and check valve in series, cleanout parallel.
CHECKS = ("closes", "stuck")
R_INSIDE = list(product(DEPTHS, CHECKS, PLUGS, VENTS, SEWERS))


def r_passes(part, x):
    d, c, p, v, _ = x
    return {"trap": d == 0, "check": c == "stuck", "cleanout": p == "loose",
            "vent": v == "clear"}[part]


R_OUT = [["trap", "check"], ["cleanout"]]
R_IN = R_OUT + [["vent"]]


def r_iso(org, x):
    return all(any(not r_passes(p, x) for p in route) for route in org)


def r_gas(org, x):
    return x[4] == "charged" and not r_iso(org, x)


def r_lawful(x, y, exact=True):
    test, odor = y
    read = (odor == r_gas(R_OUT, x)) if exact else ((not odor) or r_gas(R_OUT, x))
    return read and (not test or x[4] == "charged")


def r_field(rec, q, extra=lambda x: True, exact=True):
    return {q(x) for x in R_INSIDE if r_lawful(x, rec, exact) and extra(x)}


iso = lambda x: r_iso(R_OUT, x)
sealed = lambda x: x[0] != 0
# non-partwise: a partwise conjunction is closed under taking coordinates from two true points
t1, t2 = (0, "closes", "seated", "clear", "quiet"), (2, "stuck", "seated", "clear", "quiet")
assert iso(t1) and iso(t2) and not iso((0, "stuck", "seated", "clear", "quiet"))
# untested quiet
assert r_field((False, False), sealed) == {True, False} and r_field((False, False), iso) == {True, False}
# tested quiet
assert r_field((True, False), iso) == {True}
assert r_field((True, False), lambda x: sealed(x) or x[1] == "closes") == {True}
assert r_field((True, False), lambda x: x[2]) == {"seated"}
assert r_field((True, False), sealed) == {True, False}
assert r_field((True, False), lambda x: x[1]) == set(CHECKS)
assert r_field((True, False), lambda x: x[0] >= 2) == {True, False}
# tested odor
assert r_field((True, True), iso) == {False}
for q in (sealed, lambda x: x[1], lambda x: x[2]):
    assert len(r_field((True, True), q)) == 2
# further observation of the valve
assert r_field((True, False), sealed, lambda x: x[1] == "closes") == {True, False}
assert r_field((True, False), sealed, lambda x: x[1] == "stuck") == {True}
# detection limit asymmetry
assert r_field((True, False), iso, exact=False) == {True, False}
assert r_field((True, True), iso, exact=False) == {False}
# all-parts and organization
r_ok = lambda x: x[0] >= 2 and x[1] == "closes" and x[2] == "seated" and x[3] == "clear"
assert all(iso(x) for x in R_INSIDE if r_ok(x))
assert any(r_ok(x) and not r_iso(R_IN, x) for x in R_INSIDE)
assert any(iso(x) and any(r_passes(p, x) for p in ("trap", "check", "cleanout")) for x in R_INSIDE)
# later occasion: loss of at most one unit
later = [(x, db) for x in R_INSIDE for db in DEPTHS
         if r_lawful(x, (True, False)) and db <= x[0] <= db + 1]
assert {iso(x) for x, _ in later} == {True}
iso_b = lambda x, db: iso((db,) + x[1:])
assert {iso_b(x, db) for x, db in later} == {True, False}
assert {iso_b(x, db) for x, db in later if x[0] >= 2} == {True}

print("B3-A05 check: all assertions passed;",
      f"first model |Γ|={len(G)}; revised inside={len(R_INSIDE)}")
