"""Independent finite enumeration for B3-A02 (no Lean, no Lab).

Run from the repository root:  python3 -I -B COMMISSIONS/B3-A02/attribution/check.py

Each block re-derives, by brute force over small carriers, a claim proved in Designation.lean.
"""
from itertools import product

B = (False, True)
fails = []


def check(name, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + name + (f"  [{detail}]" if detail else ""))
    if not ok:
        fails.append(name)


# 1. Native blindness: designation of slot 0 in {None, 1, 2}, existence of 1 and 2.
def native_ref(desig, ex):
    return desig if desig is not None and ex[desig] else None

cases = [(d, {1: e1, 2: e2}) for d in (None, 1, 2) for e1 in B for e2 in B]
classes = {}
for d, ex in cases:
    classes.setdefault((native_ref(d, ex), ex[1], ex[2]), set()).add(d)
merged = sum(1 for v in classes.values() if len(v) > 1)
check("native blindness: cases with different designations share a native world",
      merged > 0 and all(native_ref(d, ex) is None or len(classes[(native_ref(d, ex), ex[1], ex[2])]) == 1
                         for d, ex in cases),
      f"{len(cases)} cases, {len(classes)} native worlds, {merged} merged classes")

# 2. Policy polarity on coupled worlds.  Description d0 -> {1, None}, d1 -> {2, None}.
def coupled(ref, ex, pres):
    for d, k in ((0, 1), (1, 2)):
        b = ref[d]
        if b is not None and (b != k or not ex[b] or not pres[b]):
            return False
        if ex[k] and b is None:
            return False
    return True

def holds(policy, ref, pres, d, claim):
    b = ref[d]
    if policy == "record":
        return True
    if policy == "ifDenotes":
        return b is None or pres[b] == claim
    return b is not None and pres[b] == claim

worlds = []
for r0, r1, e1, e2, p1, p2 in product((1, None), (2, None), B, B, B, B):
    ref, ex, pres = {0: r0, 1: r1}, {1: e1, 2: e2}, {1: p1, 2: p2}
    if coupled(ref, ex, pres):
        worlds.append((ref, ex, pres))
pres_ok = {p: all(holds(p, r, pr, 0, True) == e[1] for r, e, pr in worlds) for p in ("record", "ifDenotes", "strict")}
abs_ok = {p: all(holds(p, r, pr, 1, False) == (not e[2]) for r, e, pr in worlds) for p in ("record", "ifDenotes", "strict")}
check("presence claim has its effect only under strict", pres_ok == {"record": False, "ifDenotes": False, "strict": True}, str(pres_ok))
check("absence claim has its effect only under ifDenotes", abs_ok == {"record": False, "ifDenotes": True, "strict": False}, str(abs_ok))
check("absence claim under strict admits no coupled world",
      not any(holds("strict", r, pr, 1, False) for r, e, pr in worlds), f"{len(worlds)} coupled worlds")

# 3. Four-way correspondence and role separation, all claim lists up to length 3.
claims = [(role, v) for role in ("intended", "observed") for v in B]
n_lists = flat_ok = sep_ok = 0
for n in range(4):
    for xs in product(claims, repeat=n):
        n_lists += 1
        flat_fam = [(e, s) for e, s in product(B, B) if all(e == v for _, v in xs)]
        told_t, told_f = any(v for _, v in xs), any(not v for _, v in xs)
        predicted_flat = {e for e in B if not (told_t and not e) and not (told_f and e)}
        flat_ok += {e for e, _ in flat_fam} == predicted_flat
        fam = [(e, s) for e, s in product(B, B)
               if all((e if r == "observed" else s) == v for r, v in xs)]
        consistent = len({v for r, v in xs if r == "intended"}) <= 1
        predicted = {e for e in B if all(v == e for r, v in xs if r == "observed")}
        sep_ok += (not consistent) or {e for e, _ in fam} == predicted
check("flat field = values consistent with every claim", flat_ok == n_lists, f"{n_lists} lists")
check("separated field = values consistent with observed claims", sep_ok == n_lists, f"{n_lists} lists")
told = lambda xs: (any(v for _, v in xs), any(not v for _, v in xs))
statuses = {}
for n in range(4):
    for xs in product(claims, repeat=n):
        statuses.setdefault(told(xs), set()).add(frozenset(e for e in B if all(v == e for _, v in xs)))
check("Belnap status determines the flat field: both -> empty, neither -> open",
      statuses == {(False, False): {frozenset(B)}, (True, False): {frozenset({True})},
                   (False, True): {frozenset({False})}, (True, True): {frozenset()}})

# 4. Withdrawal: sources {0,1}, observed absence/presence claims; lists up to length 3.
src_claims = [(s, v) for s in (0, 1) for v in B]
def fam_of(xs):
    return frozenset(e for e in B if all(v == e for _, v in xs))
def via_support(xs, s):
    supp = {}
    for s2, v in xs:
        supp.setdefault(v, set()).add(s2)
    return frozenset(e for e in B if all(v == e for v, ss in supp.items() if ss - {s}))
lists = [xs for n in range(4) for xs in product(src_claims, repeat=n)]
support_ok = all(fam_of([x for x in xs if x[0] != s]) == via_support(xs, s) for xs in lists for s in (0, 1))
check("withdrawal computed from the source-support summary", support_ok, f"{len(lists)} lists x 2 sources")
collisions = [(a, b) for a in lists for b in lists
              if fam_of(a) == fam_of(b) and fam_of([x for x in a if x[0] != 0]) != fam_of([x for x in b if x[0] != 0])]
content = lambda xs: frozenset(v for _, v in xs)
content_coll = [(a, b) for a, b in collisions if content(a) == content(b)]
check("equal admitted families with different withdrawals exist", len(collisions) > 0, f"{len(collisions)} ordered pairs")
check("equal content catalogues with different withdrawals exist", len(content_coll) > 0, f"{len(content_coll)} ordered pairs")

# 5. Rectangularity after withdrawal (Section 8).
count_one = lambda p: p[0] + p[1] == 1
ch1on = lambda p: p[0]
ch2off = lambda p: not p[1]
X = [(0, count_one), (1, ch1on)]
Y = [(0, ch2off), (1, ch1on)]
sfam = lambda xs: {p for p in product(B, B) if all(f(p) for _, f in xs)}
rect = lambda G: all((p[0], q[1]) in G for p in G for q in G)
wd = lambda xs: [e for e in xs if e[0] != 1]
check("same state family, different rectangularity after withdrawal",
      sfam(X) == sfam(Y) == {(True, False)} and not rect(sfam(wd(X))) and rect(sfam(wd(Y))))

print("\nall checks passed" if not fails else f"\n{len(fails)} FAILED: {fails}")
raise SystemExit(1 if fails else 0)
