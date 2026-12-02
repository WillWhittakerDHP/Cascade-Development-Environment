#!/usr/bin/env python3
"""B3-A03 finite check, independent of Lean and of CascadeLab.

Re-derives, by enumeration over three handles and two Boolean degrees of freedom:

1. the coupled flag assignments are exactly the views of designation cases;
2. the bridge: for every set of at most three claims, the anchor family is the view-image of the
   designation family (hence every revision by deleting claims commutes), both with every kind
   subject-level and with `called` handle-level;
3. every uncoupled flag assignment satisfies some list of at most three claims that no designation
   case satisfies;
4. dropping congruence for `present` changes the worked inquiry's field for "is α present?";
5. the worked inquiry: accepted, withdrawn, corrected;
6. merging β into α: inquiries with equal merged record and equal accepted family whose withdrawals
   differ, counted over all 2-handle inquiries of three sourced claims;
7. agreement is per kind: "plan lists α, not β; α is β" is inconsistent de re, consistent at the
   plan's labels, and merging empties the latter.

It re-implements the construction's own definitions, so it checks their arithmetic and the
generality of the bridge on this finite range, not whether the anchor is the strongest rival.

Run: python3 -I -B COMMISSIONS/B3-A03/identity/check.py
"""
from itertools import product, combinations

HANDLES = (0, 1, 2)
KINDS = ("called", "present")


def partitions(n):
    """Restricted growth strings: canonical subject assignments sigma."""
    def go(prefix, m):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for b in range(m + 1):
            yield from go(prefix + [b], max(m, b + 1))
    yield from go([], 0)


ALL = KINDS


def cases(handles=HANDLES, sub=ALL):
    """Designation cases up to subject relabelling; only designated subjects matter at handle level.
    Subject-level kinds (`sub`) take values at subjects, the others at handles."""
    out = []
    hk = [k for k in KINDS if k not in sub]
    for sigma in partitions(len(handles)):
        subs = sorted(set(sigma))
        for vals in product((False, True), repeat=len(sub) * len(subs) + len(hk) * len(handles)):
            v, i = {}, 0
            for k in sub:
                for s_ in subs:
                    v[(k, "s", s_)] = vals[i]; i += 1
            for k in hk:
                for h in handles:
                    v[(k, "h", h)] = vals[i]; i += 1
            out.append((sigma, v, tuple(sub)))
    return out


def at(c, k, h):
    sigma, v, sub = c
    return v[(k, "s", sigma[h])] if k in sub else v[(k, "h", h)]


def view(c, handles=HANDLES):
    sigma = c[0]
    same = tuple(sigma[h] == sigma[g] for h in handles for g in handles)
    val = tuple(at(c, k, h) for k in KINDS for h in handles)
    return (same, val)


def flag_same(F, h, g, n=len(HANDLES)):
    return F[0][h * n + g]


def flag_val(F, k, h, n=len(HANDLES)):
    return F[1][KINDS.index(k) * n + h]


def coupled(F, handles=HANDLES, cong_kinds=KINDS):
    s = lambda h, g: flag_same(F, h, g, len(handles))
    if not all(s(h, h) for h in handles):
        return False
    if not all(s(g, h) for h in handles for g in handles if s(h, g)):
        return False
    if not all(s(h, x) for h in handles for g in handles for x in handles if s(h, g) and s(g, x)):
        return False
    return all(flag_val(F, k, h, len(handles)) == flag_val(F, k, g, len(handles))
               for k in cong_kinds for h in handles for g in handles if s(h, g))


def all_flags(handles=HANDLES):
    n = len(handles)
    for same in product((False, True), repeat=n * n):
        for val in product((False, True), repeat=len(KINDS) * n):
            yield (same, val)


def claims(handles=HANDLES):
    out = [("attr", h, k, b) for h in handles for k in KINDS for b in (False, True)]
    out += [("same", h, g) for h in handles for g in handles]
    out += [("apart", h, g) for h in handles for g in handles]
    return out


def satD(c, k):
    sigma = c[0]
    if k[0] == "attr":
        return at(c, k[2], k[1]) == k[3]
    if k[0] == "same":
        return sigma[k[1]] == sigma[k[2]]
    return sigma[k[1]] != sigma[k[2]]


def satA(F, k, n=len(HANDLES)):
    if k[0] == "attr":
        return flag_val(F, k[2], k[1], n) == k[3]
    if k[0] == "same":
        return flag_same(F, k[1], k[2], n)
    return not flag_same(F, k[1], k[2], n)


def main():
    C = cases()
    FL = list(all_flags())
    views = {view(c) for c in C}
    coupled_set = {F for F in FL if coupled(F)}
    assert views == coupled_set, "coupled flags differ from views"
    print(f"1. coupled flags = views of cases: {len(coupled_set)} of {len(FL)} flag assignments")

    CL = claims()
    for sub in (ALL, ("present",)):
        Cs = cases(sub=sub)
        cs = {F for F in FL if coupled(F, cong_kinds=sub)}
        assert {view(c) for c in Cs} == cs
        n_sets = 0
        for r in range(0, 4):
            for ks in combinations(CL, r):
                fd = {view(c) for c in Cs if all(satD(c, k) for k in ks)}
                fa = {F for F in cs if all(satA(F, k) for k in ks)}
                assert fd == fa, (sub, ks)
                n_sets += 1
        print(f"2. bridge (subject-level kinds {sub}): {len(cs)} coupled = views; "
              f"anchor family = view-image for all {n_sets} claim sets of size <= 3")

    designation_sat = {}
    for r in (1, 2, 3):
        for ks in combinations(CL, r):
            designation_sat[ks] = any(all(satD(c, k) for k in ks) for c in C)
    unsat_lists = [ks for ks, ok in designation_sat.items() if not ok]
    uncoupled = [F for F in FL if F not in coupled_set]
    for F in uncoupled:
        assert any(all(satA(F, k) for k in ks) for ks in unsat_lists), F
    print(f"3. each of {len(uncoupled)} uncoupled assignments satisfies a designation-unsatisfiable list of <= 3 claims")

    alpha, beta = 0, 1
    inquiry = [(0, ("attr", alpha, "called", True)), (1, ("attr", beta, "present", False)),
               (2, ("same", alpha, beta))]

    def famD(Q, acc, handles=HANDLES):
        return [c for c in cases(handles) if all(satD(c, k) for s, k in Q if s in acc)]

    def field(fam, q):
        return {q(c) for c in fam}

    pres = lambda c: at(c, "present", alpha)
    presb = lambda c: at(c, "present", beta)
    conf = lambda c: at(c, "called", alpha) == at(c, "present", alpha)
    same = lambda c: c[0][alpha] == c[0][beta]
    full, noid = {0, 1, 2}, {0, 1}

    weak = {F for F in FL if coupled(F, cong_kinds=("called",))}
    weak_field = {flag_val(F, "present", alpha) for F in weak
                  if all(satA(F, k) for s, k in inquiry)}
    strong_field = {flag_val(F, "present", alpha) for F in coupled_set
                    if all(satA(F, k) for s, k in inquiry)}
    assert strong_field == {False} and weak_field == {False, True}
    print(f"4. 'is alpha present?': coupled anchor {sorted(strong_field)}, anchor without present-congruence {sorted(weak_field)}")

    acc_f = famD(inquiry, full)
    assert acc_f and field(acc_f, pres) == {False} and field(acc_f, conf) == {False} and field(acc_f, same) == {True}
    wd = famD(inquiry, noid)
    assert field(wd, pres) == {False, True} and field(wd, presb) == {False} and field(wd, same) == {False, True}
    corr = [(0, ("attr", alpha, "called", True)), (1, ("attr", beta, "present", False)), (3, ("apart", alpha, beta))]
    cf = famD(corr, {0, 1, 3})
    assert field(cf, pres) == {False, True} and field(cf, presb) == {False} and field(cf, same) == {False}
    print("5. worked inquiry: accepted alpha-present {F}, conform {F}, same {T}; "
          "withdrawn alpha-present {F,T}, beta-present {F}; corrected same {F}, alpha-present {F,T}")

    H2 = (0, 1)
    rho = lambda h: 0 if h == 1 else h

    def rename(k):
        if k[0] == "attr":
            return ("attr", rho(k[1]), k[2], k[3])
        return (k[0], rho(k[1]), rho(k[2]))

    attrs2 = [("attr", h, k, b) for h in H2 for k in KINDS for b in (False, True)]
    ident = (2, ("same", 0, 1))
    C2 = cases(H2)
    key = lambda fam: frozenset((c[0], tuple(sorted(c[1].items(), key=repr))) for c in fam)
    groups = {}
    for a1, a2 in product(attrs2, repeat=2):
        Q = [(0, a1), (1, a2), ident]
        merged = tuple((s, rename(k)) for s, k in Q)
        accf = key([c for c in C2 if all(satD(c, k) for s, k in Q)])
        wdf = key([c for c in C2 if all(satD(c, k) for s, k in Q if s != 2)])
        groups.setdefault((merged, accf), set()).add(wdf)
    bad = sum(1 for v in groups.values() if len(v) > 1)
    assert bad > 0
    print(f"6. merge: {bad} of {len(groups)} (merged record, accepted family) classes contain inquiries that withdraw the identification differently")
    listing = [(0, ("attr", 0, "called", True)), (0, ("attr", 1, "called", False)), (2, ("same", 0, 1))]
    de_re = [c for c in cases(H2) if all(satD(c, k) for s, k in listing)]
    plan = [c for c in cases(H2, sub=("present",)) if all(satD(c, k) for s, k in listing)]
    merged = [c for c in cases(H2, sub=("present",)) if all(satD(c, rename(k)) for s, k in listing)]
    assert not de_re and plan and not merged
    print(f"7. per kind: listing inquiry de re {len(de_re)} cases, plan-level {len(plan)} cases, plan-level merged {len(merged)}")
    print("all checks passed")


if __name__ == "__main__":
    main()
