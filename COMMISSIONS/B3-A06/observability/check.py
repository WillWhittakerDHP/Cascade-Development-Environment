#!/usr/bin/env python3
"""B3-A06 finite and numerical checks, independent of Lean and of CascadeLab.

Run from the repository root:  python3 -I -B COMMISSIONS/B3-A06/observability/check.py [--seed S]

Exact rational linear algebra (fractions) is used for the worked linear examples.  The structural
search (part 4) uses random integer realizations and floating-point SVD ranks; it is evidence about
generic behaviour of the tested patterns, not a proof.  The set-membership checks (parts 5-6) are
exhaustive enumerations over the stated finite grids.
"""
import argparse
import itertools
import json
import random
import sys
from fractions import Fraction as Q

import numpy as np


# ---------- exact linear algebra ----------
def rank(rows):
    m = [list(map(Q, r)) for r in rows]
    if not m:
        return 0
    rk, cols = 0, len(m[0])
    for c in range(cols):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def matmul(a, b):
    return [[sum(Q(a[i][k]) * Q(b[k][j]) for k in range(len(b))) for j in range(len(b[0]))]
            for i in range(len(a))]


def obs_matrix(A, C, N):
    rows, P = [], [[Q(int(i == j)) for j in range(len(A))] for i in range(len(A))]
    for _ in range(N):
        rows += matmul(C, P)
        P = matmul(P, A)
    return rows


def eq3(A, C, F, N=None):
    O = obs_matrix(A, C, N or len(A))
    return rank(O + F) == rank(O)


def pbh(A, C, F, lam):
    n = len(A)
    L = [[Q(lam) * (i == j) - Q(A[i][j]) for j in range(n)] for i in range(n)]
    return rank(L + C + F) == rank(L + C)


results = {}


def record(name, ok, detail=None):
    results[name] = {"ok": bool(ok), **({"detail": detail} if detail is not None else {})}


def part1():
    # O(x,y) = x + 2y, F = y, family {(0,0),(1,0),(0,1)}
    fam = [(0, 0), (1, 0), (0, 1)]
    o = lambda p: p[0] + 2 * p[1]
    f = lambda p: p[1]
    injective = len({o(p) for p in fam}) == len(fam)
    ker_ok = rank([[1, 2]] + [[0, 1]]) == rank([[1, 2]])
    # affine recovery a + c*o = f on the family: least-squares residual in exact arithmetic
    # system rows [1, o(p)] -> f(p); consistent iff rank([M]) == rank([M | b])
    M = [[1, o(p)] for p in fam]
    Mb = [[1, o(p), f(p)] for p in fam]
    affine = rank(M) == rank(Mb)
    record("restricted_resolves", injective)
    record("restricted_kernel_fails", not ker_ok)
    record("restricted_no_affine_recovery", not affine)


def part2():
    A = [[0, 1, 0], [0, 0, 0], [0, 0, 1]]
    C = [[1, 0, 0]]
    F = [[0, 1, 0]]
    record("snapshot_fails", not eq3(A, C, F, 1))
    record("history_resolves", eq3(A, C, F, 2))
    record("state_never_resolved", all(not eq3(A, C, [[1, 0, 0], [0, 1, 0], [0, 0, 1]], N)
                                       for N in range(1, 7)))


def part3(rng):
    A = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
    C = [[0, 0, 1]]
    F = [[0, 1, 0]]
    lams = [0] + [Q(rng.randint(-50, 50), rng.randint(1, 20)) for _ in range(20)]
    record("jordan_pbh_holds", all(pbh(A, C, F, l) for l in lams),
           {"lambdas_checked": len(lams)})
    record("jordan_not_recoverable", all(not eq3(A, C, F, N) for N in range(1, 7)))


def num_rank(M, tol=1e-8):
    s = np.linalg.svd(np.asarray(M, dtype=complex), compute_uv=False)
    return int((s > tol * max(1.0, s.max() if s.size else 1.0)).sum())


def part4(rng):
    """Structured n = 3 patterns, one sensor node and one target node.  For each zero/nonzero
    pattern of A, draw random integer realizations and compare Eq. 3 with the PBH test evaluated
    at the eigenvalues of the realization.  Report patterns where PBH passes and Eq. 3 fails for
    every draw (generic insufficiency of PBH for that pattern)."""
    n, draws = 3, 3
    found, diag_counts = [], {"pbh_pass_eq3_fail": 0, "patterns": 0}
    for bits in range(1 << (n * n)):
        pat = [[(bits >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
        for s, t in itertools.product(range(n), range(n)):
            if s == t:
                continue
            diag_counts["patterns"] += 1
            outcomes = []
            for _ in range(draws):
                A = [[pat[i][j] * rng.choice([-3, -2, -1, 1, 2, 3, 5, 7]) for j in range(n)]
                     for i in range(n)]
                C = [[int(j == s) for j in range(n)]]
                F = [[int(j == t) for j in range(n)]]
                e3 = eq3(A, C, F)
                eig = np.linalg.eigvals(np.array(A, dtype=float))
                ok = True
                for lam in eig:
                    L = lam * np.eye(n) - np.array(A, dtype=float)
                    if num_rank(np.vstack([L, C, F])) != num_rank(np.vstack([L, C])):
                        ok = False
                outcomes.append((ok, e3))
            if all(p and not e for p, e in outcomes):
                diag_counts["pbh_pass_eq3_fail"] += 1
                diag_counts["of_which_target_selfloop"] = diag_counts.get("of_which_target_selfloop", 0) + pat[t][t]
                diag_counts["of_which_target_reaches_sensor"] = diag_counts.get("of_which_target_reaches_sensor", 0) + reaches(pat, t, s)
                if len(found) < 5:
                    found.append({"pattern": pat, "sensor": s, "target": t})
    record("structural_pbh_generically_insufficient", diag_counts["pbh_pass_eq3_fail"] > 0,
           {**diag_counts, "examples": found, "note": "floating-point eigenvalues and SVD ranks"})


def reaches(pat, t, s):
    """Path t -> ... -> s in the influence graph: edge j -> i when A[i][j] != 0."""
    n, seen, stack = len(pat), {t}, [t]
    while stack:
        j = stack.pop()
        if j == s:
            return True
        for i in range(n):
            if pat[i][j] and i not in seen:
                seen.add(i); stack.append(i)
    return False


def part4b(rng):
    """PNAS main-text graph criterion in the regime of its stated sufficient assumption (every
    target node has a self-link), single sensor and single target, n = 3: is generic Eq. 3
    equivalent to the path condition?  Also report the path condition on the PBH-discrepant
    patterns of part 4."""
    n, draws = 3, 3
    agree = disagree = 0
    bad = []
    for bits in range(1 << (n * n)):
        pat = [[(bits >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
        for s, t in itertools.product(range(n), range(n)):
            if s == t or not pat[t][t]:
                continue
            gen = []
            for _ in range(draws):
                A = [[pat[i][j] * rng.choice([-3, -2, -1, 1, 2, 3, 5, 7]) for j in range(n)]
                     for i in range(n)]
                gen.append(eq3(A, [[int(j == s) for j in range(n)]], [[int(j == t) for j in range(n)]]))
            g = any(gen)
            if g == reaches(pat, t, s):
                agree += 1
            else:
                disagree += 1
                if len(bad) < 5:
                    bad.append({"pattern": pat, "sensor": s, "target": t, "eq3_draws": gen})
    record("pnas_path_criterion_with_target_selfloop", disagree == 0,
           {"agree": agree, "disagree": disagree, "examples": bad,
            "note": "dilation condition assumed discharged by the self-link, as the main text states"})


def part5(rng):
    """Instantaneous bounds on an integer line: x' = x + w, |w| <= 1; z = x + v, |v| <= 1.
    Brute-force trajectory enumeration versus the recursive filter."""
    X = range(-6, 7)
    ok = True
    for _ in range(200):
        k = rng.randint(1, 4)
        g0 = set(rng.sample(list(X), rng.randint(1, 6)))
        ys = [rng.randint(-5, 5) for _ in range(k + 1)]
        # filter
        F = {x for x in g0 if abs(ys[0] - x) <= 1}
        for i in range(1, k + 1):
            F = {x2 for x2 in X for x1 in F if abs(x2 - x1) <= 1 and abs(ys[i] - x2) <= 1}
        # brute force
        B = set()
        for traj in itertools.product(X, repeat=k + 1):
            if traj[0] in g0 and all(abs(traj[i + 1] - traj[i]) <= 1 for i in range(k)) \
                    and all(abs(ys[i] - traj[i]) <= 1 for i in range(k + 1)):
                B.add(traj[-1])
        ok &= (F == B)
    record("consistent_eq_filt_grid", ok, {"trials": 200})


def part6():
    def step(m):
        x, b = m
        out = {(x, b)}
        if b >= 1:
            out |= {(x + 1, b - 1), (x - 1, b - 1)}
        return out
    a = {(1, 0)}
    b = {(1, 1)}
    fa = {m[0] for s in a for m in step(s)}
    fb = {m[0] for s in b for m in step(s)}
    record("energy_record_insufficient", {m[0] for m in a} == {m[0] for m in b} and fa != fb,
           {"next_a": sorted(fa), "next_b": sorted(fb)})


def part7():
    pts = [x / 4 for x in range(-12, 13) if x != 0]
    collide = any(x * x == y * y and x != y for x in pts for y in pts)
    pos_inj = all(not (x * x == y * y and x != y) for x in pts for y in pts if x > 0 and y > 0)
    tol = all((x * x <= 1) == (y * y <= 1) for x in pts for y in pts if x * x == y * y)
    record("nonlinear_x2", collide and pos_inj and tol)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20261202)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    part1(); part2(); part3(rng); part4(rng); part4b(rng); part5(rng); part6(); part7()
    print(json.dumps({"seed": a.seed, "results": results}, indent=1, default=str))
    sys.exit(0 if all(r["ok"] for r in results.values()) else 1)


if __name__ == "__main__":
    main()
