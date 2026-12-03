"""B3-A09 executable companion: exact certificates, conditioning, guarded decisions, cost-to-arrive.

Independent of Lean and of the Lab.  Exact parts use Python's `fractions`; numerical parts use
numpy and are evidence in their tested regime, not theorems.  Seed 20261202.

Run from the repository root:  python3 -I -B COMMISSIONS/B3-A09/inquiry/check.py
"""
from fractions import Fraction as Fr
from itertools import product
import random

import numpy as np

random.seed(20261202)
RNG = np.random.default_rng(20261202)
results = []


def report(name, ok, detail=""):
    results.append(ok)
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))


# ---------------------------------------------------------------- exact linear algebra
def rref(rows):
    m = [list(map(Fr, r)) for r in rows]
    piv, r = [], 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        m[r] = [x / m[r][c] for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    return m[:r], piv


def nullspace(rows, n):
    if not rows:
        return [[Fr(int(i == j)) for i in range(n)] for j in range(n)]
    red, piv = rref(rows)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * n
        v[f] = Fr(1)
        for i, p in enumerate(piv):
            v[p] = -red[i][f]
        basis.append(v)
    return basis


def matmul(A, B):
    return [[sum(Fr(a) * Fr(b) for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def obs_matrix(A, C, N):
    rows, P = [], [[Fr(int(i == j)) for j in range(len(A))] for i in range(len(A))]
    for _ in range(N):
        rows += matmul(C, P)
        P = matmul(P, A)
    return rows


def certificate(O, F, n):
    """Return ('recovery', R) with R O = F, or ('direction', v) with O v = 0, F v != 0."""
    for v in nullspace(O, n):
        Fv = [sum(Fr(a) * b for a, b in zip(r, v)) for r in F]
        if any(x != 0 for x in Fv):
            return "direction", v
    # solve R O = F row by row: each row of F in rowspace of O
    Ot = [list(col) for col in zip(*O)]
    R = []
    for frow in F:
        aug = [row + [b] for row, b in zip(Ot, frow)]
        red, piv = rref(aug)
        x = [Fr(0)] * len(O)
        for i, p in enumerate(piv):
            x[p] = red[i][-1]
        R.append(x)
    return "recovery", R


# 1. Certificates (LinearRecovery.recovery_dichotomy): Jordan block of A06 and the shift of Observers.
AJ = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
kind, v = certificate(obs_matrix(AJ, [[0, 0, 1]], 3), [[0, 1, 0]], 3)
report("Jordan example has a direction certificate", kind == "direction", f"v={[str(x) for x in v]}")
Ash = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]  # (x1,x2,x3) -> (x2,x3,0) as rows acting on columns
kind, R = certificate(obs_matrix(Ash, [[1, 0, 0]], 3), [[0, 1, 0]], 3)
report("shift target has a recovery certificate", kind == "recovery",
       f"R={[[str(x) for x in r] for r in R]}")
# closure (Observers.functional_closure_iff) for F = x2 fails, for F0 = (x2,x3) holds
def closure_holds(F, C, A, n):
    FA = matmul(F, A)
    return certificate(F + C, FA, n)[0] == "recovery"
report("closure fails for F = x2", not closure_holds([[0, 1, 0]], [[1, 0, 0]], Ash, 3))
report("closure holds for F0 = (x2, x3)", closure_holds([[0, 1, 0], [0, 0, 1]], [[1, 0, 0]], Ash, 3))

# 2. Horizon (LinearRecovery.resolves_some_iff_finrank): random rational systems, n = 4.
mismatch = 0
for _ in range(300):
    n = 4
    A = [[random.randint(-2, 2) * random.randint(0, 1) for _ in range(n)] for _ in range(n)]
    C = [[random.randint(-1, 1) for _ in range(n)]]
    F = [[random.randint(-1, 1) for _ in range(n)]]
    at_n = certificate(obs_matrix(A, C, n), F, n)[0]
    at_2n = certificate(obs_matrix(A, C, 2 * n), F, n)[0]
    mismatch += at_n != at_2n
report("history of length dim V decides recoverability (300 random systems)", mismatch == 0)

# 3. Structural split (LinearRecovery.static_pair_resolves_iff): random all-nonzero patterns.
good = sum(1 for _ in range(2000)
           if (lambda c1, c2, f1, f2: f1 * c2 == f2 * c1)(*[random.choice([i for i in range(-9, 10) if i])
                                                           for _ in range(4)]))
report("recovering realizations are rare in the all-nonzero pattern", good < 200,
       f"{good}/2000 random integer realizations recover")

# 4. Conditioning versus decision (LinearRecovery.conditioning_*, guarded_decision).
def min_gain(O, F):
    """Smallest Lipschitz constant ||F x|| <= k ||O x||: ||F O^+|| on the range (Euclidean)."""
    return np.linalg.norm(F @ np.linalg.pinv(O), 2)

for t in [1.0, 1e-2, 1e-4, 1e-6]:
    O = np.array([[1.0, 0.0], [0.0, t]])
    F = np.array([[0.0, 1.0]])
    print(f"     t={t:g}: rank(O)={np.linalg.matrix_rank(O)}, minimal gain={min_gain(O, F):.3g}")
report("gain grows like 1/t while recovery stays exact",
       abs(min_gain(np.array([[1.0, 0], [0, 1e-4]]), np.array([[0.0, 1.0]])) - 1e4) < 1)

# A badly conditioned target whose tolerance question is still decided reliably by margin.
t, eps, trials = 1e-3, 1e-4, 4000
O = np.array([[1.0, 0.0], [0.0, t]])
kappa = min_gain(O, np.array([[0.0, 1.0]]))
est_err, decided, wrong = [], 0, 0
for _ in range(trials):
    x = RNG.uniform(-1, 1, size=2)
    x[1] = RNG.choice([-0.8, 0.8]) + RNG.uniform(-0.1, 0.1)  # target far from threshold 0
    w = O @ x + RNG.uniform(-eps, eps, size=2) / np.sqrt(2)
    est = w[1] / t
    est_err.append(abs(est - x[1]))
    if est + kappa * eps <= 0 or est - kappa * eps >= 0:
        decided += 1
        wrong += (est > 0) != (x[1] > 0)
print(f"     kappa={kappa:.0f}, eps={eps}: mean |estimate error|={np.mean(est_err):.3f}, "
      f"guarded decision settled {decided}/{trials}, wrong {wrong}")
report("guarded decisions are never wrong when the error bound holds", wrong == 0)
report("the estimate itself is poor at this precision", np.mean(est_err) > 0.01)

# 5. Kalman separator (Probabilistic.kalman_correction).
Y = [-1, 0, 1]
mse_cond = sum((y * y - y * y) ** 2 for y in Y) / 3
best = min((sum((y * y - (a + b * y)) ** 2 for y in Y) / 3, a, b)
           for a in np.linspace(0, 1, 301) for b in np.linspace(-1, 1, 201))
report("conditional mean beats best affine estimate", mse_cond == 0 and abs(best[0] - 2 / 9) < 1e-4,
       f"best affine MSE {best[0]:.5f} at a={best[1]:.3f}, b={best[2]:.3f}")

# 6. Cost-to-arrive versus trajectory enumeration (InformationStates.costToArrive_eq_iInf),
#    on A06's summed-budget walk: moves cost 1, staying is free, reading is exact position.
pos = range(-3, 4)
def walk_cost(a, b):
    return 0 if a == b else (1 if abs(a - b) == 1 else float("inf"))
ok = True
for _ in range(100):
    y = [random.choice(pos) for _ in range(4)]
    J0 = {m: (0 if m == 0 else float("inf")) for m in pos}
    obs = lambda m, o: 0 if m == o else float("inf")
    J = {m: J0[m] + obs(m, y[0]) for m in pos}
    for k in range(1, 4):
        J = {m2: min(J[m1] + walk_cost(m1, m2) for m1 in pos) + obs(m2, y[k]) for m2 in pos}
    brute = {m: float("inf") for m in pos}
    for traj in product(pos, repeat=4):
        c = J0[traj[0]] + sum(walk_cost(traj[i], traj[i + 1]) for i in range(3)) \
            + sum(obs(traj[i], y[i]) for i in range(4))
        brute[traj[-1]] = min(brute[traj[-1]], c)
    ok &= J == brute
report("dynamic programming equals trajectory enumeration (100 records)", ok)

# 7. Bayes support equals the set filter (Probabilistic.support_bayes_eq_filt).
ok = True
for _ in range(200):
    n = 5
    T = (RNG.random((n, n)) < 0.4) * RNG.random((n, n))
    L = (RNG.random((n, 3)) < 0.6) * RNG.random((n, 3))
    p = (RNG.random(n) < 0.5) * RNG.random(n)
    ys = RNG.integers(0, 3, size=4)
    S = {m for m in range(n) if p[m] > 0}
    p = p * L[:, ys[0]]
    S = {m for m in S if L[m, ys[0]] > 0}
    for y in ys[1:]:
        p = (p @ T) * L[:, y]
        S = {m2 for m2 in range(n) if any(T[m1, m2] > 0 for m1 in S) and L[m2, y] > 0}
    ok &= S == {m for m in range(n) if p[m] > 0}
report("Bayes support equals the set-membership filter (200 random systems)", ok)

print(f"{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
