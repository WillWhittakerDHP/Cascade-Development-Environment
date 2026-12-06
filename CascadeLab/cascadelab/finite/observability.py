"""Exact linear observability of x_{t+1} = A x_t, y_t = C x_t over the rationals (CascadeLab 1.6.0, CE-02 step 4).

Promoted from B3-A06's machinery (`COMMISSIONS/B3-A06/observability/check.py`: exact-rational rank, observability
matrix, PBH test). Standard library only; every number is an exact `Fraction`.

Two questions, each answered by more than one route:

* **State observability** (is x_0 determined by the readings?):
    rank       rank of the stacked observability matrix (C; CA; …; CA^{N-1}) equals n       [B3-A06's route]
    invariant  the largest A-invariant subspace inside ker C is {0}, computed by iterating V_{j+1} = {x in V_j : Ax in
               V_j} from V_0 = ker C, without forming the observability matrix               [independent algorithm]
    pbh        rank [λI − A; C] = n for every eigenvalue λ of A in the algebraic closure, decided exactly by
               elimination over Q[x]/(g), g the square-free part of the characteristic polynomial, splitting g by
               gcd whenever a pivot is a zero divisor; it reports, as polynomials, the modes it finds unobservable
                                                                                            [modal representation]
    witness    a bounded search for a nonzero integer x in [-k, k]^n with identical readings to 0; it can refute
               observability and never establish it
  At a horizon N < n only `rank`, `invariant` (V_{N-1}) and `witness` apply; PBH characterizes the unbounded horizon.

* **Target recovery** of a linear target F (is F x_0 determined by N readings?):
    rank       rank(O_N; F) = rank(O_N), i.e. ker O_N ⊆ ker F                                [B3-A06 Eq. 3 route]
    invariant  F vanishes on V_{N-1}                                                          [independent algorithm]
    witness    a bounded integer x with O_N x = 0 and F x ≠ 0 refutes recovery
  and, when recoverable, a recovery map R with R·O_N = F.  The row-space PBH condition for F is reported only as a
  diagnostic: B3-A06 showed it passes a Jordan target that no history resolves (`2026-12-04-a06-jordan-pbh`).

Modeling assumptions every route shares: discrete time, autonomous linear dynamics, exact rational coefficients, a
known model (A, C, F), and the whole state space admitted. On a restricted admitted family the kernel test is
sound but not complete (B3-A06 finding 2), so a `false` here does not refute recovery on a smaller family.
"""
import itertools
import json
from fractions import Fraction as Q

SCHEMA = "CASCADELAB-OBSERVABILITY-1"
WITNESS_CAP = 200_000


# ----------------------------------------------------------------------------------------------- input

class SpecError(ValueError):
    pass


def _num(v, where):
    if isinstance(v, bool) or not isinstance(v, (int, str)):
        raise SpecError(f"{where}: entries are integers or 'p/q' strings, got {v!r}")
    try:
        return Q(v)
    except (ValueError, ZeroDivisionError):
        raise SpecError(f"{where}: not a rational number: {v!r}")


def _matrix(m, name, cols=None):
    if not isinstance(m, list) or not m or not all(isinstance(r, list) for r in m):
        raise SpecError(f"{name}: a non-empty list of rows")
    w = len(m[0]) if cols is None else cols
    if any(len(r) != w for r in m) or w == 0:
        raise SpecError(f"{name}: every row needs {w} entries")
    return [[_num(v, f"{name}[{i}][{j}]") for j, v in enumerate(r)] for i, r in enumerate(m)]


def parse(spec):
    if not isinstance(spec, dict):
        raise SpecError("the spec is a JSON object")
    extra = set(spec) - {"A", "C", "F", "horizon", "witness_bound", "name", "note"}
    if extra:
        raise SpecError(f"unknown keys {sorted(extra)}")
    A = _matrix(spec.get("A"), "A")
    n = len(A)
    if len(A[0]) != n:
        raise SpecError("A must be square")
    C = _matrix(spec.get("C"), "C", n)
    F = _matrix(spec["F"], "F", n) if spec.get("F") is not None else None
    N = spec.get("horizon", n)
    if isinstance(N, bool) or not isinstance(N, int) or N < 1:
        raise SpecError("horizon: a positive integer (default: n)")
    k = spec.get("witness_bound", 2)
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise SpecError("witness_bound: a non-negative integer")
    return A, C, F, N, k


# ----------------------------------------------------------------------------------------------- exact linear algebra

def matmul(a, b):
    return [[sum(a[i][t] * b[t][j] for t in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def rref(rows, ncols):
    m = [list(r) for r in rows]
    piv, rk = [], 0
    for c in range(ncols):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        inv = 1 / m[rk][c]
        m[rk] = [v * inv for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        piv.append(c)
        rk += 1
    return m[:rk], piv


def rank(rows, ncols):
    return len(rref(rows, ncols)[0]) if rows else 0


def nullspace(rows, ncols):
    """Basis (list of column vectors) of {x : rows·x = 0}."""
    r, piv = rref(rows, ncols) if rows else ([], [])
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        x = [Q(0)] * ncols
        x[f] = Q(1)
        for i, p in enumerate(piv):
            x[p] = -r[i][f]
        basis.append(x)
    return basis


def obs_matrix(A, C, N):
    n = len(A)
    rows, P = [], [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    for _ in range(N):
        rows += matmul(C, P)
        P = matmul(P, A)
    return rows


def solve_left(O, F, n):
    """R with R·O = F (rows of F in the row space of O), or None."""
    # Solve O^T r = f for each row f of F.
    OT = [[O[i][j] for i in range(len(O))] for j in range(n)]
    R = []
    for f in F:
        aug = [OT[j] + [f[j]] for j in range(n)]
        red, piv = rref(aug, len(O) + 1)
        if len(O) in piv:
            return None
        x = [Q(0)] * len(O)
        for i, p in enumerate(piv):
            x[p] = red[i][-1]
        R.append(x)
    return R


def failing_certificate(O, F, V, n, N):
    """When recovery fails at horizon N: a vector v of the reported unobservable basis V (scaled to integers) with
    O v = 0 (states 0 and v give identical readings at every step 0..N-1) and F v != 0 (they differ in the target;
    F = None means the state itself). Checked exactly against O before it is returned; anyone can re-check it by
    two matrix products. (Owner ruling, CE-02: a vector in the unobservable basis with F v != 0.)"""
    from math import lcm
    for i, b in enumerate(V):
        fv = [sum(f[j] * b[j] for j in range(n)) for f in F] if F is not None else list(b)
        if any(x != 0 for x in fv):
            m = lcm(*[x.denominator for x in b])
            v = [x * m for x in b]
            if not all(sum(r[j] * v[j] for j in range(n)) == 0 for r in O):
                raise AssertionError("unobservable basis vector is not in ker O: internal inconsistency")
            fv = [x * m for x in fv]
            return {"unobservable_basis_index": i, "scale": _fr(Q(m)), "state_difference": [_fr(x) for x in v],
                    "same_readings_through_step": N - 1, "target_difference": [_fr(x) for x in fv],
                    "check": "O·v = 0 (every reading of state v equals that of state 0 through the horizon) and "
                             "F·v ≠ 0 (the targets differ), verified exactly here; refutes recovery from these "
                             "readings on the whole state space"}
    return None

# ----------------------------------------------------------------------------------------------- route: invariant subspace

def invariant_route(A, C, n, steps):
    """V_0 = ker C; V_{j+1} = {x in V_j : A x in V_j}; returns the chain of dimensions and V_{steps-1}'s basis,
    iterating at most `steps` times or until it stabilizes."""
    B = nullspace(C, n)                                   # columns spanning V_0
    dims = [len(B)]
    for _ in range(steps - 1):
        if not B:
            break
        # K: rows whose common kernel is span(B) (the annihilator of V_j)
        BT = [[b[i] for b in B] for i in range(n)]       # n × d
        K = [list(r) for r in (nullspace([list(col) for col in zip(*BT)], n) or [])]
        K = [k for k in K] if K else []
        AB = matmul(A, BT)                               # n × d
        cond = matmul(K, AB) if K else []                # (n-d) × d
        Y = nullspace(cond, len(B)) if cond else [[Q(int(i == j)) for j in range(len(B))] for i in range(len(B))]
        newB = [[sum(BT[i][t] * y[t] for t in range(len(B))) for i in range(n)] for y in Y]
        stable = len(newB) == len(B)
        B = newB
        dims.append(len(B))
        if stable:
            break
    return B, dims


# ----------------------------------------------------------------------------------------------- route: exact PBH

def _trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def _pmul(a, b):
    if not a or not b:
        return []
    r = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return _trim(r)


def _psub(a, b):
    r = [Q(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] -= x
    return _trim(r)


def _pdivmod(a, b):
    a, q = list(a), [Q(0)] * max(len(a) - len(b) + 1, 1)
    while len(_trim(a)) >= len(b) and a:
        c = a[-1] / b[-1]
        d = len(a) - len(b)
        q[d] = c
        for i, x in enumerate(b):
            a[i + d] -= c * x
        _trim(a)
    return _trim(q), a


def _monic(p):
    return [x / p[-1] for x in p] if p else p


def _pgcd(a, b):
    a, b = _trim(list(a)), _trim(list(b))
    while b:
        a, b = b, _pdivmod(a, b)[1]
    return _monic(a)


def _pinv(a, m):
    """Inverse of a modulo m (assumes gcd(a, m) = 1), by the extended Euclidean algorithm."""
    r0, r1, s0, s1 = list(m), _pdivmod(a, m)[1], [], [Q(1)]
    while r1:
        q, r = _pdivmod(r0, r1)
        r0, r1, s0, s1 = r1, r, s1, _psub(s0, _pmul(q, s1))
    return _pdivmod([x / r0[0] for x in s0], m)[1]


def charpoly(A):
    """Faddeev–LeVerrier over Q: coefficients low→high of det(xI − A)."""
    n = len(A)
    I = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    M, c = [[Q(0)] * n for _ in range(n)], [Q(1)]
    for k in range(1, n + 1):
        AM = matmul(A, M)
        M = [[AM[i][j] + c[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM = matmul(A, M)
        c.append(-sum(AM[i][i] for i in range(n)) / k)
    return list(reversed(c))


def _rank_mod(M, rows, cols, g, start_rk=0, start_col=0):
    """Rank of a matrix of polynomials over Q[x]/(g) with dynamic evaluation: [(factor, rank), ...] covering g."""
    M = [[_pdivmod(e, g)[1] for e in r] for r in M]
    rk = start_rk
    for c in range(start_col, cols):
        piv = None
        for i in range(rk, rows):
            e = M[i][c]
            if not e:
                continue
            d = _pgcd(e, g)
            if len(d) == 1:                               # a unit modulo g
                piv = i
                break
            if len(d) == len(g):                          # zero modulo g (cannot happen after reduction)
                continue
            other = _pdivmod(g, d)[0]                     # split: e is zero on d's roots, a unit on the rest
            return (_rank_mod(M, rows, cols, _monic(d), rk, c) + _rank_mod(M, rows, cols, _monic(other), rk, c))
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = _pinv(M[rk][c], g)
        M[rk] = [_pdivmod(_pmul(e, inv), g)[1] for e in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [_pdivmod(_psub(a, _pmul(f, b)), g)[1] for a, b in zip(M[i], M[rk])]
        rk += 1
    return [(g, rk)]


def pbh_route(A, C, F=None):
    n = len(A)
    chi = charpoly(A)
    g = _monic(_pdivmod(chi, _pgcd(chi, [i * c for i, c in enumerate(chi)][1:]))[0])   # square-free part

    def pencil(extra):
        rows = [[[-A[i][j]] + ([Q(1)] if i == j else []) if i == j else ([-A[i][j]] if A[i][j] else [])
                 for j in range(n)] for i in range(n)]
        rows = [[_trim(list(e)) for e in r] for r in rows]
        return rows + [[[v] if v else [] for v in r] for r in extra]

    parts = _rank_mod(pencil(C), n + len(C), n, g)
    unobs = [p for p, r in parts if r < n]
    out = {"characteristic_polynomial": _poly_str(chi), "squarefree_part": _poly_str(g),
           "branches": [{"factor": _poly_str(p), "rank": r} for p, r in parts],
           "answer": not unobs, "unobservable_modes": [_poly_str(p) for p in unobs]}
    if F is not None:
        a = {_poly_str(p): r for p, r in _rank_mod(pencil(C), n + len(C), n, g)}
        b = _rank_mod(pencil(C + F), n + len(C) + len(F), n, g)
        # compare on a common refinement: evaluate both on each factor of the finer split
        holds = all(r == _rank_on(pencil(C), n + len(C), n, p) for p, r in b)
        out["target_rowspace_diagnostic"] = {
            "holds": holds,
            "meaning": "rank[λI−A; C; F] = rank[λI−A; C] at every eigenvalue λ; NOT a recovery criterion outside the "
                       "diagonalizable/lead-column class (record 2026-12-04-a06-jordan-pbh); shown for comparison only"}
    return out


def _rank_on(M, rows, cols, p):
    rs = _rank_mod(M, rows, cols, p)
    vals = {r for _, r in rs}
    return vals.pop() if len(vals) == 1 else min(vals)


def _poly_str(p):
    terms = []
    for i in range(len(p) - 1, -1, -1):
        c = p[i]
        if c == 0:
            continue
        mon = "" if i == 0 else ("x" if i == 1 else f"x^{i}")
        cs = str(c)
        if mon and c == 1:
            cs = ""
        elif mon and c == -1:
            cs = "-"
        terms.append(f"{cs}{'*' if cs not in ('', '-') and mon else ''}{mon}" if mon else cs)
    s = " + ".join(terms).replace("+ -", "- ")
    return s or "0"


# ----------------------------------------------------------------------------------------------- route: witnesses

def witness_route(O, F, n, k):
    """First nonzero integer x in [-k, k]^n (lexicographic, first nonzero coordinate positive) with O x = 0 (and,
    for a target, F x ≠ 0). Finding one refutes; not finding one establishes nothing."""
    total = (2 * k + 1) ** n
    if total > WITNESS_CAP:
        k = 0
        while (2 * (k + 1) + 1) ** n <= WITNESS_CAP:
            k += 1
    found_state = found_target = None
    searched = 0
    for x in itertools.product(range(-k, k + 1), repeat=n):
        nz = next((v for v in x if v), 0)
        if nz <= 0:
            continue
        searched += 1
        if all(sum(r[j] * x[j] for j in range(n)) == 0 for r in O):
            if found_state is None:
                found_state = list(x)
            if F is not None and found_target is None and any(sum(r[j] * x[j] for j in range(n)) != 0 for r in F):
                found_target = list(x)
            if F is None or found_target is not None:
                break
    return {"bound": k, "searched": searched, "state_witness": found_state, "target_witness": found_target,
            "can_only_refute": True}


# ----------------------------------------------------------------------------------------------- the answer

def _fr(v):
    return str(v) if v.denominator != 1 else int(v)


def analyze(spec):
    A, C, F, N, k = parse(spec)
    n = len(A)
    O = obs_matrix(A, C, N)
    rO = rank(O, n)
    V, dims = invariant_route(A, C, n, N)
    wit = witness_route(O, F, n, k)
    st = {"rank": {"answer": rO == n, "rank_O": rO, "n": n},
          "invariant": {"answer": len(V) == 0, "dimension_chain": dims, "unobservable_dimension": len(V)},
          "witness": {"answer": False if wit["state_witness"] else None, "witness": wit["state_witness"]}}
    if N >= n:
        p = pbh_route(A, C, F)
        st["pbh"] = {k2: p[k2] for k2 in ("answer", "unobservable_modes", "characteristic_polynomial",
                                          "squarefree_part", "branches")}
    decided = [r["answer"] for r in st.values() if r["answer"] is not None]
    state = {"answer": decided[0] if len(set(decided)) == 1 else None, "routes": st, "agree": len(set(decided)) == 1,
             "unobservable_basis": [[_fr(v) for v in b] for b in V]}
    if state["answer"] is False:
        state["failing_certificate"] = failing_certificate(O, None, V, n, N)
    out = {"schema": SCHEMA, "name": spec.get("name"), "n": n, "readings_per_step": len(C), "horizon": N,
           "state_observable": state}
    if F is not None:
        OF = O + F
        rr = rank(OF, n) == rO
        inv = all(sum(f[j] * b[j] for j in range(n)) == 0 for f in F for b in V)
        tr = {"rank": {"answer": rr, "rank_O": rO, "rank_O_with_F": rank(OF, n)},
              "invariant": {"answer": inv},
              "witness": {"answer": False if wit["target_witness"] else None, "witness": wit["target_witness"]}}
        dec = [r["answer"] for r in tr.values() if r["answer"] is not None]
        R = solve_left(O, F, n) if rr else None
        tgt = {"answer": dec[0] if len(set(dec)) == 1 else None, "routes": tr, "agree": len(set(dec)) == 1,
               "recovery_map": [[_fr(v) for v in r] for r in R] if R else None}
        if tgt["answer"] is False:
            tgt["failing_certificate"] = failing_certificate(O, F, V, n, N)
        if N >= n:
            tgt["pbh_rowspace_diagnostic"] = pbh_route(A, C, F)["target_rowspace_diagnostic"]
        out["target_recoverable"] = tgt
    out["witness_search"] = {"bound": wit["bound"], "searched": wit["searched"], "can_only_refute": True}
    out["warrant"] = warrant(out)
    return out


def warrant(out):
    """Result-level warrant: what kind of examination stands behind each answer (CE-02 step 4)."""
    def one(q):
        r = q["routes"]
        if not q["agree"]:
            return {"warrant": "disagreement", "note": "routes disagree: no answer is given; report it"}
        ex = [{"routes": ["rank", "invariant"], "kind": "independent algorithm on the same representation",
               "agree": True}]
        if "pbh" in r:
            ex.append({"routes": ["rank", "pbh"], "kind": "independent method on a different representation "
                       "(modal: eigenvalues as roots, decided exactly over Q[x]/(g))", "agree": True})
        if r["witness"]["answer"] is not None:
            ex.append({"routes": ["witness"], "kind": "independent method on a different representation "
                       "(bounded search over states; refutes only)", "agree": True})
        return {"warrant": "cross-checked", "examinations": ex}
    w = {"state_observable": one(out["state_observable"])}
    if "target_recoverable" in out:
        w["target_recoverable"] = one(out["target_recoverable"])
    w["lean"] = ("none: no route is Lean-certified; B3-A06's Lean (`resolves_univ_iff_ker_le`, `hist_resolves_iff`) "
                 "proves the criteria the rank and invariant routes implement, not these computations")
    w["shared_assumptions"] = ["discrete time", "autonomous linear dynamics", "exact rational coefficients",
                               "known model", "the whole state space admitted (a false does not refute recovery on a "
                               "restricted family)"]
    return w


def main(path, witness_bound=None):
    spec = json.loads(open(path).read())
    if witness_bound is not None:
        spec["witness_bound"] = witness_bound
    return analyze(spec)
