"""B036 lead check: singleton HP clauses vs minimal defeating edits / minimal certificates,
finite multivalued independent roots, all configurations admitted, effect = predicate on roots.
Exhaustive over all predicates for small domain shapes; random for larger ones."""
import itertools, random, sys

def configs(dom):
    return list(itertools.product(*[range(d) for d in dom]))

def setv(a, E):
    a = list(a)
    for j, v in E: a[j] = v
    return tuple(a)

def analyse(dom, f, a):
    n = len(dom)
    C = configs(dom)
    # edits: partial assignments with new values
    edits = []
    for S in range(1 << n):
        idx = [j for j in range(n) if S >> j & 1]
        for vals in itertools.product(*[[v for v in range(dom[j]) if v != a[j]] for j in idx]):
            edits.append(frozenset(zip(idx, vals)))
    defeat = [E for E in edits if not f(setv(a, E))]
    mindef = [E for E in defeat if not any(F < E for F in defeat)]
    pairs = sorted({p for E in mindef for p in E})
    # minimal transversals of mindef (exclusion certificates)
    trans = []
    for k in range(len(pairs) + 1):
        for P in itertools.combinations(pairs, k):
            P = frozenset(P)
            if all(E & P for E in mindef) and not any(T <= P for T in trans):
                trans.append(P)
    # exact-value certificates
    def certifies(S):
        return all(f(y) for y in C if all(y[j] == a[j] for j in S))
    excert = [frozenset(S) for k in range(n + 1) for S in itertools.combinations(range(n), k) if certifies(S)]
    minex = [S for S in excert if not any(T < S for T in excert)]
    out = {}
    for i in range(n):
        alts = [v for v in range(dom[i]) if v != a[i]]
        orig = any(f(b) and any(not f(setv(b, [(i, x)])) for x in alts) for b in C if b[i] == a[i])
        upd = False
        for b in C:
            if b[i] != a[i]: continue
            D = [j for j in range(n) if b[j] != a[j]]
            if not any(not f(setv(b, [(i, x)])) for x in alts): continue
            if all(f(setv(a, [(j, b[j]) for j in Wp])) for k in range(len(D) + 1) for Wp in itertools.combinations(D, k)):
                upd = True; break
        mod = any(not f(setv(a, [(i, x)])) for x in alts)
        out[i] = dict(orig=orig, upd=upd, mod=mod,
                      edit=any(i in {j for j, _ in E} for E in mindef),
                      excl_some=any(i in {j for j, _ in T} for T in trans),
                      exact_some=any(i in S for S in minex),
                      exact_every=bool(minex) and all(i in S for S in minex),
                      excl_pair_every=any(all((i, x) in T for T in trans) for x in alts))
    return out

def run(dom, exhaustive, samples=0, seed=0):
    C = configs(dom); m = len(C)
    rng = random.Random(seed)
    tables = (itertools.product([0, 1], repeat=m) if exhaustive else
              (tuple(rng.randint(0, 1) for _ in range(m)) for _ in range(samples)))
    bad = {}
    count = 0
    for t in tables:
        tab = dict(zip(C, t)); f = lambda y: tab[y] == 1
        for a in C:
            if not f(a): continue
            for i, r in analyse(dom, f, a).items():
                count += 1
                checks = {
                    'upd<->edit': r['upd'] == r['edit'],
                    'edit<->excl_some': r['edit'] == r['excl_some'],
                    'mod<->excl_pair_every': r['mod'] == r['excl_pair_every'],
                    'upd<->exact_some': r['upd'] == r['exact_some'],
                    'mod<->exact_every': r['mod'] == r['exact_every'],
                }
                for k, ok in checks.items():
                    if not ok and k not in bad: bad[k] = (t, a, i, r)
    print(dom, 'cases', count)
    for k in ['upd<->edit', 'edit<->excl_some', 'mod<->excl_pair_every', 'upd<->exact_some', 'mod<->exact_every']:
        print('  ', k, 'HOLDS' if k not in bad else ('FAILS e.g. a=%s i=%s %s' % (bad[k][1], bad[k][2], bad[k][3])))

if __name__ == '__main__':
    run((2, 2, 2), True)
    run((2, 3), True)
    run((3, 3), True)
    run((2, 2, 3), True)
    run((2, 2, 2, 2), False, 3000, 1)
    run((3, 3, 2), False, 2000, 2)
    run((2, 3, 4), False, 500, 3)
