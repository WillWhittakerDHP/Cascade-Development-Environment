"""B035: four Boolean coordinates, AND along {0,1}|{2,3}, OR along {0,2}|{1,3} (all four cells
a={0}, b={1}, c={2}, d={3} nonempty).  Every admitted table with both splits along these
partitions is a restriction of the agreement set of f(x0,x1)&g(x2,x3) with p(x0,x2)|q(x1,x3).
Single-flip witnesses only disappear under restriction, so it suffices to test the maximal
agreement sets.  Also: the ternary same-singleton example."""
import itertools
rows = list(itertools.product((0, 1), repeat=4))
def fn(k, u, v):
    return (k >> (2 * u + v)) & 1
count = 0; examples = []
for f, g, p, q in itertools.product(range(16), repeat=4):
    T = {}
    for r in rows:
        a = fn(f, r[0], r[1]) & fn(g, r[2], r[3])
        o = fn(p, r[0], r[2]) | fn(q, r[1], r[3])
        T[r] = a if a == o else None
    ok = True
    for i in range(4):
        w = False
        for r in rows:
            s = list(r); s[i] ^= 1; s = tuple(s)
            if T[r] is not None and T[s] is not None and T[r] != T[s]:
                w = True; break
        if not w:
            ok = False; break
    if ok:
        count += 1
        if len(examples) < 3:
            examples.append((f, g, p, q, {''.join(map(str, r)): T[r] for r in rows}))
print("crossing (2,2)x(2,2) maximal agreement sets with all four flip witnesses:", count)
for e in examples:
    print(e)

# ternary same-singleton example: x0 in {a,b,c}, AND {0}|{1,2}, OR {0}|{1,2}
F = {'a': 1, 'b': 1, 'c': 0}; P = {'a': 0, 'b': 1, 'c': 0}
g = lambda x, y: x ^ y; qf = lambda x, y: (1 - x) & y
T = {}
for v in 'abc':
    for x, y in itertools.product((0, 1), repeat=2):
        A = F[v] & g(x, y); O = P[v] | qf(x, y)
        T[(v, x, y)] = A if A == O else None
adm = {k: v for k, v in T.items() if v is not None}
print("ternary admitted:", adm)
def flipw(i, vals):
    for r in adm:
        for t in vals:
            s = list(r); s[i] = t; s = tuple(s)
            if s != r and s in adm and adm[s] != adm[r]:
                return (r, s)
    return None
print("flip witnesses:", flipw(0, 'abc'), flipw(1, (0, 1)), flipw(2, (0, 1)))
# confirm no proper split other than {0}|{1,2} would be needed: check hull tests for both forms
D1 = [r for r in adm if adm[r]]; D0 = [r for r in adm if not adm[r]]
def splits(pos, neg, part):
    projs = [set(tuple(r[i] for i in blk) for r in pos) for blk in part]
    return not any(all(tuple(r[i] for i in blk) in pr for blk, pr in zip(part, projs)) for r in neg)
for part in [((0,), (1, 2)), ((1,), (0, 2)), ((2,), (0, 1))]:
    print(part, "AND", splits(D1, D0, part), "OR", splits(D0, D1, part))
