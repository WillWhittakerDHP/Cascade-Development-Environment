"""Classes of the 64 loopless digraphs on 3 labelled vertices under several observation regimes."""
from itertools import product
A = [(i, j) for i in range(3) for j in range(3) if i != j]
def reach(m):
    r = [[i == j for j in range(3)] for i in range(3)]
    for k, (i, j) in enumerate(A):
        if m >> k & 1: r[i][j] = True
    for k in range(3):
        for i in range(3):
            for j in range(3): r[i][j] = r[i][j] or (r[i][k] and r[k][j])
    return tuple(map(tuple, r))
R = [reach(m) for m in range(64)]
bit = [all(map(all, r)) for r in R]
def parti(m): return tuple(R[m][i][j] and R[m][j][i] for i, j in A)
P = [parti(m) for m in range(64)]
def weak(m):
    s = m
    for k, (i, j) in enumerate(A):
        if m >> k & 1: s |= 1 << A.index((j, i))
    return R[s]
G, S = range(64), range(64)
n = lambda f: len({f(g) for g in G})
regimes = {
 "bit now": lambda g: bit[g],
 "strong components now": lambda g: P[g],
 "reachability now": lambda g: R[g],
 "bit, all overlays": lambda g: tuple(bit[g | k] for k in S),
 "components, all overlays": lambda g: tuple(P[g | k] for k in S),
 "bit, all deletions": lambda g: tuple(bit[g & d] for d in S),
 "components, all deletions": lambda g: tuple(P[g & d] for d in S),
 "reachability, all deletions": lambda g: tuple(R[g & d] for d in S),
 "bit, deletion then overlay": lambda g: tuple(bit[g & d | k] for d in S for k in S),
 "bit, all overlays and all deletions": lambda g: tuple(bit[g | k] for k in S) + tuple(bit[g & d] for d in S),
 "weak components now": lambda g: weak(g),
 "bit, one-arc deletions at most": lambda g: (bit[g],) + tuple(bit[g & ~(1 << k)] for k in range(6)),
 "bit, one-arc additions at most": lambda g: (bit[g],) + tuple(bit[g | (1 << k)] for k in range(6)),
 "components, one-arc additions": lambda g: (P[g],) + tuple(P[g | (1 << k)] for k in range(6)),
}
for k, f in regimes.items(): print(f"{k:36s}{n(f)}")
