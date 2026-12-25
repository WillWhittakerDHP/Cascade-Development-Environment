"""Instruments of Cascade.Inquiry.DisturbingTests.Modes.inst with 3 modes, state (mode, bit).
M reads the mode (instrument 2 also clears the bit); T j reads the bit, except False when j is the mode; it clears the bit.
Counts Boolean targets settled adaptively and by a fixed list (exact, by closure), and lists of length <= 4 whose
partitions differ between the instruments."""
from itertools import product, combinations
X = [(m, b) for m in range(3) for b in (0, 1)]
T = ['M', 0, 1, 2]
def step(e, x, destroy):
    m, b = x
    if e == 'M': return ('m', m), ((m, 0) if destroy else x)
    return ('b', 0 if m == e else b), (m, 0)
def transcript(w, x, d):
    out = []
    for e in w:
        r, x = step(e, x, d); out.append(r)
    return tuple(out)
def adaptive(D, d):
    # least fixed point on positions: D = set of (state, state, still to be told apart) pairs, as frozenset
    pos, todo, succ = {D}, [D], {}
    while todo:
        C = todo.pop(); succ[C] = []
        for e in T:
            br = {}
            for u, v in C:
                (r, u2), (s, v2) = step(e, u, d), step(e, v, d)
                if r == s: br.setdefault(r, set()).add((u2, v2))
            br = [frozenset(b) for b in br.values()]
            succ[C].append(br)
            for b in br:
                if b not in pos: pos.add(b); todo.append(b)
    won, ch = {frozenset()}, True
    while ch:
        ch = False
        for C in pos:
            if C not in won and any(all(b in won for b in br) for br in succ.get(C, [])): won.add(C); ch = True
    return D in won
def fixed(D, d):
    seen, todo = {D}, [D]
    while todo:
        C = todo.pop()
        if not C: return True
        for e in T:
            n = frozenset((step(e,u,d)[1], step(e,v,d)[1]) for u, v in C if step(e,u,d)[0] == step(e,v,d)[0])
            if n not in seen: seen.add(n); todo.append(n)
    return False
for d in (False, True):
    a = f = 0
    for g in product((0, 1), repeat=6):
        t = dict(zip(X, g)); D = frozenset((x, y) for x in X for y in X if t[x] != t[y])
        a += adaptive(D, d); f += fixed(D, d)
    print("instrument", 1 + d, "Boolean targets: adaptive", a, "fixed", f)
def part(w, d): return tuple(transcript(w, x, d) == transcript(w, y, d) for x, y in combinations(X, 2))
L = [w for n in range(5) for w in product(T, repeat=n)]
diff = [w for w in L if part(w, False) != part(w, True)]
print("lists of length <= 4:", len(L), "differing:", len(diff), "all M-first with an assay:",
      set(diff) == {w for w in L if w and w[0] == 'M' and any(e != 'M' for e in w)})
