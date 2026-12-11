"""B035: partial three-bit verdict tables with both a proper relative AND split and a
proper relative OR split (hull tests of B3A08.Critic.relSplits_iff_hull) and an admitted
verdict-changing single flip for every bit.  Entries: 1 yes, 0 no, None excluded."""
import itertools, sys
n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
rows = list(itertools.product((0, 1), repeat=n))

def two_block_partitions(n):
    idx = list(range(n))
    out = []
    for mask in range(1, 2 ** n - 1):
        A = tuple(i for i in idx if mask >> i & 1)
        B = tuple(i for i in idx if not mask >> i & 1)
        if 0 in A:
            out.append((A, B))
    return out

PARTS = two_block_partitions(n)

def splits(pos, neg, part):
    # AND along part: no row of neg lies in the product of the projections of pos
    projs = [set(tuple(r[i] for i in blk) for r in pos) for blk in part]
    for r in neg:
        if all(tuple(r[i] for i in blk) in pr for blk, pr in zip(part, projs)):
            return False
    return True

def and_parts(T):
    D1 = [r for r in rows if T[r] == 1]; D0 = [r for r in rows if T[r] == 0]
    return [p for p in PARTS if splits(D1, D0, p)]

def or_parts(T):
    D1 = [r for r in rows if T[r] == 1]; D0 = [r for r in rows if T[r] == 0]
    return [p for p in PARTS if splits(D0, D1, p)]

def flips(T):
    for i in range(n):
        ok = False
        for r in rows:
            s = list(r); s[i] ^= 1; s = tuple(s)
            if T[r] is not None and T[s] is not None and T[r] != T[s]:
                ok = True; break
        if not ok:
            return False
    return True

def maj(r):
    return int(sum(r) * 2 > n)

def conj_of_threshold(T):
    # restriction of x -> [sum(x xor m) >= k] for some mask m and threshold k (perms trivial: symmetric)
    for m in itertools.product((0, 1), repeat=n):
        for k in range(n + 2):
            if all(T[r] is None or T[r] == int(sum(a ^ b for a, b in zip(r, m)) >= k) for r in rows):
                return (m, k)
    return None

if __name__ == "__main__":
    hits = []
    for vals in itertools.product((None, 0, 1), repeat=len(rows)):
        T = dict(zip(rows, vals))
        if not flips(T):
            continue
        a = and_parts(T)
        if not a:
            continue
        o = or_parts(T)
        if not o:
            continue
        hits.append((T, a, o))
    print("n", n, "hits", len(hits))
    bad = [h for h in hits if conj_of_threshold(h[0]) is None]
    print("not threshold restrictions:", len(bad))
    from collections import Counter
    ks = Counter(conj_of_threshold(h[0])[1] for h in hits if conj_of_threshold(h[0]))
    print("thresholds used", ks)
    adm = Counter(sum(v is not None for v in h[0].values()) for h in hits)
    print("admitted-size histogram", sorted(adm.items()))
    # canonical example check
    for T, a, o in hits[:3]:
        print({''.join(map(str, r)): T[r] for r in rows}, a, o)
