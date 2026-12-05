from itertools import product, combinations

patterns = {tuple(int(p[i] == p[j]) for i, j in [(0,1),(1,2),(0,2)]) for p in product(range(3),repeat=3)}
bad = (1,1,0)
assert len(patterns) == 5 and bad not in patterns
for i,j in combinations(range(3),2):
    assert {(p[i],p[j]) for p in patterns} == set(product(range(2),repeat=2))
print("triangle partitions", sorted(patterns), "all three pair projections full")

cases = list(product(range(2),range(2),product(range(2),repeat=2),product(range(2),repeat=2)))
orig = [(a,b,v,k) for a,b,v,k in cases if k[a] and not v[b] and a == b]
merged = [(a,b,v,k) for a,b,v,k in cases if k[a] and not v[a]]
p=lambda fam,i: {c[2][c[i]] for c in fam}
assert p(orig,1) == {0} == p(merged,0) and p(merged,1) == {0,1}
print("old beta, merged literal beta, merged translated beta:",p(orig,1),p(merged,1),p(merged,0))
