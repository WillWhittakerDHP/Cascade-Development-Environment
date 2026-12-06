from itertools import combinations, product

# Finite co-reference code check, including a null referent.
tokens = range(3)
worlds = list(product([None, *tokens], repeat=2))
count = 0
for u in worlds:
    for v in worlds:
        family = (u, v)
        edges = {(a, b) for a, b in family if a is not None and b is not None and a != b}
        for f in product(range(2), repeat=3):
            def same(a, b):
                return a is not None and b is not None and a == b
            def code(a):
                return None if a is None else f[a]
            keeps = all(same(a,b) == same(code(a),code(b)) for a,b in family)
            assert keeps == all(f[a] != f[b] for a,b in edges)
            count += 1
print("co-reference checks", count)

# For three tokens, verify that the signed quotient and direct enumeration agree on the minimum.
pairs = list(combinations(tokens, 2))
count = 0
for signs in product(range(4), repeat=len(pairs)):
    eq = {p for p,s in zip(pairs,signs) if s & 1}
    ne = {p for p,s in zip(pairs,signs) if s & 2}
    comp = list(tokens)
    for a,b in eq:
        old,new = comp[a],comp[b]
        comp = [new if x==old else x for x in comp]
    minimum = lambda test: next((k for k in range(1,4) if any(test(f) for f in product(range(k),repeat=3))),None)
    direct = minimum(lambda f: all(f[a]==f[b] for a,b in eq) and all(f[a]!=f[b] for a,b in ne))
    via_graph = minimum(lambda f: all(f[comp[a]]!=f[comp[b]] for a,b in ne))
    assert direct == via_graph
    count += 1
print("quotient conflict tests", count)
