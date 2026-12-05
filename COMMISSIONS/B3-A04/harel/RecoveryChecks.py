from itertools import product, combinations
A = (3,4)
D = (5,6,7)
configs = tuple(product(A,D))
nodes = range(8)
def mask(c):
    return frozenset((0,1,2,*c))
def model_step(s,t,g,c):
    entries = c
    active = g is None or g in mask(entries)
    if not active or s not in entries:
        return entries, False
    return tuple(t if x == s else x for x in entries), True
def mask_step(s,t,g,c):
    m = mask(c)
    if s not in m or (g is not None and g not in m):
        return m, False
    return (m-{s})|{t}, True
pairs = []
for s,t in product(nodes,repeat=2):
    def ok(g,c):
        new, fired = model_step(s,t,g,c)
        return new in configs and mask_step(s,t,g,c) == (mask(new),fired)
    free = all(ok(None,c) for c in configs)
    all_guards = all(ok(g,c) for g,c in product((*nodes,None),configs))
    assert free == all_guards == ((s in A and t in A) or (s in D and t in D))
    if all_guards:
        pairs.append((s,t))
ops = tuple(product(A,D))
separating = 0
def powerset(seq):
    for k in range(len(seq)+1):
        yield from combinations(seq,k)
def move(op,c):
    s,g = op
    return (7-s,g) if c==(s,g) else c
for menu in powerset(ops):
    def signature(c):
        return c[0], tuple(move(op,c)[0] for op in menu)
    signatures = {signature(c) for c in configs}
    counts = [sum(s==a for s,g in menu) for a in A]
    assert len(signatures)==sum(min(k+1,3) for k in counts)
    for c,e in product(configs,repeat=2):
        if signature(c)==signature(e):
            assert all(signature(move(t,c))==signature(move(t,e)) for t in menu)
    separating += len(signatures)==6
sufficient=0
for family in powerset(configs):
    groups = [{move((4,7),c)[0] for c in family if c[0]==a} for a in A]
    ok=all(len(group)<=1 for group in groups)
    assert ok == (not ((4,7) in family and ((4,5) in family or (4,6) in family)))
    sufficient+=ok
print("Endpoint pairs passing all nine guards over all configurations:",len(pairs),"/ 64.")
print("Separating singleton-guard menus:",separating,"/ 64. All observed kernels stable under their menu.")
print("Families permitting A-only beta decoding:",sufficient,"/ 64.")
