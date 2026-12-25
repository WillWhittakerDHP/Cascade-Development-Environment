"""Classes of 4,096 cost tables (3 values b, 2 answers q, costs 0,1,2,top) by the field of best answers under penalties,
and by the records SameRecord / SameRecordFin of CascadeMemory/RankedRuns/PenalizedField."""
from itertools import product
T=float('inf'); B=range(3)
tabs=[(t[:3],t[3:]) for t in product((0,1,2,T),repeat=6)]
def field(c,r):
    m=min(c[q][b]+r[b] for q in (0,1) for b in B)
    return tuple(m<T and any(c[q][b]+r[b]==m for b in B) for q in (0,1))
def classes(vals):
    R=list(product(vals,repeat=3)); return len({tuple(field(c,r) for r in R) for c in tabs})
def rec(c):
    m=[min(c[0][b],c[1][b]) for b in B]; F=[b for b in B if m[b]<T]
    S={b:(c[0][b]==m[b],c[1][b]==m[b]) for b in F}
    var=len(set(S.values()))>1
    return (tuple(F),tuple(S.items()),tuple(m[b]-m[F[0]] for b in F) if var else None),var,S
def recfin(c):
    r,var,S=rec(c); return r if var else (bool(S),tuple(set(S.values())))
for name,v in (('{0,1,2,top}',(0,1,2,T)),('{0,1,top}',(0,1,T)),('{0,1,2,3}',range(4)),('{0,1,2}',range(3)),('{0..4}',range(5))):
    print('penalties',name,classes(v))
print('SameRecord',len({rec(c)[0] for c in tabs}),' SameRecordFin',len({recfin(c) for c in tabs}))
