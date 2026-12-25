"""Future-equivalence classes of configurations (occupancy, conditions), observed at role level, by class of operation."""
from itertools import product, combinations
def configs(R,K,V,ev):
    occs=product(([None] if ev else [])+list(range(K)),repeat=R)
    if ev: occs=[o for o in occs if len([k for k in o if k is not None])==len({k for k in o if k is not None})]
    return [(o,c) for o in occs for c in product(range(V),repeat=K)]
def rep(k,v,s): c=list(s[1]); c[k]=v; return (s[0],tuple(c))
def ins(r,k,s,ev):
    o=[None if ev and x==k else x for x in s[0]]; o[r]=k; return (tuple(o),s[1])
def letters(cls,R,K,V,ev):
    L=[]
    if 'repair' in cls: L+=[lambda s,k=k,v=v:rep(k,v,s) for k in range(K) for v in range(V)]
    if 'repairRole' in cls: L+=[lambda s,r=r,v=v:s if s[0][r] is None else rep(s[0][r],v,s) for r in range(R) for v in range(V)]
    if 'install' in cls: L+=[lambda s,r=r,k=k:ins(r,k,s,ev) for r in range(R) for k in range(K)]
    return L
def partition(C,L):
    col={s:tuple(None if k is None else s[1][k] for k in s[0]) for s in C}
    while True:
        new={s:(col[s],)+tuple(col[f(s)] for f in L) for s in C}
        ids={}; new={s:ids.setdefault(x,len(ids)) for s,x in new.items()}
        if len(ids)==len(set(col.values())): return new
        col=new
def n(p): return len(set(p.values()))
A=['install'],['repairRole'],['repair'],['repair','install'],['repairRole','install'],['repair','repairRole']
for ev in (0,1):
    for z in ((1,2,2),(2,2,2),(2,3,2)):
        C=configs(*z,ev); P={tuple(a):partition(C,letters(a,*z,ev)) for a in A}
        meet=lambda a,b:len({(P[a,][s],P[b,][s]) for s in C})
        print('evicting' if ev else 'total   ',z,'configs',len(C),{'+'.join(a):n(p) for a,p in P.items()},
              'meets rep&ins',meet('repair','install'),'role&ins',meet('repairRole','install'),'rep&role',meet('repair','repairRole'))
# monoids generated at total occupancy
def monoid(gens,N):
    e=tuple(range(N)); seen={e:()}; q=[e]
    for x in q:
        for i,g in enumerate(gens):
            y=tuple(g[a] for a in x)
            if y not in seen: seen[y]=seen[x]+(i,); q.append(y)
    return seen
C=configs(2,2,2,0); ix={s:i for i,s in enumerate(C)}
def gens(cls): return [tuple(ix[f(s)] for s in C) for f in letters(cls,2,2,2,0)]
M=monoid(gens(['repairRole','install']),16)
print('monoid sizes at (2,2,2): roleRepair+install',len(M),' roleRepair',len(monoid(gens(['repairRole']),16)),' install',len(monoid(gens(['install']),16)),' longest shortest word',max(map(len,M.values())))
