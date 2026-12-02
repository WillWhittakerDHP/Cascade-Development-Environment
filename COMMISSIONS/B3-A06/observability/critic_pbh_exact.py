#!/usr/bin/env python3
# Run from repo root: python3 -I -B COMMISSIONS/B3-A06/observability/critic_pbh_exact.py COMMISSIONS/B3-A06/observability/check.py
"""Critic re-check of check.py part 4: re-run the same pattern/draw loop with the same seed
sequence, and for every draw counted as 'PBH passes, Eq.3 fails' decide PBH exactly where possible."""
import importlib.util, sys, itertools, random
spec = importlib.util.spec_from_file_location("chk", sys.argv[1]); chk = importlib.util.module_from_spec(spec)
sys.argv = [sys.argv[0]]; spec.loader.exec_module(chk)
from fractions import Fraction as Q
import numpy as np
def matpow(A,k):
    n=len(A); P=[[Q(int(i==j)) for j in range(n)] for i in range(n)]
    for _ in range(k): P=chk.matmul(P,A)
    return P
rng = random.Random(20261202)
# replay part1..part3 rng consumption
chk.part3(rng)
n, draws = 3, 3
tot=nil=nonnil=exact_pass=0; nonnil_examples=[]
for bits in range(1 << 9):
    pat = [[(bits >> (i*n+j)) & 1 for j in range(n)] for i in range(n)]
    for s,t in itertools.product(range(n), range(n)):
        if s==t: continue
        outs=[]
        for _ in range(draws):
            A=[[pat[i][j]*rng.choice([-3,-2,-1,1,2,3,5,7]) for j in range(n)] for i in range(n)]
            C=[[int(j==s) for j in range(n)]]; F=[[int(j==t) for j in range(n)]]
            e3=chk.eq3(A,C,F); eig=np.linalg.eigvals(np.array(A,dtype=float)); ok=True
            for lam in eig:
                L=lam*np.eye(n)-np.array(A,dtype=float)
                if chk.num_rank(np.vstack([L,C,F]))!=chk.num_rank(np.vstack([L,C])): ok=False
            outs.append((ok,e3,A,C,F))
        if all(p and not e for p,e,*_ in outs):
            tot+=1
            for _,_,A,C,F in outs:
                if all(v==0 for r in matpow(A,3) for v in r):
                    nil+=1; exact_pass += chk.pbh(A,C,F,0)
                else:
                    nonnil+=1; nonnil_examples.append(A) if len(nonnil_examples)<3 else None
print({"discrepant_patterns":tot,"draws_nilpotent":nil,"exact_pbh_pass_at_0":exact_pass,"draws_not_nilpotent":nonnil,"examples":nonnil_examples})

# exact PBH for all discrepant draws: char poly via Faddeev-LeVerrier, rational roots, exact rank test
def charpoly(A):
    n=len(A); M=[[Q(0)]*n for _ in range(n)]; c=[Q(1)]; I=[[Q(int(i==j)) for j in range(n)] for i in range(n)]
    AM=None
    for k in range(1,n+1):
        M=[[ (chk.matmul(A,M)[i][j] if k>1 else 0) + c[-1]*I[i][j] for j in range(n)] for i in range(n)]
        AM=chk.matmul(A,M); ck=-sum(AM[i][i] for i in range(n))/k; c.append(ck)
    return c  # x^n + c1 x^{n-1} + ...
def ev(c,x): return sum(ci*x**(len(c)-1-i) for i,ci in enumerate(c))
def divisors(m):
    m=abs(int(m)); return [d for d in range(1,m+1) if m%d==0] or [1]
rng = random.Random(20261202); chk.part3(rng)
allrat=exactok=0; bad=[]
for bits in range(1 << 9):
    pat = [[(bits >> (i*n+j)) & 1 for j in range(n)] for i in range(n)]
    for s,t in itertools.product(range(n), range(n)):
        if s==t: continue
        outs=[]
        for _ in range(draws):
            A=[[pat[i][j]*rng.choice([-3,-2,-1,1,2,3,5,7]) for j in range(n)] for i in range(n)]
            C=[[int(j==s) for j in range(n)]]; F=[[int(j==t) for j in range(n)]]
            e3=chk.eq3(A,C,F); eig=np.linalg.eigvals(np.array(A,dtype=float)); ok=True
            for lam in eig:
                L=lam*np.eye(n)-np.array(A,dtype=float)
                if chk.num_rank(np.vstack([L,C,F]))!=chk.num_rank(np.vstack([L,C])): ok=False
            outs.append((ok,e3,A,C,F))
        if all(p and not e for p,e,*_ in outs):
            for _,_,A,C,F in outs:
                c=charpoly(A)
                # integer coefficients; candidate integer roots divide constant term (monic)
                cands={0}|{s*d for d in divisors(c[-1]) for s in (1,-1)} if c[-1]!=0 else {0}|{s*d for k in range(len(c)) for d in divisors(c[k] or 1) for s in (1,-1)}
                roots=[r for r in cands if ev(c,Q(r))==0]
                # multiplicity check by synthetic division
                poly=c[:]; mult=0
                for r in roots:
                    while True:
                        q=[poly[0]]
                        for a in poly[1:]: q.append(a+q[-1]*r)
                        if q[-1]==0 and len(poly)>1: poly=q[:-1]; mult+=1
                        else: break
                if mult==3:
                    allrat+=1; exactok+= all(chk.pbh(A,C,F,r) for r in roots)
                else: bad.append(A)
print({"draws_all_rational_eigs":allrat,"exact_pbh_pass":exactok,"irrational_cases":bad[:3]})
