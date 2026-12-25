"""Counts of answer tables for grounds under withdrawal (survives G S: some ground of G is disjoint from S)."""
from itertools import combinations
def subsets(d): return range(1<<d)
def surv(A,d): return sum(1<<S for S in subsets(d) if not A&S)          # mask over withdrawn sets
def families(d, grounds, m=None):
    level={0}; seen={0}; k=0; out=[]
    while level and (m is None or k<m):
        level={x|g for x in level for g in grounds}-seen; seen|=level; k+=1; out.append(set(seen))
    return seen if m is None else out
def ranks(d,p): return sum(1<<S for S in subsets(d) if p(bin(S).count('1')))
d=4; allm=families(d,[surv(A,d) for A in subsets(d)])
print('d=4 tables through rank h=1..4:',[len({x&ranks(d,lambda r:r<=h) for x in allm}) for h in range(1,5)])
print('d=4 h=2 grounds of <=r, r=0..4:',[len({x&ranks(d,lambda k:k<=2) for x in families(d,[surv(A,d) for A in subsets(d) if bin(A).count('1')<=r])}) for r in range(5)])
d=5; lev=families(d,[surv(A,d) for A in subsets(d)],7)
while len(lev)<7: lev.append(lev[-1])
for h in (2,4):
    low=ranks(d,lambda r:r<h); top=ranks(d,lambda r:r==h)
    print(f'd=5 h={h} resilient below h, at most m=1..7 grounds:',[len({x&top for x in L if x&low==low}) for L in lev])
