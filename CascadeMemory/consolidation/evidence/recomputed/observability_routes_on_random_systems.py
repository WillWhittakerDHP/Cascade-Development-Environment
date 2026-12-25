"""3,000 seeded rational systems through CascadeLab's observability instrument.  Usage: python3 FILE REPO [SEED] [COUNT]"""
import random, sys, collections
sys.path.insert(0,sys.argv[1]+'/CascadeLab')
from cascadelab.finite import observability as ob
seed=int(sys.argv[2]) if len(sys.argv)>2 else 7; N=int(sys.argv[3]) if len(sys.argv)>3 else 3000
rng=random.Random(seed); c=collections.Counter(); ex=[]
for _ in range(N):
    n,p=rng.randint(1,4),rng.randint(1,2)
    s={"A":[[rng.choice([0,0,0,1,-1,2,-2,3]) for _ in range(n)] for _ in range(n)],"C":[[rng.choice([0,0,1,-1,2]) for _ in range(n)] for _ in range(p)],
       "F":[[rng.choice([0,0,1,-1]) for _ in range(n)]],"witness_bound":1}
    r=ob.analyze(s); so,t=r["state_observable"],r["target_recoverable"]
    c['disagree']+=(not so["agree"]) or (not t["agree"])
    modes=so["routes"]["pbh"].get("unobservable_modes") or []
    c['nonlinear mode']+=any('^' in m for m in modes)
    if t["pbh_rowspace_diagnostic"]["holds"] and t["answer"] is False: c['false pass']+=1; ex.append((s["A"],s["C"],s["F"],modes))
print(dict(c)); [print(e) for e in ex]
