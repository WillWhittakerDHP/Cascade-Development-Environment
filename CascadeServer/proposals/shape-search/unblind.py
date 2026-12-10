import json,sys,re,collections
key={r['rid']:r for r in json.load(open('review_key.json'))}
known=set(re.findall(r'R\d{3}',open('baseline.txt').read().split('known before review (co-mentioned):')[1].split('\n')[0]))
GEN={'R056','R068'}
def load(f):
    out={}
    for l in open(f):
        m=re.match(r'\s*(R\d{3})\s*\|\s*(\w+)\s*\|\s*(\w+)\s*\|\s*(\w+)',l)
        if m: out[m[1]]=(m[2].upper(),m[3].lower(),m[4].lower())
    return out
revs={n:load(n+'.txt') for n in sys.argv[1:]}
groups=[r for r in key if not key[r]['control']]
print('known',len(known),sorted(known))
for n,v in revs.items():
    missing=[r for r in key if r not in v]
    ctl={r:v.get(r) for r in key if key[r]['control']}
    cand=[r for r in groups if r in v and v[r][0] in('SAME','PARALLEL') and v[r][1]=='yes']
    new=[r for r in cand if r not in known]
    newf=[r for r in new if r not in GEN]
    vc=collections.Counter(v[r][0] for r in groups if r in v)
    print(f'== {n}: missing {missing} controls {ctl}')
    print(f'   verdicts {dict(vc)}; candidates {len(cand)}; new (not known) {len(new)}/{len(groups)} = {len(new)/len(groups):.2%}; excl generated {len(newf)}/{len(groups)-len(GEN)} = {len(newf)/(len(groups)-len(GEN)):.2%}')
if len(revs)==2:
    a,b=revs.values()
    dis=[r for r in groups if a.get(r,('?',))[0]!=b.get(r,('?',))[0]]
    both=[r for r in groups if r not in known and all(v.get(r,('',''))[0] in('SAME','PARALLEL') and v.get(r,('',''))[1]=='yes' for v in (a,b))]
    print('disagreements (verdict)',len(dis)); print('both-new-candidates',len(both),f'{len(both)/len(groups):.2%}')
    print('dis list',[(r,a.get(r,('?',))[0],b.get(r,('?',))[0]) for r in dis])
