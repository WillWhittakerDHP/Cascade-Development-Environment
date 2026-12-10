import json, sys, time, collections
sys.path.insert(0, 'scratch')
import shapes as SH
idx = [json.loads(l) for l in open('/lab/directory/refs/references.jsonl')]
t0 = time.time()
g1, s1 = SH.build(idx)
t1 = time.time()
unf = {}
for l in open(sys.argv[1] if len(sys.argv) > 1 else 'scratch/t2_all_d2.jsonl'):
    d = json.loads(l)
    if 'type' in d: unf[d['name']] = d
idx2 = []
cov = collections.Counter()
for d in idx:
    if d.get('kind') == 'theorem' and not SH.is_generated(d):
        u = unf.get(d['name'])
        cov['in_index'] += 1
        if u: cov['extracted'] += 1; cov['changed'] += u['unfolds'] > 0
    u = unf.get(d['name'])
    if u: d = dict(d, type=u['type'], typeHash=None)
    idx2.append(d)
g2, s2 = SH.build(idx2)
t2 = time.time()
def mem(gs): return {m['name']: g['group'] for g in gs for m in g['members']}
m1, m2 = mem(g1), mem(g2)
sets1 = [frozenset(m['name'] for m in g['members']) for g in g1]
new = [g for g in g2 if not any(frozenset(m['name'] for m in g['members']) <= s for s in sets1)]
grown = [g for g in g2 if any(s < frozenset(m['name'] for m in g['members']) for s in sets1)]
lost = [s for s in sets1 if not any(s <= frozenset(m['name'] for m in g['members']) for g in g2)]
ctl = json.load(open('scratch/controls.json'))
same = lambda names, mm: len({mm.get(n) for n in names}) == 1 and mm.get(names[0]) is not None
print(json.dumps({"tier1": s1, "tier2": s2, "coverage": cov, "secs": {"tier1": round(t1-t0,2), "tier2": round(t2-t1,2)},
  "tier2_groups_not_in_tier1": len(new), "members_in_new": sum(len(g['members']) for g in new),
  "tier1_groups_grown": len(grown), "tier1_groups_split_or_lost": len(lost),
  "controls_together": {k: [same(v, m1), same(v, m2)] for k, v in ctl.items()},
  "R151_tier2_group_size": len({n for n in ctl['R151'] if n in m2})}, indent=1, default=str))
json.dump(new, open('scratch/t2_new_groups.json', 'w'))
for g in new[:12]:
    print(g['tokens'], g['kind'], [m['name'] for m in g['members']])
