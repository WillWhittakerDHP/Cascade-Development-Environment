import json, sys, collections
sys.path.insert(0, 'scratch'); import shapes as SH
idx = [json.loads(l) for l in open('/lab/directory/refs/references.jsonl')]
unf = {d['name']: d for d in map(json.loads, open('scratch/t2_all_d2.jsonl')) if 'type' in d}
g1, _ = SH.build(idx)
g2, _ = SH.build([dict(d, type=unf[d['name']]['type'], typeHash=None) if d['name'] in unf else d for d in idx])
inA = lambda m: m.startswith('Cascade.Language')
inB = lambda m: m.startswith('Combined.Public') or m == 'Ops' or m.startswith('Ops.')
def scoped(gs, f): return [[m['name'] for m in g['members']] for g in gs if all(f(m['module']) for m in g['members'])]
# names-only baseline within scope: same final component across modules
def names(f):
    by = collections.defaultdict(list)
    for d in idx:
        if d.get('kind') == 'theorem' and not SH.is_generated(d) and f(d['module']):
            by[d['name'].rsplit('.', 1)[-1]].append(d)
    return [[d['name'] for d in v] for v in by.values() if 2 <= len(v) <= 12 and len({d['module'] for d in v}) >= 2]
out = {}
for k, f in (('Language', inA), ('Public+Ops', inB)):
    out[k] = {'tier1': scoped(g1, f), 'tier2': scoped(g2, f), 'names_only': names(f)}
    print(k, {x: len(v) for x, v in out[k].items()})
json.dump(out, open('scratch/scope_groups.json', 'w'), indent=1)
for k in out:
    print('==', k, 'tier2:'); [print('  ', g) for g in out[k]['tier2']]
