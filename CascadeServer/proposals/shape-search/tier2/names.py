import json
new = json.load(open('scratch/t2_new_groups.json'))
last = lambda n: n.rsplit('.', 1)[-1]
hit = [g for g in new if len({last(m['name']) for m in g['members']}) == 1]
part = [g for g in new if g not in hit and any(last(a['name']).endswith(last(b['name'])) or last(b['name']).endswith(last(a['name'])) for a in g['members'] for b in g['members'] if a is not b)]
print('new groups', len(new), 'same last name', len(hit), 'suffix-related', len(part))
print('names-only misses:', [[m['name'] for m in g['members']] for g in new if g not in hit and g not in part])
