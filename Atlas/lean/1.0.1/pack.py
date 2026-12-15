from pathlib import Path
import gzip,json,base64,collections
m=[];d=[];t={};mod={}
for i in range(len(list(Path('.').glob('graph[0-9]*.txt')))):
 for s in Path('graph%d.txt'%i).read_text().splitlines():
  if s.startswith('@'):
   name_, imports=s[1:].split('\t')
   mod[name_]=len(m); m.append([name_,imports.split()])
  else:
   name,k,ty,val=json.loads(s)
   t[name]=len(d)
   d.append([name,len(m)-1,k,ty.split('\t') if ty else [],val.split('\t') if val else []])
for l in m:l[1]=[mod[v] for v in l[1] if v in mod]
missing=set()
for a in d:
 for j in [3,4]:
  missing.update(v for v in a[j] if v not in t)
  a[j]=[t[v] for v in a[j] if v in t]
g={'build':'1.0.1+lean4.36.0-1657eb89fad5eb75','modules':m,'declarations':d}
blob=json.dumps(g,separators=(',',':'),ensure_ascii=False).encode()
b=base64.b64encode(gzip.compress(blob,mtime=0)).decode()
print(len(m),len(d),len(t),len(missing),len(blob),len(b),d[t['Cascade.TreeFamily.Tree.fieldEq_cut']])
Path("index.gz.b64").write_text(b)
