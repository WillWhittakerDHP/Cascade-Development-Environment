#!/usr/bin/env python3
"""Partition every library module of the candidate into Book I / Book II / combined, from the compiled
import graph, and write a TSV.  usage: python3 -I scripts/book_partition.py GRAPH_ALL.tsv OUT.tsv
Book I = the import closure of `BookI`.  Book II = the closure of `BookII` minus Book I.  Combined = every
other library module (the executable routes over interpreted organizations, entry points, cases, audit)."""
import sys
EXT=("Init","Std","Lean","Lake","Mathlib","Batteries","Aesop","Qq","ProofWidgets","Plausible","LeanSearchClient","ImportGraph")
g={}
for line in open(sys.argv[1]):
    m,_,imps=line.rstrip("\n").partition("\t"); g[m]=[i for i in imps.split(",") if i]
def cl(r):
    s,st=set(),[r]
    while st:
        x=st.pop()
        if x in s: continue
        s.add(x); st.extend(g.get(x,[]))
    return s
lib=[m for m in g if m.split(".")[0] not in EXT]
I=cl("BookI"); II=cl("BookII")-I
rows=[]
for m in sorted(lib):
    b="I" if m in I else ("II" if m in II else "combined")
    harel = any(x in ("Cascade.FinHigraph","Cascade.PriorArt.Harel") for x in cl(m))
    rows.append((m,b,"yes" if harel else "no"))
with open(sys.argv[2],"w") as f:
    f.write("module\tbook\treaches_higraph_or_harel\n")
    for r in rows: f.write("\t".join(r)+"\n")
from collections import Counter
print(Counter(r[1] for r in rows)); print("combined modules reaching the higraph:", sum(1 for r in rows if r[1]=="combined" and r[2]=="yes"))
