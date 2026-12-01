import sys, json
sys.path.insert(0, "/home/claude/critic/CascadeLab")
from cascadelab.book1 import oracle, transform
doc = {"input": {"nDesc": 1, "cands": [[0]], "org": {"n": 1, "sub": [[]], "mu": [[0]]}},
       "queries": [{"name": "e", "body": ["exists", 5]}]}
t, info = transform.relabel_bearers(doc, 1, offset=5)
print("map", info["map"], "expect:", info["expect"])
print("base       ", oracle.ask(doc["input"], doc["queries"][0])["possible"])
print("transformed", oracle.ask(t["input"], t["queries"][0])["possible"], json.dumps(t["queries"][0]))
