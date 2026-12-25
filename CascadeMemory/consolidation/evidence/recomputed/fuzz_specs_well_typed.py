"""Python side of relational-fuzz on seeds 0-1999 (no Lean): how many generated specs are well typed.
Usage: python3 fuzz_specs_well_typed.py PATH_TO_CascadeLab"""
import sys; sys.path.insert(0, sys.argv[1])
from collections import Counter
from cascadelab.finite.relational_gen import gen
from cascadelab.relational_fuzz import python_side
py = python_side([gen(s) for s in range(2000)])
print("seeds 0-1999", Counter("well typed" if p.get("well_typed") else "ill typed" if "well_typed" in p else "spec error" for p in py), "over resource", sum("resource" in p for p in py))
print("seeds 0-39", Counter(p.get("well_typed") for p in py[:40]))
