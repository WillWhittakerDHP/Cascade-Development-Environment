#!/usr/bin/env python3
"""Apply the caller moves of batches.py to a checkout, recording each one.

    move_callers.py CHECKOUT [BATCHES.py] [--log FILE]

BATCHES.py (default: batches.py beside this file) calls
    rep(file, old, new, count)   literal replacement; `count` is the exact number of occurrences expected
    rx(file, pattern, repl, count)   regular-expression replacement
with `file` relative to CascadeMemory/Successor (or to CascadeMemory).  A replacement whose text is not found, or
is found a different number of times, stops the run: the tree is not the one the batch was written for, and the
move has to be read again.  batches.py is the record of the moves made on 3f20db4e for Cascade cdcd895d; each
batch is headed by the adopted change it follows, so the same pattern can be reused for a later change.
"""
import json, pathlib, re, sys
args = sys.argv[1:]
LOG = None
if "--log" in args:
    i = args.index("--log")
    LOG = pathlib.Path(args[i + 1])
    del args[i:i + 2]
ROOT = pathlib.Path(args[0]) / "CascadeMemory"
BATCH = pathlib.Path(args[1]) if len(args) > 1 else pathlib.Path(__file__).with_name("batches.py")


def _p(f):
    p = ROOT / f
    if not p.exists():
        p = ROOT / "Successor" / f
    assert p.exists(), f
    return p


def _log(row):
    if LOG:
        with LOG.open("a") as h:
            h.write(json.dumps(row, ensure_ascii=False) + "\n")


def rep(f, old, new, count=None):
    p = _p(f); t = p.read_text(); n = t.count(old)
    assert n > 0, (f, old, "not found")
    assert count is None or n == count, (f, old, "count", n)
    p.write_text(t.replace(old, new))
    _log({"file": str(p.relative_to(ROOT)), "kind": "literal", "old": old, "new": new, "n": n})


def rx(f, pat, repl, count=None):
    p = _p(f); t = p.read_text(); t2, n = re.subn(pat, repl, t)
    assert n > 0, (f, pat, "not found")
    assert count is None or n == count, (f, pat, "count", n)
    p.write_text(t2)
    _log({"file": str(p.relative_to(ROOT)), "kind": "regex", "old": pat, "new": repl, "n": n})


exec(BATCH.read_text())
print("ok")
