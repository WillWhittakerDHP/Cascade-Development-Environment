"""The page renderers keep a result's bytes exactly.
    python3 scripts/tests/structure_page_test.py
Renders a research_between result and a research_changes result whose notes contain markup and a closing script
tag, then checks that the page's embedded payload decodes to the file's original bytes, that nothing in a note
appears in the page as markup, and that a route citing a missing witness is refused.
"""
import base64
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
T = Path(tempfile.mkdtemp(prefix="structure-page-test-"))
passed = failed = 0


def ok(cond, what):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what)


NOTE = 'see <em>example</em> and </script><b>x</b> — “quoted”, ünïcödé'
card = {"title": "A", "kind": "finding", "grade": "argued", "state": None, "version": "1.0.1", "version_flag": "current",
        "origin_commissions": [], "concepts": [], "degree": {"all": 1, "specific": 1}}
res = {"schema": "cascade.structure/1", "mode": "between", "head": "0" * 40, "active_release": "1.0.1",
       "query": {"a": "a", "b": "b", "max_len": 3, "direct": 30, "paths": 12, "middles": 12, "at": "0" * 40, "release": "1.0.1"},
       "subjects": {"a": {"members": ["a"], "resolved": []}, "b": {"members": ["b"], "resolved": []},
                    "both": {"members": [], "meaning": ""}},
       "views": {v: {"counts": {"paths": 1, "truncated": False, "by_length": {"1": 1, "2": 0, "3": 0}, "endpoint_pairs": 1,
                                "interior_cards": 0, "disjoint_witnesses_greedy": 1, "middles": 0},
                     "dominant_interior": None, "middles": [],
                     "witnesses": {"direct": [{"path": ["a", "b"], "steps": [[0]]}], "paths": []},
                     "verb_sequences": [{"sequence": "supports", "paths": 1}]} for v in ("all", "specific")},
       "cards": {"a": dict(card, title="A <i>card</i>"), "b": dict(card, title="B")},
       "arcs": [{"source": "a", "verb": "supports", "target": "b", "note": NOTE}], "reading": "r"}
# deliberately unusual formatting: the bytes, not the value, must come back
raw = json.dumps(res, ensure_ascii=False, indent=3).replace('"verb": "supports"', '"verb":   "supports"').encode("utf-8")
(T / "r.json").write_bytes(raw)
out = subprocess.run([sys.executable, "-I", str(HERE / "structure_page.py"), str(T / "r.json"), "--out", str(T / "r.html")],
                     capture_output=True, text=True)
ok(out.returncode == 0, "structure page renders")
page = (T / "r.html").read_text(encoding="utf-8")
b64 = re.search(r'<script id="result-b64" type="text/plain">([A-Za-z0-9+/=\s]+)</script>', page)
ok(b64 and base64.b64decode(b64.group(1)) == raw, "the embedded payload is the file's original bytes")
ok("<em>example</em>" not in page and "</script><b>" not in page, "no note text reaches the page as markup")
ok('Blob([BYTES]' in page, "the download offers those bytes")
(T / "route.json").write_text(json.dumps({"steps": [{"view": "specific", "witness": ["direct", 3], "say": "x"}]}))
out = subprocess.run([sys.executable, "-I", str(HERE / "structure_page.py"), str(T / "r.json"), "--route", str(T / "route.json"),
                      "--out", str(T / "x.html")], capture_output=True, text=True)
ok(out.returncode != 0 and "route refused" in (out.stderr + out.stdout), "a route citing a missing witness is refused")

ch = {"schema": "cascade.changes/1", "head": "1" * 40, "query": {"focus": "a", "since": None, "until": "1" * 40, "neighbours": False},
      "focus": {"members": ["a"], "resolved": [], "predecessors": [], "neighbours": []},
      "range": {"from_parent_of": None, "start_state_at": None, "commits_read": 1, "truncated": False},
      "start": {"cards": {}, "arcs": []},
      "events": [{"commit": "2" * 40, "at": "2026-12-08T00:00:00+00:00", "op": "relate", "commission": "A003", "participant": "archivist-1",
                  "principal": "p", "attributed": True, "event": "relation added", "source": "a", "verb": "relates", "target": "b",
                  "meta": {"note": NOTE}}],
      "events_by_commission": {"A003": 1}, "cards": {"a": {"title": "A"}, "b": {"title": "B"}}, "history_limits": [], "reading": "r"}
raw2 = json.dumps(ch, ensure_ascii=False).encode("utf-8")
(T / "c.json").write_bytes(raw2)
out = subprocess.run([sys.executable, "-I", str(HERE / "changes_page.py"), str(T / "c.json"), "--out", str(T / "c.html")],
                     capture_output=True, text=True)
page = (T / "c.html").read_text(encoding="utf-8")
b64 = re.search(r'<script id="result-b64" type="text/plain">([A-Za-z0-9+/=\s]+)</script>', page)
ok(out.returncode == 0 and b64 and base64.b64decode(b64.group(1)) == raw2, "changes page keeps the original bytes too")
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
