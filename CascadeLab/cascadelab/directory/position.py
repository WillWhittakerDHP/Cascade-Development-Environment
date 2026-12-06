"""Where a declaration stands relative to the place an investigator would use it (decision sheet B2, Dec 2026).

`position(target, from_module, ixs, at=None)` reports, for a declaration of the selected foundation, whether it can be
used from `from_module` (optionally at declaration `at` of that module) as the library is organized now:

  available     the target's module is already imported (transitively) by from_module, or is from_module itself
  importable    neither direction reaches the other: an added import would introduce no cycle
  downstream    from_module is imported (transitively) by the target's module: the target sits above
  circular      importing the target's module from from_module would close a cycle (always so when downstream)
  boundary      an added import would break one of Cascade's own import rules (R1-R6) or move a module between
                Book I, Book II and combined; the rule or move is named

Declaration-level facts are added where they matter: a target later in the same module than `at`, and a private
target outside its own module.

Nothing is suppressed: every status is reported, and none is a prohibition. The import rules are not re-implemented
here: the foundation's own `scripts/check_imports.py` and `scripts/book_partition.py` are run on the compiled import
graph with the extra edge (single rule owner). Mechanical facts are kept apart from judgment: the report says which
rule would break, never whether the result should move.
"""
import functools
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from .. import env

PRIVATE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")
NOTE = ("statuses describe the library as organized now (compiled imports, Cascade's own import rules and book "
        "partition); they are implications to weigh, not prohibitions, and none hides a result")


def _graph(ix):
    return {m: list(v.get("imports") or []) for m, v in ix.modules.items()}


def _closure(g, root):
    seen, st = set(), [root]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        st.extend(g.get(x, []))
    return seen


def _scripts():
    d = env.n_root() / "NATIVE" / "LEAN"
    return d / "scripts" / "check_imports.py", d / "scripts" / "book_partition.py", d


def _write_graph(g, path):
    path.write_text("".join(f"{m}\t{','.join(i)}\n" for m, i in sorted(g.items())))


def _run_rules(g):
    """Cascade's own rule scripts on graph g: (violations, partition)."""
    ci, bp, lean_dir = _scripts()
    with tempfile.TemporaryDirectory(prefix="cascadelab-position-") as tmp:
        tmp = Path(tmp)
        gp = tmp / "graph.tsv"
        _write_graph(g, gp)
        r = subprocess.run([sys.executable, "-I", "-B", str(ci), str(gp)], cwd=str(lean_dir), capture_output=True,
                           text=True, timeout=120)
        out = (r.stdout + r.stderr).splitlines()
        violations = sorted({ln.strip() for ln in out if re.match(r"^\s*R[1-6]\b", ln)})
        if r.returncode and not violations:
            violations = [f"check_imports.py exit {r.returncode}: " + " ".join(out[-3:])[:300]]
        pt = tmp / "part.tsv"
        r2 = subprocess.run([sys.executable, "-I", "-B", str(bp), str(gp), str(pt)], cwd=str(lean_dir),
                            capture_output=True, text=True, timeout=120)
        part = {}
        if r2.returncode == 0 and pt.exists():
            for ln in pt.read_text().splitlines()[1:]:
                m, b, *_ = ln.split("\t")
                part[m] = b
        return violations, part


@functools.lru_cache(maxsize=4)
def _baseline(key):
    return _run_rules(json.loads(key))


def position(target, from_module, ixs, at=None):
    ix = next((j for j in ixs if target in j.decls), None)
    if ix is None:
        return {"target": target, "status": "not found", "why": "not a declaration of the loaded indexes"}
    if from_module not in ix.modules:
        return {"target": target, "from": from_module, "status": "not found",
                "why": f"{from_module} is not a module of {ix.id}"}
    d = ix.decls[target]
    h = d["module"]
    g = _graph(ix)
    flags, facts = [], []
    reach_from, reach_target = _closure(g, from_module), _closure(g, h)
    if h in reach_from:
        flags.append("available")
    elif from_module in reach_target:
        flags += ["downstream", "circular"]
        facts.append(f"{h} imports {from_module} (transitively); importing it from {from_module} would close a cycle")
    else:
        flags.append("importable")
    m = PRIVATE.match(target)
    if m and h != from_module:
        facts.append(f"private to {m.group(1)}: usable only inside that module")
        flags.append("private")
    if at and h == from_module:
        a = ix.decls.get(at)
        if a and a.get("line") and d.get("line") and d["line"] > a["line"]:
            flags.append("later-in-module")
            facts.append(f"declared at line {d['line']}, after {at} (line {a['line']})")
    rules = {"checked": False}
    if "importable" in flags or "circular" in flags:
        try:
            base_v, base_p = _baseline(json.dumps(g, sort_keys=True))
            g2 = {k: list(v) for k, v in g.items()}
            g2[from_module] = sorted(set(g2.get(from_module, [])) | {h})
            v2, p2 = _run_rules(g2)
            new_v = [x for x in v2 if x not in base_v]
            moved = sorted((mod, base_p.get(mod), p2.get(mod)) for mod in set(base_p) | set(p2)
                           if base_p.get(mod) != p2.get(mod))
            rules = {"checked": True, "rules_broken": new_v, "already_broken": base_v,
                     "book_moves": [{"module": a, "from": b, "to": c} for a, b, c in moved]}
            if new_v or moved:
                flags.append("boundary")
        except (OSError, subprocess.SubprocessError) as e:
            rules = {"checked": False, "why": f"Cascade's rule scripts could not run: {e}"}
    return {"assembly": ix.id, "target": target, "target_module": h, "target_layer": d.get("layer"),
            "target_book": d.get("book"), "from": from_module, "from_layer": ix.modules[from_module].get("layer"),
            "from_book": ix.modules[from_module].get("book"), "status": flags, "facts": facts,
            "if_imported": rules, "note": NOTE}
