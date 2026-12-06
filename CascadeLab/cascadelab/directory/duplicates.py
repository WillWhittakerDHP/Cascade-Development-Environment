"""Structural duplicate report over the selected foundation (decision sheet B3, Dec 2026). Read-only.

Candidates come from the directory index: declarations of the same kind whose compiled types hash alike (theorems:
the statement; definitions: the signature), plus any pair an investigator names. Every candidate is then decided in
Lean by `Duplicates.body.lean`, against the compiled build. A hash never decides anything on its own.

Tiers, never merged:
  1 exact       alpha-equivalent after replacing each declaration's own name, and every constant under it (its
                generated auxiliaries and any `T.` namespace member it mentions, each checked recursively), by a
                neutral one. Theorems: the statements (`same_proof` says whether the proofs also
                are). Definitions: signature and body.
  2 verified    not exact, but definitionally equal (`isDefEq`, default transparency, a heartbeat budget).
  3 heuristic   exact only under a renaming of constants that the investigator named (`--rename A=B`); reported
                only for named pairs.
Definitions that only share a signature are counted, not listed.

Deliberate negative controls (`Audit.*`, which hides route dependence on purpose) are checked and reported apart:
they verify the instrument and are excluded from the opportunity tiers. Nothing here merges, rewrites or deletes,
and a reported duplicate is a lead for mathematical judgment, not a recommendation to remove anything.
"""
import itertools
import json
import tempfile
from pathlib import Path

from .. import env
from . import build

BODY = Path(__file__).resolve().parent / "Duplicates.body.lean"
CONTROL_PREFIXES = ("Audit.",)
NOTE = ("a duplicate is a lead for mathematical judgment: equal statements can carry different proofs worth keeping, "
        "and identical definitions can name distinct concepts on purpose. Nothing is merged or removed.")


def _native(ixs):
    ix = next((j for j in ixs if j.native), None)
    if ix is None:
        raise SystemExit("duplicates need the foundation's own (native) index")
    return ix


def _mode(d):
    """Theorems and proofs of propositions (an `opaque` of Prop type, say) are compared by statement."""
    return "statement" if d.get("kind") == "theorem" or d.get("prop") else "definition"


def candidates(ix, max_group=40):
    """(pairs, stats): same-kind, same-type-hash groups of non-auxiliary declarations."""
    groups = {}
    for d in ix.decls.values():
        if d.get("aux") or d["kind"] not in ("theorem", "def", "opaque"):
            continue
        mode = _mode(d)
        groups.setdefault((mode, d["typeHash"]), []).append(d["name"])
    pairs, skipped = [], []
    for (mode, _), names in groups.items():
        if len(names) < 2:
            continue
        if len(names) > max_group:
            skipped.append({"mode": mode, "size": len(names), "sample": sorted(names)[:5]})
            continue
        for a, b in itertools.combinations(sorted(names), 2):
            pairs.append({"a": a, "b": b, "mode": mode})
    return pairs, {"groups": sum(1 for g in groups.values() if len(g) > 1), "skipped_large_groups": skipped}


def decide(pairs, ix, budget=200000, timeout=3600, extra_source=""):
    """Run the Lean checker on the pairs against the compiled build of the index's foundation. `extra_source` is Lean
    placed before the checker (the tests use it for declarations built to exhaust the budget)."""
    if budget < 1:
        raise SystemExit("--budget must be at least 1 (Lean reads 0 heartbeats as no limit)")
    lean_dir = env.n_root() / "NATIVE" / "LEAN"
    compiled = env.server_build() or lean_dir
    lp = build.lean_path(compiled)
    mods = [m for m, v in ix.modules.items() if v.get("compiled", True) and m not in build.EXE_ROOTS_EXCLUDED]
    with tempfile.TemporaryDirectory(prefix="cascadelab-dup-") as td:
        td = Path(td)
        (td / "pairs.jsonl").write_text("".join(json.dumps(p) + "\n" for p in pairs))
        f = td / "CascadeLabDuplicates.lean"
        f.write_text("".join(f"import {m}\n" for m in mods) + "import Lean\n" + extra_source + "\n" + BODY.read_text())
        build.run_lean(f, td, lp, {"CASCADELAB_PAIRS": str(td / "pairs.jsonl"), "CASCADELAB_OUT": str(td / "out.jsonl"),
                                   "CASCADELAB_BUDGET": str(budget)}, timeout=timeout)
        return [json.loads(x) for x in (td / "out.jsonl").read_text().splitlines() if x.strip()]


def _components(edges):
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in edges:
        parent[find(a)] = find(b)
    comp = {}
    for x in parent:
        comp.setdefault(find(x), []).append(x)
    return [sorted(v) for v in comp.values()]


def report(ixs, named=(), renames=(), budget=200000, max_group=40, named_only=False):
    ix = _native(ixs)
    pairs, stats = ([], {"groups": 0, "skipped_large_groups": [], "named_only": True}) if named_only else candidates(ix, max_group)
    ren = [list(r.split("=", 1)) for r in renames]
    for a, b in named:
        mode = _mode(ix.decls.get(a, {}))
        pairs.append({"a": a, "b": b, "mode": mode, "named": True, **({"rename": ren} if ren else {})})
    results = decide(pairs, ix, budget)
    by = {(r["a"], r["b"]): r for r in results}
    is_control = lambda n: n.startswith(CONTROL_PREFIXES)  # noqa: E731
    out = {"exact": [], "verified": [], "heuristic": [], "controls": [], "undecided": [], "missing": [], "named": []}
    sig_only = stmt_only = 0
    exact_edges = {"statement": [], "definition": []}
    for p in pairs:
        r = by.get((p["a"], p["b"]))
        if r is None:
            out["undecided"].append({**p, "why": "no result returned"})
            continue
        v = r["verdict"]
        row = {"a": p["a"], "b": p["b"], "mode": p["mode"], **({"same_proof": r["same_proof"]} if p["mode"] == "statement" else {}),
               **({"named": True} if p.get("named") else {})}
        if p.get("named"):   # every named pair is reported with its verdict, `different` included
            out["named"].append({**row, "verdict": v, **({"renaming": r["renamed"]} if v == "renamed" else {}),
                                 **({"rename_tried": p["rename"]} if p.get("rename") else {})})
        if is_control(p["a"]) or is_control(p["b"]):
            out["controls"].append({**row, "verdict": v})
        elif v == "exact":
            exact_edges[p["mode"]].append((p["a"], p["b"]))
            out["exact"].append(row)
        elif v == "defeq":
            out["verified"].append({**row, "kind": "definitionally equal"})
        elif v == "renamed":
            out["heuristic"].append({**row, "renaming": r.get("renamed")})
        elif v == "undecided":
            out["undecided"].append(row)
        elif v == "missing":
            out["missing"].append(row)
        elif not p.get("named"):
            if p["mode"] == "definition":
                sig_only += 1
            else:
                stmt_only += 1
    verified_groups = [{"declarations": c, "modules": sorted({ix.decls[n]["module"] for n in c})}
                       for c in _components([(p["a"], p["b"]) for p in out["verified"]])]
    groups = {m: [{"declarations": c, "modules": sorted({ix.decls[n]["module"] for n in c}),
                   "books": sorted({str(ix.decls[n].get("book")) for n in c})} for c in _components(e)]
              for m, e in exact_edges.items()}
    meta = json.loads((ix.dir / "META.json").read_text())
    return {"assembly": ix.id, "source": meta.get("source"), "compiler": meta.get("compiler"),
            "index_meta_sha256": meta.get("meta_sha256"),
            "candidates": {"pairs": len(pairs), **stats},
            "tier1_exact": {"statement_groups": groups["statement"], "definition_groups": groups["definition"],
                            "pairs": out["exact"]},
            "tier2_verified": out["verified"], "tier2_groups": verified_groups, "tier3_heuristic": out["heuristic"],
            "named_pairs": out["named"], "controls": out["controls"], "undecided": out["undecided"], "missing": out["missing"],
            "same_signature_only_definitions": sig_only, "same_type_hash_only_statements": stmt_only,
            "limits": ["candidates are same-kind declarations whose compiled types hash alike, plus named pairs: "
                       "statements equal only up to unfolding, or reordered binders, are found only when named",
                       f"groups larger than {max_group} are not paired (listed under skipped_large_groups)",
                       "definitional equality is decided within a heartbeat budget; `undecided` is not `different`"],
            "note": NOTE}


def markdown(r):
    t1 = r["tier1_exact"]
    lines = [f"# Structural duplicate report: {r['assembly']}", "",
             f"Source {r['source'].get('foundation') if r.get('source') else '?'}; candidates: {r['candidates']['pairs']} "
             f"pairs from {r['candidates']['groups']} same-type groups. {r['note']}", "",
             "## Tier 1: exact", "", "### Theorems with identical statements", ""]
    for g in t1["statement_groups"]:
        sp = [p for p in t1["pairs"] if p["mode"] == "statement" and p["a"] in g["declarations"]]
        books = [b for b in g["books"] if b not in ("None", "")]
        lines.append(f"- {' = '.join('`' + d + '`' for d in g['declarations'])} "
                     f"(modules: {', '.join(g['modules'])}" + (f"; books: {', '.join(books)}" if books else "") + ")"
                     + ("; identical proofs" if sp and all(p.get("same_proof") for p in sp) else ""))
    lines += ["", "### Definitions identical in signature and body", ""]
    for g in t1["definition_groups"]:
        lines.append(f"- {' = '.join('`' + d + '`' for d in g['declarations'])} (modules: {', '.join(g['modules'])})")
    lines += ["", "## Tier 2: verified (definitionally equal, not identical)", ""]
    lines += [f"- {' ≡ '.join('`' + d + '`' for d in g['declarations'])} (modules: {', '.join(g['modules'])})"
              for g in r.get("tier2_groups", [])] or ["- none"]
    lines += ["", "## Tier 3: heuristic (named renamings only)", ""]
    lines += [f"- `{p['a']}` ~ `{p['b']}` under {p['renaming']}" for p in r["tier3_heuristic"]] or ["- none named"]
    lines += ["", "## Named pairs (every verdict)", ""]
    lines += [f"- `{p['a']}` / `{p['b']}` ({p['mode']}): {p['verdict']}"
              + (f"; renaming tried: {', '.join('='.join(x) for x in p['rename_tried'])}" if p.get("rename_tried") else "")
              for p in r.get("named_pairs", [])] or ["- none named"]
    lines += ["", "## Controls (deliberate, excluded from the tiers above)", ""]
    lines += [f"- `{p['a']}` / `{p['b']}`: {p['verdict']}" for p in r["controls"]] or ["- none"]
    lines += ["", f"Definitions sharing only a signature: {r['same_signature_only_definitions']} pairs (not listed).",
              f"Statements whose compiled types hash alike but differ: {r.get('same_type_hash_only_statements', 0)} "
              "pairs (not listed).",
              f"Undecided: {len(r['undecided'])}. Missing: {len(r['missing'])}.", ""]
    big = r["candidates"].get("skipped_large_groups", [])
    lines += ["## Same-type groups too large to pair", ""]
    lines += [f"- {g['mode']}, {g['size']} declarations, e.g. {', '.join('`' + n + '`' for n in g['sample'])}"
              for g in big] or ["- none"]
    lines += ["", "## Limits", ""]
    lines += [f"- {x}" for x in r["limits"]]
    return "\n".join(lines) + "\n"
