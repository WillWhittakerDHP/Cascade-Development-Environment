"""Candidate comparison, Mode A (decision sheet B4, Dec 2026): an original declaration of the selected foundation
against a candidate replacement written in a Lean file, compiled ALONGSIDE the original. Nothing is substituted.

`compare(original, file, candidate, ixs, equiv=None, ...)` assembles, into one report:

  identities and provenance   original, candidate, foundation, build, the candidate file's sha256
  elaboration and admission   the candidate file elaborated on its own (errors, `sorry`), and its axioms
  relationship                identical / defeq / proved / unestablished (statements of a theorem; the constants of a
                              definition or opaque), never merged; a proved equivalence is evidence, not a licence to
                              replace
  axiom delta                 added and removed, against the original
  reference delta             direct references (through generated auxiliaries) added and removed
  position effects            each added library reference located by `dir position` from the original's module, at
                              the original (B2): what using it there would import, break or move
  independence (predicted)    Cascade's route-independence audit (`Audit.reach`): which agreement or dispatcher
                              theorem would reach which other agreement theorem if the candidate replaced the original
  downstream (predicted)      library declarations using the original, transitively, and for each added axiom whether
                              each already depends on it or would newly gain it
  obligations                 for a `def` or `opaque`: never "interchangeable" on type equality alone; body
                              definitional equality, `#eval` agreement, `csimp` / `implemented_by` / `extern` status and
                              the cost lemmas that mention it, each with what Mode A found

Everything about the replacement is PREDICTED, labelled so, and never presented as verified: only a real substitution
and rebuild (Mode B, decision sheet D2) verifies it. Where dependency information is incomplete, the report says so.
"""
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from .. import env, foundation
from . import build, position as pos

BODY = Path(__file__).resolve().parent / "Compare.body.lean"
DUP_BODY = Path(__file__).resolve().parent / "Duplicates.body.lean"
IMPORT = re.compile(r"^\s*import\s+(\S+)\s*$")
LIB_ROOTS = ("Cascade", "Inquiry", "Prep", "Reduce", "Ops", "Combined", "Form", "Organization", "BookI", "BookII", "Audit")
NOTE = ("Mode A compiles the candidate alongside the original and substitutes nothing: effects of a replacement are "
        "predicted, and only a real substitution and rebuild (Mode B) verifies them. A proved equivalence is evidence "
        "about the statements, not proof that the candidate can replace the original.")
DEF_OBLIGATIONS = ["body definitional equality", "#eval agreement on the inputs that matter",
                   "csimp / implemented_by / extern status", "cost lemmas that mention the original"]


def _split(text):
    """(imports, body) of a Lean file: the leading `import` lines (comments and blank lines allowed among them)."""
    imports, rest, header = [], [], True
    for line in text.splitlines():
        m = IMPORT.match(line)
        if header and m:
            imports.append(m.group(1))
            continue
        if header and (not line.strip() or line.strip().startswith("--")):
            continue
        header = False
        rest.append(line)
    return imports, "\n".join(rest) + "\n"


def _lean(path, cwd, lp, extra_env=None, timeout=1800):
    e = env.tool_env()
    e["LEAN_PATH"] = lp
    e.update(extra_env or {})
    p = subprocess.run([str(env.lean_bin_dir() / "lean"), str(path)], cwd=str(cwd), capture_output=True, text=True,
                       env=e, timeout=timeout)
    return p.returncode, (p.stdout + p.stderr)


def _messages(out, limit=20):
    """Error and warning lines Lean printed (file:line:col: error: ...), first `limit`."""
    msgs = [ln for ln in out.splitlines() if re.search(r":\d+:\d+: (error|warning)", ln)]
    return msgs[:limit], len(msgs)


def compare(original, file, candidate, ixs, equiv=None, budget=400000, downstream_limit=400, timeout=1800):
    """One original against one candidate of `file`."""
    return compare_many([(original, candidate, equiv)], file, ixs, budget, downstream_limit, timeout)[0]


def compare_many(jobs, file, ixs, budget=400000, downstream_limit=400, timeout=1800):
    """Several (original, candidate, equiv) comparisons against one candidate file, in one Lean run (the imports and
    the reverse-reference map are paid once). Returns one report per job, in order."""
    ix = next((j for j in ixs if j.native), None)
    if ix is None:
        raise SystemExit("compare needs the foundation's own (native) index")
    if budget < 1:
        raise SystemExit("--budget must be at least 1 (Lean reads 0 heartbeats as no limit)")
    src = Path(file).read_text()
    cand_imports, cand_body = _split(src)
    lean_dir = env.n_root() / "NATIVE" / "LEAN"
    lp = build.lean_path(env.server_build() or lean_dir)
    meta = json.loads((ix.dir / "META.json").read_text())
    base = {"mode": "A (standalone: the candidate is compiled alongside the original; nothing is substituted)",
            "foundation": foundation.current()["id"], "assembly": ix.id, "source": meta.get("source"),
            "compiler": meta.get("compiler"), "build": env.server_build() and str(env.server_build()),
            "candidate_file": {"path": str(file), "sha256": hashlib.sha256(src.encode()).hexdigest(),
                               "imports": cand_imports},
            "note": NOTE}
    reports = [dict(base, original={"name": o}, candidate={"name": c}) for o, c, _ in jobs]
    live = [i for i, (o, _, _) in enumerate(jobs) if o in ix.decls]
    for i, (o, _, _) in enumerate(jobs):
        if o not in ix.decls:
            reports[i]["status"] = f"original {o} is not a declaration of {ix.id}"
    with tempfile.TemporaryDirectory(prefix="cascadelab-compare-") as td:
        td = Path(td)
        # 1. the candidate file on its own: elaboration and admission
        f1 = td / "CascadeLabCandidate.lean"
        f1.write_text(src)
        rc, out = _lean(f1, td, lp, timeout=timeout)
        msgs, n = _messages(out)
        elab = {"ok": rc == 0, "exit": rc, "messages": msgs, "message_count": n,
                "sorry": bool(re.search(r"declaration uses .sorry.", out))}
        for r in reports:
            r["elaboration"] = elab
        if rc != 0 or not live:
            for i in live:
                reports[i]["status"] = "candidate does not elaborate"
            return reports
        # 2. the comparisons, in an environment with every library module, Audit and the candidate
        mods = [m for m, v in ix.modules.items() if v.get("compiled", True) and m not in build.EXE_ROOTS_EXCLUDED]
        imports = list(dict.fromkeys(mods + ["Audit"] + cand_imports + ["Lean"]))
        dup = DUP_BODY.read_text()
        dup = dup[:dup.index("end CascadeLabDup")] + "end CascadeLabDup\n"      # its helpers, not its command
        f2 = td / "CascadeLabCompare.lean"
        f2.write_text("".join(f"import {m}\n" for m in imports) + cand_body + "\nopen Lean Meta Elab Command\n"
                      + dup + "\n" + BODY.read_text() + "\n#cascadelab_compare\n")
        (td / "jobs.jsonl").write_text("".join(json.dumps({"original": jobs[i][0], "candidate": jobs[i][1],
                                                           "equiv": jobs[i][2] or ""}) + "\n" for i in live))
        outp = td / "out.jsonl"
        rc2, out2 = _lean(f2, td, lp, {"CASCADELAB_JOBS": str(td / "jobs.jsonl"), "CASCADELAB_BUDGET": str(budget),
                                       "CASCADELAB_DOWN_LIMIT": str(downstream_limit), "CASCADELAB_OUT": str(outp)},
                          timeout=timeout)
        got = [json.loads(x) for x in outp.read_text().splitlines() if x.strip()] if outp.exists() else []
        if rc2 != 0 or len(got) != len(live):
            msgs2, n2 = _messages(out2)
            for i in live:
                reports[i]["status"] = "comparison did not run"
                reports[i]["comparison_error"] = {"exit": rc2, "messages": msgs2 or out2.splitlines()[-10:],
                                                  "message_count": n2}
            return reports
    for i, r in zip(live, got):
        _assemble(reports[i], r, ix, ixs)
    return reports


def _assemble(report, r, ix, ixs):
    if "error" in r:
        report["status"] = r["error"]
        return
    original = r["original"]["name"]
    report.update({k: r[k] for k in ("original", "candidate", "relationship")})
    ax = r["axioms"]
    report["admission"] = {"axioms": ax["candidate"], "sorry": "sorryAx" in ax["candidate"],
                           "outside_standard": [a for a in ax["candidate"]
                                                if a not in ("propext", "Classical.choice", "Quot.sound")]}
    report["axiom_delta"] = {"added": ax["added"], "removed": ax["removed"], "established": "mechanically (collectAxioms)"}
    refs = r["references"]
    omod = ix.decls[original]["module"]
    effects = []
    unlocated = []
    for a in refs["added"]:
        if a["library"] and a["name"] in ix.decls:
            p = pos.position(a["name"], omod, ixs, at=original)
            effects.append({"reference": a["name"], "module": a["module"],
                            **{k: p.get(k) for k in ("status", "facts", "if_imported")}})
        else:
            unlocated.append({"reference": a["name"], "module": a["module"],
                              "why": "not located: not a declaration of the foundation's index (Mathlib, core or "
                                     "the candidate file); its module may still need an import the original's "
                                     "module lacks"})
    report["reference_delta"] = {"added": [a["name"] for a in refs["added"]], "removed": refs["removed"],
                                 "complete": refs["complete"], "established": "mechanically (compiled terms)"}
    report["position_effects"] = {"from": omod, "at": original, "references": effects, "not_located": unlocated,
                                  "note": pos.NOTE}
    report["candidate_local_declarations"] = r.get("candidate_local_declarations", [])
    ind = r["independence"]
    report["independence"] = {"predicted": True, "audit": "Audit.reach (Cascade's #check_route_independence)",
                              "affected": ind["affected"], "watched_unfinished": ind.get("watched_unfinished", []),
                              "would_violate": [a for a in ind["affected"] if a["would_reach"]],
                              "candidate_traversal_finished": ind["candidate_traversal_finished"]}
    d = r["downstream"]
    report["downstream"] = {"predicted": True, "users": d["users"], "listed": d["listed"],
                            "scan_unfinished": d.get("scan_unfinished", 0),
                            "truncated": d["listed"] < d["users"], "declarations": d["declarations"],
                            "would_newly_gain": d["would_newly_gain"],
                            "note": ("users found in the compiled terms of every library declaration (through "
                                     "generated auxiliaries); 'would_gain' is predicted from the axioms each already "
                                     "has; 'may_lose' cannot be predicted (another path may keep the axiom) and "
                                     "needs Mode B")}
    inc = []
    if not refs["complete"]:
        inc.append("a reference traversal of the original or the candidate ran out of fuel: the reference delta is partial")
    if not ind["candidate_traversal_finished"]:
        inc.append("Audit.reach did not finish on the candidate: the independence prediction is partial")
    if ind.get("watched_unfinished"):
        inc.append(f"Audit.reach did not finish on {len(ind['watched_unfinished'])} watched theorems "
                   f"({', '.join(ind['watched_unfinished'][:5])}): which of them reach the original is partial")
    if d.get("scan_unfinished"):
        inc.append(f"the reference traversal ran out of fuel on {d['scan_unfinished']} library declarations: the "
                   "downstream users may be undercounted")
    if inc:
        report["incomplete"] = inc
    kind = r["original"]["kind"]
    if kind in ("def", "opaque"):
        rel = r["relationship"]["class"]
        body = {"identical": "holds (identical)", "defeq": "holds (definitionally equal)"}.get(
            rel, f"not established (the relationship is `{rel}`)")
        comp = r["compiler"]
        cost = [x["name"] for x in d["declarations"] if re.search(r"(^|\.)Cost|[Cc]ost", x["name"] + "." + (x["module"] or ""))]
        report["obligations"] = {
            "interchangeable": "not established in Mode A (type equality alone never suffices)",
            "items": [{"obligation": "body definitional equality", "mode_a": body},
                      {"obligation": "#eval agreement on the inputs that matter", "mode_a": "not checked (needs inputs)"},
                      {"obligation": "csimp / implemented_by / extern status",
                       "mode_a": {"original": {k: comp[k] for k in ("implemented_by", "extern", "unsafe", "partial")},
                                  "candidate_implemented_by": comp["candidate_implemented_by"],
                                  "csimp_lemmas_mentioning_original": r["csimp_lemmas_mentioning_original"]}},
                      {"obligation": "cost lemmas that mention the original",
                       "mode_a": {"heuristic": "listed downstream declarations named or placed under Cost "
                                               "(unlisted ones beyond --downstream-limit are not searched)",
                                  "found": cost}}]}
    report["status"] = "compared"


def markdown(r):
    if r.get("status") != "compared":
        return f"# Candidate comparison (Mode A)\n\nStatus: **{r.get('status')}**\n\n```\n{json.dumps(r, indent=1)[:4000]}\n```\n"
    o, c, rel = r["original"], r["candidate"], r["relationship"]
    L = [f"# Candidate comparison (Mode A): `{o['name']}` vs `{c['name']}`", "",
         f"Foundation {r['foundation']} ({r['assembly']}); candidate file `{r['candidate_file']['path']}` "
         f"(sha256 {r['candidate_file']['sha256'][:12]}…). {r['note']}", "",
         "## Established mechanically", "",
         f"- Elaboration of the candidate file: {'ok' if r['elaboration']['ok'] else 'FAILED'}; `sorry` anywhere in "
         f"the file: {r['elaboration']['sorry']}; in the candidate: {r['admission']['sorry']}; "
         f"axioms outside the standard three: {r['admission']['outside_standard'] or 'none'}",
         f"- Relationship ({rel['compares']}): **{rel['class']}**" + (f" — {rel['note']}" if rel['note'] else ""),
         f"- Axioms added: {r['axiom_delta']['added'] or 'none'}; removed: {r['axiom_delta']['removed'] or 'none'}",
         f"- References added: {r['reference_delta']['added'] or 'none'}; removed: "
         f"{[x for x in r['reference_delta']['removed'] if x.split('.')[0] in LIB_ROOTS] or 'none'} (library declarations; "
         f"{len(r['reference_delta']['removed'])} in all, in the JSON)"
         + ("" if r["reference_delta"]["complete"] else " (INCOMPLETE)"), "",
         "## Position effects of added references (from the original's module, at the original)", ""]
    L += [f"- `{e['reference']}`: {', '.join(e['status']) if isinstance(e['status'], list) else e['status']}"
          + (f"; newly broken: {e['if_imported'].get('rules_broken')}" if (e.get('if_imported') or {}).get('rules_broken') else "")
          + (f"; book moves: {len(e['if_imported'].get('book_moves'))}" if (e.get('if_imported') or {}).get('book_moves') else "")
          for e in r["position_effects"]["references"]] or ["- none"]
    L += [f"- `{u['reference']}`: not located (not in the foundation's index)" for u in r["position_effects"]["not_located"]]
    if r.get("candidate_local_declarations"):
        L.append(f"- looked through the candidate file's own declarations: {r['candidate_local_declarations']}")
    L += ["", "## Predicted if the candidate replaced the original (not verified: Mode B verifies)", ""]
    v = r["independence"]["would_violate"]
    L.append(f"- Route independence: {'would break: ' + json.dumps(v) if v else 'no agreement theorem would newly reach another'}"
             f" ({len(r['independence']['affected'])} watched theorems reach the original)")
    d = r["downstream"]
    L.append(f"- Downstream: {d['users']} library declarations use the original; {d['listed']} listed and checked"
             + (f", {d['users'] - d['listed']} beyond --downstream-limit not checked" if d["truncated"] else ""))
    for g in d["would_newly_gain"]:
        L.append(f"  - would newly gain `{g['axiom']}`: {g['declarations']} of the {d['listed']} listed "
                 f"(the other listed ones already have it)")
    if r["axiom_delta"]["added"] and not d["would_newly_gain"]:
        L.append(f"  - none of the {d['listed']} listed would newly gain an added axiom: each already has "
                 f"{', '.join(r['axiom_delta']['added'])}")
    if "obligations" in r:
        L += ["", "## Obligations for a definition (interchangeability not established in Mode A)", ""]
        L += [f"- {x['obligation']}: {json.dumps(x['mode_a']) if not isinstance(x['mode_a'], str) else x['mode_a']}"
              for x in r["obligations"]["items"]]
    if r.get("incomplete"):
        L += ["", "## Incomplete", ""] + [f"- {x}" for x in r["incomplete"]]
    return "\n".join(L) + "\n"
