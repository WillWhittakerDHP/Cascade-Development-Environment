"""Inheritance traces: small optional records of how a later claim relates to earlier mathematics.

Schema CASCADELAB-INHERITANCE-TRACE-1 (JSON; `render` gives Markdown).  Mechanical validation checks IDENTITY —
that the later source digest, the cited prior declarations (and their type hashes), source passages and evidence
files are what the trace says they are, against fresh indexes — and refuses status claims the evidence cannot
carry.  It never establishes mathematical truth: a `checked_theorem` needs an actual Lean declaration or a Lean
file run here, and even then the trace's prose is the author's claim about what that proof means.

Rules:
  * at least one prior; prior declarations must exist in a fresh index with the recorded type pins (`typeHash`,
    Lean's 32-bit Expr hash — a drift pin; `typeSha256`, SHA-256 of the pretty-printed type incl. binders);
  * `checked_theorem` / `checked_counterexample` need `later.identifiers` and Lean evidence: an indexed declaration
    (not itself a prior) or a declaration of a Lean file compiled and axiom-checked by a separate Lab process
    (`--run`; standard axioms only; no user axioms), whose DIRECT compiled references (one hop through other
    evidence allowed) include every prior — resolved by (assembly, name, type), not by name — and which is or
    references one of `later.identifiers`;
    a name similarity, a shared import, a citation or an unrun file is NOT enough — the status is refused;
  * `conjectural`, `not_established`, `unresolved` need a next discriminator;
  * a `lookup_lead` may rest on string matches only.
"""
import hashlib
import json
from pathlib import Path

LAB_ROOT = Path(__file__).resolve().parent.parent.parent

SCHEMA = "CASCADELAB-INHERITANCE-TRACE-1"
RELATIONS = ("direct_reuse", "translation_specialization", "extension_generalization", "combination", "separation",
             "proposed_amendment", "candidate_new_concept")
STATUSES = ("lookup_lead", "conjectural", "checked_theorem", "checked_counterexample", "not_established", "unresolved")
EVIDENCE = ("lean_declaration", "lean_file", "source_passage", "experiment", "unrun")
NEED = ("schema", "trace_id", "later", "prior", "relation", "premises", "limitations", "status", "evidence",
        "next_discriminator")


def _ix(ixs, aid):
    return next((ix for ix in ixs if ix.id == aid), None)


def native_id(ixs):
    """The foundation whose own index is loaded (N, N-r2, ...); an omitted `assembly` in a trace means this one.
    A trace that names another foundation (e.g. a CascadeLab 1.0.0 trace naming N) is validated only with that foundation
    selected: same-name declarations of a different foundation never satisfy it."""
    ix = next((ix for ix in ixs if getattr(ix, "native", ix.id == "N")), None)
    if ix:
        return ix.id
    from .. import foundation
    return foundation.current()["id"]


def _env_decl(ixs, ev_assembly, name):
    """The declaration `name` denotes INSIDE the evidence's environment: its own assembly, else the foundation it builds on."""
    for aid in (ev_assembly, native_id(ixs)):
        ix = _ix(ixs, aid)
        if ix and name in ix.decls:
            return aid, ix.decls[name]
    return None, None


def _pin_ok(pin, d):
    return (not pin.get("typeHash") or pin["typeHash"] == d["typeHash"]) and \
           (not pin.get("typeSha256") or pin["typeSha256"] == d.get("typeSha256"))


def validate(trace, ixs, n_root, run=False, lean_runner=None, verifier=None):
    """`verifier(path)` → client.verify_axioms result (Lab-controlled; never the file's own output)."""
    errs, warns, checked = [], [], []
    NID = native_id(ixs)
    miss = [k for k in NEED if k not in trace]
    if miss:
        return {"valid": False, "errors": [f"missing fields {miss}"]}
    if trace["schema"] != SCHEMA:
        errs.append(f"schema must be {SCHEMA}")
    if trace["relation"] not in RELATIONS:
        errs.append(f"relation must be one of {RELATIONS}")
    st = trace["status"]
    if st not in STATUSES:
        errs.append(f"status must be one of {STATUSES}")
    checked_status = st in ("checked_theorem", "checked_counterexample")
    stale = [ix.id for ix in ixs if getattr(ix, "stale", False)]
    if stale:
        errs.append(f"indexes {stale} are stale: identity cannot be confirmed")
    later = trace["later"]
    for k in ("assembly", "claim", "source_sha256", "status_of_source"):
        if k not in later:
            errs.append(f"later.{k} missing")
    ident = set(later.get("identifiers") or [])
    if later.get("source_file"):
        p = Path(later["source_file"])            # relative: to the foundation root when the later source is it; else the cwd
        if not p.is_absolute() and later.get("assembly") == NID:
            p = Path(n_root) / p
        if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest() != later.get("source_sha256"):
            errs.append("later.source_file does not match later.source_sha256")
        else:
            checked.append(f"later source {later['source_file']}")
    if not trace["prior"] and trace["relation"] != "candidate_new_concept":
        errs.append("no prior declaration: an inheritance trace needs at least one (use candidate_new_concept otherwise)")
    prior = {}
    for pr in trace["prior"]:
        aid = pr.get("assembly", NID)
        ix = _ix(ixs, aid)
        if ix is None:
            errs.append(f"prior assembly {aid} not among the loaded indexes (the selected foundation is {NID}; a trace "
                        f"about another foundation is validated with `cascadelab --foundation {aid}`)")
            continue
        d = ix.decls.get(pr["name"])
        if d is None:
            errs.append(f"prior declaration {pr['name']} does not exist in {aid} (renamed, removed or invented)")
            continue
        if not _pin_ok(pr, d):
            errs.append(f"STALE citation: {aid}:{pr['name']} type changed since the trace pinned it")
            continue
        if not pr.get("typeHash") and not pr.get("typeSha256"):
            (errs if checked_status else warns).append(f"{pr['name']}: no type pin; add typeSha256 {d.get('typeSha256')}")
        prior[(aid, pr["name"])] = d
        checked.append(f"{aid}:{pr['name']} ({d['kind']}, {d['module']})")
    if checked_status and not ident:
        errs.append("a checked status needs later.identifiers (the later declarations the claim is about)")
    if checked_status and ident:
        lix = _ix(ixs, later.get("assembly"))
        if lix is None:
            errs.append(f"later.assembly {later.get('assembly')!r} is not a loaded index: its identifiers cannot be confirmed")
        else:
            foreign = sorted(i for i in ident if i not in lix.decls)
            if foreign:
                errs.append(f"later.identifiers {foreign} are not declarations of {lix.id}")
            if ident & {n for _, n in prior}:
                errs.append("a later identifier is also a prior: the later claim must be about different declarations")
    lean_decls = {}            # name -> (assembly, decl-like with type_refs/value_refs, source)
    for ev in trace["evidence"]:
        k = ev.get("kind")
        if k not in EVIDENCE:
            errs.append(f"evidence kind {k!r} not in {EVIDENCE}")
            continue
        if k == "lean_declaration":
            aid = ev.get("assembly", NID)
            ix = _ix(ixs, aid)
            d = ix.decls.get(ev["name"]) if ix else None
            if d is None:
                errs.append(f"evidence declaration {ev.get('name')} not found in {aid}")
                continue
            if not _pin_ok(ev, d):
                errs.append(f"STALE evidence: {ev['name']} type changed")
                continue
            if (aid, ev["name"]) in prior:
                errs.append(f"{ev['name']} is cited as both prior and evidence: a declaration cannot evidence its own inheritance")
                continue
            if "sorryAx" in set(d["type_refs"]) | set(d["value_refs"] or []):
                errs.append(f"evidence {ev['name']} is proved with sorry (sorryAx in its compiled term)")
                continue
            if aid != NID and checked_status:
                warns.append(f"{aid}:{ev['name']}: a later assembly's axioms are not audited by the index; add its "
                             "source as lean_file evidence and validate with --run")
                if not any(e2.get("kind") == "lean_file" for e2 in trace["evidence"]):
                    errs.append(f"checked status on {aid} evidence needs the axiom check of a lean_file run (--run)")
                    continue
            lean_decls[ev["name"]] = (aid, d, "index")
            checked.append(f"evidence {aid}:{ev['name']} ({d['kind']}; the foundation's own build Audit covers its axioms)"
                           if aid == NID else f"evidence {aid}:{ev['name']} ({d['kind']})")
        elif k == "source_passage":
            rel = Path(ev["file"])
            p = (Path(n_root) / rel).resolve()
            if rel.is_absolute() or ".." in rel.parts or not str(p).startswith(str(Path(n_root).resolve()) + "/") or not p.exists():
                errs.append(f"source passage {ev['file']} is not a file of the {NID} source (paths are relative to its root)")
                continue
            lines = p.read_text(encoding="utf-8").splitlines()
            a, b = ev["lines"]
            got = hashlib.sha256("\n".join(lines[a - 1:b]).encode()).hexdigest()
            if ev.get("sha256") and ev["sha256"] != got:
                errs.append(f"STALE passage {ev['file']}:{a}-{b} (text changed)")
            elif not ev.get("sha256"):
                warns.append(f"passage {ev['file']}:{a}-{b}: add sha256 {got} to pin it (`dir passage` prints it)")
            else:
                checked.append(f"passage {ev['file']}:{a}-{b}")
        elif k == "lean_file":
            # A relative path is tried from the working directory, then from the Lab root (traces name Lab files
            # Lab-relative; the `lab` tool runs from the repository root). The digest binds the bytes either way.
            cands = [Path(ev["path"])] + ([LAB_ROOT / ev["path"]] if not Path(ev["path"]).is_absolute() else [])
            p = next((c for c in cands if c.is_file() and hashlib.sha256(c.read_bytes()).hexdigest() == ev.get("sha256")),
                     cands[0])
            if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest() != ev.get("sha256"):
                errs.append(f"lean file {ev['path']} missing or digest differs")
                continue
            if not (run and verifier):
                warns.append(f"lean file {p.name} not run (use --run); it cannot support a checked status")
                continue
            v = verifier(str(p))
            if not v.get("verified"):
                errs.append(f"lean file {p.name}: {v.get('why')}")
                continue
            want = ev.get("declarations") or []
            if not want:
                errs.append(f"lean file {p.name}: name the declarations it contributes (`declarations`)")
            for n in want:
                dd = v["declarations"].get(n)
                if dd is None:
                    errs.append(f"lean file {p.name}: declaration {n} not in the compiled file")
                elif dd["axiom_status"] != "kernel_checked":
                    errs.append(f"lean file {p.name}: {n} is {dd['axiom_status']} (axioms {dd['axioms']})")
                else:
                    lean_decls[n] = (NID, dd, "lean_file")
            if v.get("user_axioms"):
                errs.append(f"lean file {p.name} declares axioms {v['user_axioms']}")
            if not errs:
                checked.append(f"lean file {p.name}: {want} kernel-checked (axioms from a separate Lab process)")
    if checked_status and not errs:
        refs = lambda d: set(d["type_refs"]) | set(d["value_refs"] or [])  # noqa: E731
        linked = []
        for name, (aid, d, src) in lean_decls.items():
            reach = refs(d)
            for r in list(reach):
                if r in lean_decls:
                    reach |= refs(lean_decls[r][1])             # one hop through other evidence declarations
            ok = True
            for (paid, pname), pd in prior.items():
                if pname not in reach:
                    ok = False
                    break
                eaid, ed = _env_decl(ixs, aid, pname)          # what the reference DENOTES in the evidence's env
                if ed is None or ed["typeHash"] != pd["typeHash"] or ed.get("typeSha256") != pd.get("typeSha256"):
                    errs.append(f"{name} references a `{pname}` of {eaid}, not the prior of {paid} (same name only)")
                    ok = False
                    break
            touches = name in ident or bool(reach & ident)
            if ok and not touches:
                warns.append(f"{name} links the priors but touches none of later.identifiers")
            if ok and touches:
                linked.append(name)
            if st == "checked_counterexample" and d["kind"] != "theorem":
                errs.append(f"{name} is a {d['kind']}, not a theorem")
        if not linked and not errs:
            errs.append(f"status {st} refused: no Lean evidence (indexed declaration or a run, kernel-checked file) whose "
                        f"compiled term references every prior {sorted(n for _, n in prior)} and touches "
                        f"later.identifiers (similar names, shared imports, citations or unrun files establish nothing)")
        elif linked:
            checked.append(f"linked by compiled references: {linked}")
    if st in ("conjectural", "not_established", "unresolved") and not str(trace["next_discriminator"]).strip():
        errs.append("a conjectural/open trace needs a next discriminator")
    return {"trace_id": trace.get("trace_id"), "valid": not errs, "status": st, "relation": trace.get("relation"),
            "identity_checked": checked, "errors": errs, "warnings": warns,
            "meaning": "mechanical validation of source/declaration identity and evidence linkage only — not a "
                       "judgement of mathematical truth or of the trace's prose"}


def render(trace, result=None):
    L = [f"### Inheritance trace `{trace['trace_id']}` — {trace['relation']} · **{trace['status']}**", "",
         f"- later: {trace['later'].get('assembly')} ({trace['later'].get('status_of_source')}) — {trace['later'].get('claim')}",
         f"  source sha256 `{trace['later'].get('source_sha256', '')[:16]}…`",
         "- prior: " + "; ".join(f"`{p['name']}` ({p.get('assembly', 'N')})" for p in trace["prior"]),
         "- premises: " + "; ".join(trace["premises"]), "- limitations: " + "; ".join(trace["limitations"]),
         "- evidence: " + "; ".join(f"{e['kind']}: {e.get('name') or e.get('path') or e.get('file') or e.get('note', '')}"
                                     for e in trace["evidence"]),
         f"- next discriminator: {trace['next_discriminator']}"]
    if trace.get("useful_separations"):
        L.append("- separations / failed converses kept: " + "; ".join(trace["useful_separations"]))
    if result:
        L.append(f"- validation: {'valid' if result['valid'] else 'INVALID'} ({len(result['identity_checked'])} identities "
                 f"checked{'; errors: ' + '; '.join(result['errors']) if result['errors'] else ''}) — identity only, not truth")
    return "\n".join(L) + "\n"


def template():
    return {"schema": SCHEMA, "trace_id": "T-…", "later": {"assembly": "BookIII-provisional", "claim": "…",
                                                           "source_file": None, "source_sha256": "…",
                                                           "identifiers": [], "status_of_source": "provisional"},
            "prior": [{"assembly": native_id([]), "name": "Cascade.…", "typeHash": "…"}],
            "relation": "translation_specialization", "premises": ["…"], "limitations": ["…"],
            "status": "lookup_lead", "evidence": [{"kind": "unrun", "note": "…"}],
            "next_discriminator": "…", "useful_separations": []}
