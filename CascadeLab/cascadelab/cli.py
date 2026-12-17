"""`cascadelab` — one discoverable entry point.  `cascadelab capabilities` lists every instrument."""
import argparse
import json
import sys
from pathlib import Path

from . import LAB_ID, VERSION


def _p(x):
    print(json.dumps(x, indent=1, default=str))


def cmd_status(a):
    from . import env
    _p(env.status())


def cmd_setup(a):
    from . import env
    _p(env.setup(build=a.build))


def _runtime_kit(arg):
    import os
    for c in [arg, os.environ.get("CASCADE_RUNTIME_KIT"), Path(__file__).resolve().parent.parent.parent / "CascadeRuntime"]:
        if c and (Path(c) / "bin" / "cascade-runtime").exists():
            return Path(c).resolve()
    return None


def cmd_up(a):
    """One command from a fresh directory to a ready Lab: extract+verify the selected foundation, provision
    Lean/Mathlib/its compiled build through CascadeRuntime with that foundation's lock (local bundle first; network
    only with --network), then report status.  Exit 0 = ready."""
    import subprocess
    from . import env, foundation
    rep = {"lab": LAB_ID, "foundation": foundation.identity(), "steps": []}
    s = env.setup(build=False)
    rep["steps"].append({"setup": {"archive_ok": s["archive"]["ok"], "n_verified": s.get("verify_before_build", {}).get("ok"),
                                   "n_root": str(env.n_root())}})
    if not s["archive"]["ok"] or not s.get("verify_before_build", {}).get("ok"):
        rep["status"] = "foundation archive or scratch copy failed verification (nothing was substituted)"
        _p(rep); return 1
    ready = env.lean_bin_dir() and env.cascade_exe().exists()
    kit = _runtime_kit(a.runtime_kit)
    if kit:
        lock = foundation.current().get("lock_path")
        if not lock and foundation.current()["id"] != "N":
            rep["status"] = "no runtime lock is registered for this foundation; nothing was substituted"
            _p(rep); return 3
        cmd = [str(kit / "bin" / "cascade-runtime")] + (["--lock", lock] if lock else []) + \
              sum((["--bundle", b] for b in a.bundle or []), []) + \
              (["--network"] if a.network else []) + ["provision", "--project", str(env.n_lean_dir())] + (["--minimal"] if a.minimal else [])
        p = subprocess.run(cmd, capture_output=True, text=True)
        try:
            out = json.loads(p.stdout)
        except ValueError:
            out = {"raw": p.stdout[-1500:], "stderr": p.stderr[-1500:]}
        rep["steps"].append({"runtime": {"cmd": cmd, "exit": p.returncode, "status": out.get("status"), "why": out.get("why"),
                                         "verification_kind": out.get("verification_kind"), "secs": out.get("secs")}})
        if p.returncode != 0:
            rep["status"] = "runtime provisioning failed (see why); nothing was substituted"
            _p(rep); return p.returncode
    elif not ready:
        if not a.network:
            rep["status"] = ("no CascadeRuntime kit found (--runtime-kit DIR or $CASCADE_RUNTIME_KIT) and Lean/N not ready; "
                             "re-run with --network to use the legacy path (lake exe cache get + lake build)")
            _p(rep); return 3
        b = env.setup(build=True)
        rep["steps"].append({"legacy_build": b.get("build")})
    env._LEAN_OK.clear()
    st = env.status()
    rep["status_now"] = st
    rep["ready"] = bool(st["lean_bin"] and st["n_built_cli"])
    rep["next"] = ["bin/cascadelab capabilities", "bin/cascadelab selftest --lean"]
    _p(rep)
    return 0 if rep["ready"] else 2


def cmd_verify_n(a):
    from . import env
    r = env.verify_n(a.root)
    _p({k: v for k, v in r.items() if k not in ("bad", "missing", "unlisted")} |
       {"bad": r["bad"][:20], "missing": r["missing"][:20], "unlisted": r.get("unlisted", [])[:20]})
    return 0 if r["ok"] else 1


def cmd_verify_lab(a):
    from . import env
    r = env.verify_lab()
    _p(r)
    return 0 if r["ok"] else 1


def cmd_ask(a):
    from . import native
    from .run import new_run_dir, preserve
    mode = "strict" if a.strict else "reference" if a.reference else "default"
    r = native.ask_files(a.files, mode=mode, timeout=a.timeout)
    d = new_run_dir("ask")
    preserve(d, "ask", r, inputs=a.files)
    keep = ("policy", "ns_parse", "ns_ask", "ns_run_total", "ops", "maxStates", "groundVars")
    reps = []
    for x in r["replies"]:
        y = {k: v for k, v in x.items() if k != "raw"}
        y.update({k: x["raw"][k] for k in keep if k in x.get("raw", {})})
        reps.append(y)
    _p({k: r[k] for k in ("cmd", "cwd", "exec_class", "exit", "mode", "wall_s", "fatal_file_error", "file_status")} |
       {"run_dir": str(d), "replies": reps})
    return 0 if r["exec_class"] == "ok" else 2


def cmd_oracle(a):
    """Independent Book I enumeration.  Default: N's parser is the authority — only queries N accepted are
    evaluated (exit 4 if any were rejected; 2 if N could not be run).  `--unvalidated`: exploratory, every reply
    labelled `native_authority: unvalidated`; never cite such a reply as an answer about N's input."""
    from .book1 import authority, oracle
    rc = 0
    for f in a.files:
        try:
            j = json.loads(Path(f).read_text()) if a.unvalidated else authority.load_doc(Path(f).read_text())
            qs = j.get("queries") or [j["query"]]
            inp = j["input"]
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
            print(json.dumps({"file": f, "class": "input_error", "why": f"{type(e).__name__}: {e}"}))
            rc = max(rc, 4)
            continue
        if a.unvalidated:
            st = None
        else:
            st = authority.native_status(f)
            if st["status"] == "execution_failed":
                print(json.dumps({"file": f, "class": "execution_failed", "why": "N's CLI could not be run to establish parse "
                                  "authority (use --unvalidated for exploratory use)", "exec_class": st["exec_class"],
                                  "fatal": st["fatal_file_error"]}))
                rc = max(rc, 2)
                continue
        for i, q in enumerate(qs):
            base = {"file": f, "name": q.get("name", "") if isinstance(q, dict) else "", "query_index": i}
            if st is not None:
                pq = st["per_query"][i] if i < len(st["per_query"]) else {"status": "missing_reply"}
                if pq["status"] != authority.ACCEPTED:
                    print(json.dumps(base | {"class": "not_evaluated", "native_authority": pq["status"],
                                             "n_message": pq.get("n_message"), "why": "N did not accept this query; no semantic answer exists for it"}))
                    rc = max(rc, 4)
                    continue
                label = "accepted"
            else:
                label = "unvalidated (exploratory; N's parser not consulted — not an answer about N's input)"
            try:
                ans = oracle.ask(inp, q, a.max_worlds)
            except Exception as e:  # noqa: BLE001 — an oracle crash is an execution failure, never an answer
                print(json.dumps(base | {"class": "oracle_error", "native_authority": label, "why": f"{type(e).__name__}: {e}"}))
                rc = max(rc, 2)
                continue
            print(json.dumps(base | ans | {"native_authority": label}))
    return rc


def cmd_gen(a):
    from .book1 import scale
    if a.kind == "local":
        doc = scale.local(a.k, nb=a.nb, cpd=a.cpd, ncons=a.ncons, seed=a.seed, band=a.band)
    elif a.kind == "house":
        doc = scale.house(a.m, a.coupling, a.variant)
    else:
        doc = scale.small_random(a.seed)
    nd, meta = scale.emit(doc)
    Path(a.out).write_text(json.dumps(nd))
    Path(a.out + ".meta.json").write_text(json.dumps({"generator": f"cascadelab.book1.scale.{a.kind}", "args": vars(a) | {"func": None}, "meta": meta}, default=str))
    _p({"wrote": a.out, "meta": meta})


def cmd_book1_diff(a):
    from .book1 import differential, scale
    docs = []
    from .book1 import authority
    for f in a.files or []:
        # keep the user's exact bytes for N and the record (CL-02 critique I3); integral numbers as N reads them
        docs.append((Path(f).stem, authority.load_doc(Path(f).read_text()), Path(f).read_bytes()))
    for s in a.small_seeds or []:
        docs.append((f"small_s{s}", scale.emit(scale.small_random(int(s)))[0]))
    if a.fuzz:
        from .book1 import fuzz
        s0, cnt = (int(x) for x in a.fuzz.split(":"))
        docs += [(f"fuzz_s{s}", fuzz.gen_doc(s)) for s in range(s0, s0 + cnt)]
    tr = []
    for t in a.transforms or []:
        name, rest = t.split(":", 1)
        if rest.startswith("map:"):
            tr.append((name, {int(x.split("=")[0]): int(x.split("=")[1]) for x in rest[4:].split(",") if x}))
        else:
            tr.append((name, int(rest)))
    rep = differential.differential(docs, modes=tuple(a.modes.split(",")), transforms=tr, max_worlds=a.max_worlds)
    if a.rows:
        with open(a.rows, "w") as f:
            for r in differential.rows(rep):
                f.write(json.dumps(r) + "\n")
    _p({"run_dir": rep["run_dir"], "summary": rep["summary"], "failing": rep["failing"]} | ({"rows": a.rows} if a.rows else {}))
    return 1 if rep["failing"] else 0


def cmd_legacy_convert(a):
    from .book1 import schema
    doc = json.loads(Path(a.inp).read_text())
    out, side, log = schema.convert_legacy(doc, budget_as_allowance=a.budget_as_allowance)
    Path(a.out).write_text(json.dumps(out))
    probs = schema.precheck(out)
    Path(a.out + ".translation.json").write_text(json.dumps({"source": a.inp, "sidecar": side, "log": log,
                                                            "precheck_of_output": probs}, indent=1))
    _p({"wrote": a.out, "log": log, "precheck_of_output": probs})
    return 4 if probs else 0       # CL-02 critique m3: output N would reject is not a successful conversion


def cmd_relational(a):
    """Exit 0 only if every requested step executed and the compared fields agree.
    Exit 1: disagreement.  Exit 2: execution failed/unperformed (Lean error, timeout, env).  Exit 4: invalid spec."""
    from .finite import relational as fr
    from .lean import client, relational as lr
    spec = json.loads(Path(a.spec).read_text())
    try:
        fr.validate_spec(spec)
    except fr.SpecError as e:
        _p({"spec": a.spec, "status": "invalid_spec", "why": str(e)})
        return 4
    py = {"well_typed": fr.well_typed(spec)}
    try:
        py["field"] = fr.field(spec)
    except OverflowError as e:
        py["field"] = {"resource": str(e)}
    out = {"spec": a.spec, "python_enumeration": py}
    rc = 0
    if not a.no_lean:
        r = client.ask_relational(spec, entry=a.entry, timeout=a.timeout, trace=a.trace)
        lab = [x for x in (r.get("lab") or []) if "trace" not in x]
        out["trace"] = next((x["trace"] for x in (r.get("lab") or []) if "trace" in x), None)
        out["n"] = {"exec_class": r["exec_class"], "exit": r.get("exit"), "lab": lab, "errors": r.get("errors"),
                    "run_dir": r.get("run_dir"), "why": r.get("why"), "lean_source_sha256": r.get("file_sha256")}
        if r["exec_class"] != "ok" or not lab:
            out["status"] = "execution_failed"
            out["comparison"] = {"status": "not_compared", "why": "N execution failed or printed no reply"}
            if a.kernel:
                out["kernel"] = {"status": "unperformed", "why": "N reply unavailable"}
            _p(out)
            return 2
        reply = lab[0].get("out", {})
        ans = reply.get("answer")
        if "resource" in py["field"]:
            out["comparison"] = {"status": "not_compared", "why": "Python enumeration cap (resource, not an answer)"}
        elif ans:
            nf = client.normalize_answer(ans)
            pf = (py["field"].get("outcome"), py["field"].get("possible"))
            nf, pf = tuple(nf), tuple(pf)
            out["comparison"] = {"field": "outcome+possible", "status": "agree" if nf == pf else "disagree",
                                 "n": nf, "python": pf, "projection": ["route"],
                                 "independence": "semantics independent; ENCODING shared (same spec): an encoding "
                                                 "error is reproduced by both — use a structurally different method for that"}
            rc = 0 if nf == pf else 1
        else:
            out["comparison"] = {"status": "not_compared", "why": "N refused (refusal preserved in n.lab)"}
        # validation agreement (CL-02 critique m4): N's invalid/malformed vs the enumeration's well_typed
        rf = (reply.get("refusal") or {})
        n_malformed = rf.get("refused") == "invalid" and (rf.get("decline") or {}).get("reason") == "malformed"
        out["validation"] = {"n_invalid_malformed": n_malformed, "python_well_typed": py["well_typed"],
                             "status": "agree" if n_malformed == (not py["well_typed"]) else "disagree"}
        if out["validation"]["status"] == "disagree":
            rc = max(rc, 1)
        if a.kernel:
            if not ans:
                out["kernel"] = {"status": "unperformed", "why": "no N answer to certify (N refused)"}
                rc = max(rc, 2)
            else:
                nf = client.normalize_answer(ans)
                k = client.ask_relational(spec, name="labK", entry=a.entry,
                                          kernel_check=(lr.verdict_lean(nf[0], nf[1]), lr.ROUTE_LEAN[reply["route"]]),
                                          timeout=a.timeout)
                ax = (k.get("axioms") or {}).get("labK_semantic")
                ok = k["exec_class"] == "ok" and ax is not None and "sorryAx" not in ax
                out["kernel"] = {"status": "kernel_checked" if ok else "not_checked",
                                 "statement": "labK.q.verdict labK.family.denote = <N answer> "
                                              "(decide +kernel on the setting reply; Cascade.askWith_sound_relational)",
                                 "lean_source_sha256": k.get("file_sha256"), "exec_class": k["exec_class"],
                                 "exit": k.get("exit"), "axioms": k.get("axioms"), "errors": k.get("errors"),
                                 "run_dir": k.get("run_dir")}
                if not ok:
                    rc = max(rc, 2)
    _p(out)
    return rc


def cmd_relational_fuzz(a):
    """Seeded differential test of N's relational setting against the enumeration (CascadeLab 1.9.0, issue #216).
    Exit 0: every compared spec agrees. 1: a disagreement (listed in `bad`). 2: N did not run or gave no reply."""
    import os
    from . import relational_fuzz as F, receipts
    from .registry import CAPABILITIES
    try:
        out, rc = F.run(a.seed0, a.count, plant=a.plant, no_lean=a.no_lean, timeout=a.timeout)
    except ValueError as e:
        _p({"status": "invalid_arguments", "why": str(e)})
        return 4
    out["warrant"] = {
        "warrant": "cross-checked" if out.get("status") == "agree" else out.get("status"),
        "examination": "N's compiled Cascade.askWith reply against relational-enum, an independent algorithm on the "
                       "same representation; outcome and possible-set, and N's invalid refusal against well_typed",
        "scope": f"the generated specs for seeds {a.seed0}..{a.seed0 + a.count - 1} only",
        "lean": "none: #eval of compiled code; for a kernel-checked verdict on one spec use `relational --kernel`",
        "shared_assumptions": ["the spec encoding (both sides read the same spec)"]}
    entry = next(c for c in CAPABILITIES if c["id"] == "relational-fuzz")
    out["environment"] = {"lab": LAB_ID, "build": os.environ.get("CASCADE_BUILD_ID") or "local (no server build)",
                          "tested_digest": receipts.tested_digest(entry)["digest"]}
    _p(out)
    return rc


def cmd_observability(a):
    """Exact linear observability (rank · invariant subspace · exact PBH · bounded witnesses), with result-level
    warrant.  Exit 0 when the routes agree, 1 if they disagree (no answer given), 4 for an invalid spec."""
    import os
    from .finite import observability as ob
    from . import receipts
    from .registry import CAPABILITIES
    try:
        r = ob.main(a.spec, a.witness_bound)
    except (ob.SpecError, ValueError) as e:
        _p({"error": "invalid spec", "why": str(e)}); return 4
    entry = next(c for c in CAPABILITIES if c["id"] == "observability")
    r["environment"] = {"lab": LAB_ID, "build": os.environ.get("CASCADE_BUILD_ID") or "local (no server build)",
                        "tested_digest": receipts.tested_digest(entry)["digest"], "spec": a.spec}
    _p(r)
    agree = r["state_observable"]["agree"] and r.get("target_recoverable", {"agree": True})["agree"]
    return 0 if agree else 1


def cmd_sql(a):
    """SQL experiments (CE-12): run · explore · replay · diff.  Exit 0 expectations met, 1 an expectation failed
    (or a replay differs), 2 execution failed or an expected comparison was not performed, 3 exploration refused
    (ceiling, uncontrolled), 4 invalid experiment."""
    from .sql import core as S, explore as E
    try:
        if a.action == "run":
            r = S.run_path(a.path, a.situation, a.keep)
            code = r["exit"]
            if a.out:
                with open(a.out, "w", encoding="utf-8") as f:
                    json.dump(r, f, indent=1, sort_keys=False)
                    f.write("\n")
                _p(dict(S.summary(r), result=a.out))
            else:
                _p(r)
            return code
        if a.action == "explore":
            r = E.explore_path(a.path, a.max_len, a.sample, a.seed, a.allow_uncontrolled, a.ceiling)
            if a.out:
                with open(a.out, "w", encoding="utf-8") as f:
                    json.dump(r, f, indent=1)
                    f.write("\n")
            _p(r if not a.out else {"label": r["label"], "domain": r["domain"],
                                    "targets": {t: v["claim"] for t, v in r["targets"].items()}, "result": a.out})
            return 0
        if a.action == "replay":
            r, code = S.replay(a.path, a.experiment)
            _p(r)
            return code
        if a.action == "diff":
            if not a.other:
                _p({"error": "diff needs two result files"}); return 4
            _p(S.diff(a.path, a.other))
            return 0
    except S.SpecError as e:
        _p({"error": "invalid experiment", "why": str(e)}); return 4
    except E.Refused as e:
        _p({"error": "refused", "why": str(e)}); return 3
    except (OSError, ValueError) as e:
        _p({"error": "execution failed", "why": f"{type(e).__name__}: {e}"}); return 2


def cmd_contract_review(a):
    """Contract review at a release move (1.7.0): snapshot · compare · clear.  See cascadelab/contracts.py."""
    from . import contracts as K, env, receipts
    from .registry import CAPABILITIES
    if a.action == "snapshot":
        from .directory import build, query as q
        d = q.default_indexes()
        if not d or q.Index(d[0]).id != foundation_id():
            build.build_n()
            d = q.default_indexes()
        ix = q.Index(d[0])
        b = receipts.build_identity()["registered"]
        snap = K.snapshot(CAPABILITIES, ix.decls, K.native_manifest(env.n_root()), b, foundation_id())
        out = Path(a.args[0]) if a.args else K.CONTRACTS / "snapshots" / f"{b}.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(snap, indent=1, ensure_ascii=False) + "\n")
        missing = sorted(n for c in snap["cites"].values() for n in c.get("declarations", []) if snap["declarations"].get(n) is None)
        _p({"snapshot": str(out), "build": b, "foundation": snap["foundation"], "declarations": len(snap["declarations"]),
            "cited_declarations_missing": missing})
        return 0 if not missing else 1
    if a.action == "compare":
        if len(a.args) != 2:
            raise SystemExit("contract-review compare OLD_SNAPSHOT NEW_SNAPSHOT [--write]")
        old, new = (json.loads(Path(x).read_text()) for x in a.args)
        r = K.compare(old, new, CAPABILITIES)
        if a.write:
            p = K.review_path(r["old"], r["new"])
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(r, indent=1, ensure_ascii=False) + "\n")
            r["written"] = str(p)
        _p(r)
        return 0
    if a.action == "clear":
        if len(a.args) != 2 or not (a.judgment and a.reason and a.by):
            raise SystemExit("contract-review clear REVIEW.json ID --judgment meaning-unchanged|contract-updated --reason TEXT --by WHO")
        p = Path(a.args[0])
        r = K.clear(json.loads(p.read_text()), a.args[1], a.judgment, a.reason, a.by)
        p.write_text(json.dumps(r, indent=1, ensure_ascii=False) + "\n")
        _p({"cleared": a.args[1], **r["clearances"][a.args[1]]})
        return 0
    raise SystemExit("contract-review snapshot|compare|clear")


def foundation_id():
    from . import foundation
    return foundation.current()["id"]


def cmd_lean(a):
    """Axioms/axiom_status come from a separate Lab-controlled check (CL-03); `--no-verify-axioms` skips it and
    reports only what the file printed, labelled untrusted."""
    from .lean import client
    r = client.run_lean(a.file, timeout=a.timeout, verify=not a.no_verify_axioms)
    keys = ("exec_class", "exit", "wall_s", "lab", "errors", "axioms", "axiom_status", "axiom_warning", "axiom_verification",
            "axioms_printed_by_file_untrusted", "why")
    if a.no_verify_axioms:
        r["axiom_status_UNVERIFIED"] = r.pop("axiom_status", None)
        keys += ("axiom_status_UNVERIFIED",)
    _p({k: r.get(k) for k in keys if k in r} | {"stdout_tail": (r.get("stdout") or "")[-1500:]})
    return 0 if r["exec_class"] == "ok" else 2


def cmd_history(a):
    """Exit 0 agree (or not_compared because a method was capped) · 1 disagreement · 2 execution error · 4 invalid input."""
    from .finite import history as h
    obs = a.obs.split(",")
    bad = [o for o in obs if o not in h.OBS]
    try:
        if bad:
            raise h.SystemError_(f"unknown observation notion(s) {bad}; choose from {list(h.OBS)}")
        if a.system:
            j = json.loads(Path(a.system).read_text())
            h.validate_system(j["system"], j["keys"])
            S, keys = h.System.from_json(j["system"]), j["keys"]
        else:
            S, keys = h.random_system(a.seed, a.states, a.labels, a.p_disabled, a.keys)
    except (h.SystemError_, KeyError, TypeError, ValueError) as e:
        _p({"status": "invalid_input", "why": f"{type(e).__name__}: {e}"})
        return 4
    try:
        res = [h.cross_check(S, keys, o, a.max_len) for o in obs]
    except Exception as e:  # noqa: BLE001
        _p({"status": "execution_failed", "why": f"{type(e).__name__}: {e}"})
        return 2
    _p({"system": S.to_json(), "keys": keys, "results": res})
    return 1 if any(r["agree"] is False for r in res) else 0


def cmd_bank(a):
    """Exit 0 ok · 1 status/validation not ok · 3 refused (sampler HOLD, broken chain, identity, conflict) · 4 bad input."""
    from .bank import workflow as w, portable as P
    need = {"import-history": False, "prereg": True, "select": True, "open-batch": True, "close-batch": True,
            "export": True, "restore": True, "validate-snapshot": False, "branch": True, "reconcile": True,
            "reader-packet": True, "record": True, "history-from-collection": True, "history-evidence": True}
    try:
        if need.get(a.action) and not a.arg:
            raise SystemExit(f"bank {a.action} needs its argument (see `bank --help`)")
        act = a.action
        if act == "init":
            _p(w.init(a.wd, a.archive)); return 0
        if act == "init-synthetic":
            _p(w.init_synthetic(a.wd, n_cases=a.cases)); return 0
        if act == "selftest":
            r = w.selftest(a.wd); _p(r); return r["exit"]
        if act == "import-history":
            _p(w.import_history(a.wd, a.arg)); return 0
        if act == "prereg":
            _p(w.preregister(a.wd, a.arg)); return 0
        if act == "select":
            r = w.select(a.wd, a.arg, a.allow_exploratory_discovery); _p(r); return 3 if r["exit"] else 0
        if act == "open-batch":
            r = w.open_batch(a.wd, a.arg, a.participant); _p(r); return 3 if r["exit"] else 0
        if act == "close-batch":
            if not a.outcome:
                raise SystemExit("close-batch needs --outcome completed|failed|withdrawn")
            r = w.close_batch(a.wd, a.arg, a.outcome, a.participant); _p(r); return 3 if r["exit"] else 0
        if act == "status":
            r = w.status(a.wd, a.trust); _p(r); return 0 if r.get("ok") else 1
        if act == "checkpoint":
            r = P.checkpoint(a.wd); _p(r); return 0 if r["chain_ok"] else 1
        if act == "export":                      # bank export WD OUT.json [--protected-out DIR]
            _p(P.export(a.wd, a.arg, a.protected_out, handoff=a.handoff)); return 0
        if act == "restore":                     # bank restore SNAPSHOT NEWWD [--trust HEAD] [--archive ZIP]
            if a.branch:                         # 1.0.0 silently ignored --branch here and restored a reference copy
                raise SystemExit("bank restore does not make branches; use `bank branch SNAPSHOT NEWWD --branch NAME`")
            _p(P.restore(a.wd, a.arg, a.archive, a.trust, None, a.protected)); return 0
        if act == "branch":                      # bank branch SNAPSHOT NEWWD --branch NAME
            if not a.branch:
                raise SystemExit("bank branch needs --branch NAME")
            _p(P.restore(a.wd, a.arg, a.archive, a.trust, a.branch, a.protected)); return 0
        if act == "validate-snapshot":           # bank validate-snapshot SNAPSHOT [--trust HEAD]
            r = P.validate_snapshot(a.wd, a.archive, a.trust, a.protected); _p(r); return 0 if r["ok"] else 1
        if act == "reconcile":                   # bank reconcile WD BRANCH_SNAPSHOT
            r = P.reconcile(a.wd, a.arg, a.trust); _p(r); return 0
        if act == "reader-packet":               # bank reader-packet WD BATCH --questions Q --participant P --out DIR
            if not (a.questions and a.participant and a.out):
                raise SystemExit("reader-packet needs --questions, --participant and --out")
            _p(w.reader_packet(a.wd, a.arg, a.questions, a.participant, a.out)); return 0
        if act == "record":                      # bank record WD BATCH --kind K --participant P --file F
            if not (a.kind and a.participant and a.file):
                raise SystemExit("record needs --kind, --participant and --file")
            _p(w.add_record(a.wd, a.arg, a.kind, a.participant, a.file, a.note)); return 0
        if act == "rule":                        # bank rule WD [--families 5] [--label domains] [--seed S]
            _p(w.rule_template(a.wd, a.families, a.label, a.seed or "rule")); return 0
        if act == "history-from-collection":     # bank history-from-collection MAINTAINED.json OUT.json --source-label L
            ev = w.history_from_collection(a.wd, a.source_label or Path(a.wd).name)
            Path(a.arg).write_text(json.dumps(ev, indent=1)); _p({"wrote": a.arg, "uses": len(ev["uses"]),
                                                                  "reserved_unopened_families": len(ev["reserved_unopened_families"])}); return 0
        if act == "history-evidence":            # bank history-evidence WD MAINTAINED_COLLECTION.json --item ITEM --participant P
            if not (a.item and a.participant):
                raise SystemExit("history-evidence needs --item and --participant")
            _p(w.history_evidence(a.wd, a.item, a.arg, a.participant, a.source_label)); return 0
        if act == "review-retirement":           # bank review-retirement WD --item I --evidence-seq N --participant P --note WHY
            if not (a.item and a.evidence_seq is not None and a.participant and a.note):
                raise SystemExit("review-retirement needs --item, --evidence-seq, --participant and --note")
            _p(w.review_retirement(a.wd, a.item, a.evidence_seq, a.participant, a.note)); return 0
        if act == "migrate":
            _p(w.migrate(a.wd)); return 0
    except SystemExit as e:
        print(json.dumps({"status": "refused_or_failed", "why": str(e)}), file=sys.stderr)
        return 3
    except (FileNotFoundError, json.JSONDecodeError) as e:
        print(json.dumps({"status": "input_error", "why": f"{type(e).__name__}: {e}"}), file=sys.stderr)
        return 4


def cmd_dir(a):
    """Exit 0 ok · 3 stale/mismatched index or no index · 4 not found/ambiguous/bad input."""
    from .directory import build, query as q
    try:
        if a.action == "build":
            if a.assembly and a.assembly not in build.native_ids():
                _p(build.build_assembly(a.assembly, a.status, a.source_root, a.modules.split(","), a.roots.split(","),
                                        a.olean_dir, out=a.out, label=a.label, force=a.force))
            else:
                _p(build.build_n(a.n_root, a.out, force=a.force))
            return 0
        if a.action == "check":
            dirs = a.index or q.default_indexes()
            rs = [q.check(d, deep=a.deep) for d in dirs]
            _p({"indexes": rs} if rs else {"indexes": [], "why": "no index for the selected foundation (run `dir build`)"})
            return 0 if rs and all(r["fresh"] for r in rs) else 3
        if a.action == "passage":
            r = q.passage(a.term, find_text=a.find)
            _p(r); return 4 if r.get("status") == "not found" else 0
        if a.action == "assemblies":
            _p(json.loads((build.directory_root() / "ASSEMBLIES.json").read_text())); return 0
        ixs = q.open_indexes(a.index, a.allow_stale)
        if a.action == "duplicates":
            from .directory import duplicates as dup
            r = dup.report(ixs, a.pair, a.rename, a.budget, a.max_group, a.named_only)
            if a.markdown:
                print(dup.markdown(r), end="")
            else:
                _p(r)
            return 2 if any(p["verdict"] == "missing" for p in r["named_pairs"]) else 0
        if not a.term:
            raise SystemExit("this action needs a TERM/NAME")
        if a.action == "compare":
            from .directory import compare as cmp
            if not (a.file and a.candidate):
                raise SystemExit("compare needs ORIGINAL --file CANDIDATE.lean --candidate NAME")
            r = cmp.compare(a.term, a.file, a.candidate, ixs, a.equiv, a.budget if a.budget != 200000 else 400000,
                            a.downstream_limit)
            if a.markdown:
                print(cmp.markdown(r), end="")
            else:
                _p(r)
            return 0 if r.get("status") == "compared" else 2
        if a.action == "find":
            r = q.find(a.term, ixs, a.kind, a.module, a.limit, tuple(a.fields.split(",")), a.include_aux)
            if a.from_module:
                from .directory import position as pos
                for h in r["hits"]:
                    p = pos.position(h["name"], a.from_module, ixs)
                    h["position"] = {k: p.get(k) for k in ("status", "facts", "if_imported")}
                r["position_note"] = pos.NOTE
            _p(r); return 0
        if a.action == "position":
            from .directory import position as pos
            if not a.from_module:
                raise SystemExit("position needs --from MODULE")
            r = pos.position(a.term, a.from_module, ixs, a.at)
            _p(r); return 4 if r.get("status") == "not found" else 0
        r = {"show": lambda: q.show(a.term, ixs, a.source_lines), "module": lambda: q.module(a.term, ixs, a.limit, a.include_aux), "same-type": lambda: q.same_type(a.term, ixs, a.limit),
             "uses": lambda: q.uses(a.term, ixs, a.limit, not a.all_refs), "used-by": lambda: q.used_by(a.term, ixs, a.limit),
             "cites": lambda: q.cites(a.term, ixs, a.limit)}[a.action]()
        _p(r)
        return 4 if r.get("status") in ("not found", "ambiguous") else 0
    except q.Stale as e:
        print(json.dumps({"status": "stale_or_missing_index", "why": str(e)[:3000]}), file=sys.stderr)
        return 3
    except SystemExit as e:
        print(json.dumps({"status": "refused_or_failed", "why": str(e)}), file=sys.stderr)
        return 3


def cmd_trace(a):
    """Exit 0 valid · 1 invalid · 3 stale index · 4 bad input."""
    from .directory import query as q, traces as t
    from .lean import client
    if a.action == "template":
        _p(t.template()); return 0
    try:
        tr = json.loads(Path(a.file).read_text())
    except (OSError, ValueError) as e:
        print(json.dumps({"status": "input_error", "why": str(e)}), file=sys.stderr); return 4
    try:
        ixs = q.open_indexes(a.index, a.allow_stale)
    except q.Stale as e:
        print(json.dumps({"status": "stale_or_missing_index", "why": str(e)[:2000]}), file=sys.stderr); return 3
    from . import env
    res = t.validate(tr, ixs, env.n_root(), run=a.run, verifier=lambda f: client.verify_axioms(f, timeout=900))
    if a.action == "render":
        print(t.render(tr, res)); return 0 if res["valid"] else 1
    _p(res)
    return 0 if res["valid"] else 1


def cmd_toy(a):
    """The Toy Box (CE-24): `toy` alone shows the entrance.  Exit 0 ok, 4 invalid input or refused material."""
    from . import toybox as T
    try:
        if not a.action:
            _p(T.ENTRANCE); return 0
        if a.action == "determine":
            if not a.args:
                _p({"error": "toy determine SPEC.json"}); return 4
            r = T.determine(a.args[0], a.budget)
        elif a.action == "witness":
            if not a.args or not a.compare:
                _p({"error": "toy witness RESULT.json --compare NAME"}); return 4
            r = T.witness(a.args[0], a.compare)
        elif a.action == "keep":
            if not a.args or not a.name:
                _p({"error": "toy keep FILE... --name N [--claim TEXT] [--interpretation TEXT --by WHO]"}); return 4
            r = T.keep(a.args, a.name, a.claim, a.interpretation, a.by, a.cmd_line, a.dir)
        elif a.action == "reinterpret":
            if not a.args or not a.text or not a.by:
                _p({"error": "toy reinterpret DIR --by WHO --text TEXT"}); return 4
            r = T.reinterpret(a.args[0], a.by, a.text, a.claim)
        else:
            if not a.args:
                _p({"error": "toy show DIR"}); return 4
            r = T.show(a.args[0])
    except (T.ToyError, KeyError) as e:
        _p({"error": "refused" if "protected" in str(e) else "invalid", "why": str(e)}); return 4
    except (OSError, ValueError) as e:
        _p({"error": "execution failed", "why": f"{type(e).__name__}: {e}"}); return 2
    if a.out:
        Path(a.out).write_text(json.dumps(r, indent=1) + "\n")
        r = {"result": a.out, **{k: r[k] for k in ("targets", "find") if k in r}}
    _p(r)
    return r.get("exit", 0) if isinstance(r, dict) else 0


def cmd_trial(a):
    """Implementation trials (CE-24).  Exit 0 ok (run: every run passed or was not applicable), 1 any run that did not
    (fail, error, inconclusive, not_comparable) or a replay differs, 2 execution failed, 4 invalid trial or arguments."""
    from . import trial as T
    try:
        act, args = a.action, a.args
        need = {"show": 1, "status": 1, "run": 1, "replay": 1, "branch": 2, "retire": 2, "witness": 1, "regress": 2,
                "grounds": 1, "find": 1, "new": 1}
        if act != "list" and len(args) < need[act]:
            _p({"error": f"trial {act} needs {need[act]} argument(s)"}); return 4
        if act == "list":
            _p({"trials": T.listing(), "roots": [T._rel(r) for r in T.roots()],
                "next": "cascadelab trial show CAPABILITY"}); return 0
        if act == "show":
            _p(T.show(args[0])); return 0
        if act == "status":
            _p(T.status(args[0])); return 0
        if act == "run":
            lim = json.loads(a.limits) if a.limits else None
            r = T.run(args[0], a.alt, a.workload, a.timeout, lim, not a.no_save)
            _p(r)
            return 0 if all(x["verdict"] in ("pass", "not_applicable") for x in r["runs"]) else 1
        if act == "replay":
            r, code = T.replay(args[0]); _p(r); return code
        if act == "branch":
            _p(T.branch(args[0], args[1], a.as_name, a.note, a.demand)); return 0
        if act == "retire":
            _p(T.retire(args[0], args[1], a.reason, a.by)); return 0
        if act == "witness":
            _p(T.witness(args[0], not a.no_minimize, a.out)); return 0
        if act == "regress":
            _p(T.regress(args[0], args[1], a.as_name)); return 0
        if act == "grounds":
            r = T.grounds(args[0], a.check, a.accept, a.by); _p(r)
            return 1 if any(g["state"] != "current" for g in r["grounds"]) else 0
        if act == "find":
            _p(T.search(args[0])); return 0
        if act == "new":
            _p(T.new(args[0], a.dir)); return 0
    except (T.TrialError, KeyError) as e:
        _p({"error": "invalid", "why": f"{type(e).__name__}: {e}"}); return 4
    except (OSError, ValueError, TypeError, AttributeError) as e:
        _p({"error": "execution failed", "why": f"{type(e).__name__}: {e}"}); return 2


def cmd_existing(a):
    """What already exists (CE-36): the words go unchanged to CascadeMemory/consolidation/existing.py of this checkout,
    and its output and exit status come back unchanged.  Exit 2 with `"error": "unavailable"` when the checkout has no
    such script."""
    from . import existing
    return existing.main(a.args)


def cmd_capabilities(a):
    from .registry import render
    print(render())


def cmd_selftest(a):
    """The Lab tests.  `selftest --lean` runs everything; `selftest --lean NAME...` runs only the named instruments
    (registry ids: their checked example and the tests the index maps to them)."""
    import subprocess
    root = Path(__file__).resolve().parent.parent
    args = [sys.executable, "-I", str(root / "tests" / "run_tests.py")] + (["--lean"] if a.lean else [])
    if a.names:
        args += ["--only", ",".join(a.names)]
    if a.receipt is not None:
        args += ["--receipt", a.receipt]
    return subprocess.call(args)


def cmd_freshness(a):
    """Execution compatibility per instrument, from receipts only (the index's `versions` line is not evidence)."""
    from . import receipts
    from .registry import CAPABILITIES
    known = {c["id"] for c in CAPABILITIES}
    bad = [n for n in a.names if n not in known]
    if bad:
        _p({"error": "unknown instrument", "unknown": bad, "known": sorted(known)}); return 4
    try:
        from . import contracts
        contract = contracts.states(CAPABILITIES)
    except ImportError:
        contract = None
    r = receipts.freshness(CAPABILITIES, a.names or None, a.receipts or None, contract)
    if a.brief:
        _p({"active_build": r["active_build"], "receipts_read": r["receipts_read"],
            "instruments": {i: {"execution": x["execution"], "contract": x["contract"].get("state")}
                            for i, x in r["instruments"].items()}})
    else:
        _p(r)
    return 0


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    # `existing`: every word after it belongs to the repository's script, its options included, so it is taken here
    # and not by this parser (which would claim a leading option).  The foundation selection does not bear on it.
    i = 2 if argv[:1] == ["--foundation"] else 1 if argv[:1] and argv[0].startswith("--foundation=") else 0
    if argv[i:i + 1] == ["existing"]:
        from . import existing
        return existing.main(argv[i + 1:])
    from .bank import everyday
    if everyday.is_everyday(argv):              # the living bank's everyday commands (server bank by default)
        return everyday.main(argv)
    if argv[:2] == ["bank", "--help-ledger"]:
        argv = ["bank", "--help"]
    ap = argparse.ArgumentParser(prog="cascadelab", description=f"{LAB_ID}: research instruments over an exact Cascade "
                                 "foundation (default: the source of VERSIONS.json cascade.active_release)")
    ap.add_argument("--version", action="version", version=LAB_ID)
    ap.add_argument("--foundation", help="registered foundation id for this command, e.g. N for historical "
                                         "reproduction (default: VERSIONS.json adopted)")
    sp = ap.add_subparsers(dest="cmd", required=True)
    s = sp.add_parser("status", help="selected foundation, toolchain, scratch source, Lab identity"); s.set_defaults(f=cmd_status)
    s = sp.add_parser("up", help="ONE COMMAND: extract+verify the selected foundation, provision Lean/Mathlib/its build via CascadeRuntime, report readiness")
    s.add_argument("--runtime-kit"); s.add_argument("--bundle", action="append"); s.add_argument("--network", action="store_true")
    s.add_argument("--minimal", action="store_true"); s.set_defaults(f=cmd_up)
    s = sp.add_parser("setup", help="extract the selected foundation to scratch, verify; --build runs lake"); s.add_argument("--build", action="store_true"); s.set_defaults(f=cmd_setup)
    s = sp.add_parser("verify-n", help="byte-check the scratch source against the selected foundation's manifest"); s.add_argument("--root"); s.set_defaults(f=cmd_verify_n)
    s = sp.add_parser("verify-lab", help="check Lab sources against MANIFEST.sha256"); s.set_defaults(f=cmd_verify_lab)
    s = sp.add_parser("ask", help="N native CLI (polar/which JSON), classified replies")
    s.add_argument("files", nargs="+"); g = s.add_mutually_exclusive_group(); g.add_argument("--strict", action="store_true"); g.add_argument("--reference", action="store_true")
    s.add_argument("--timeout", type=int, default=600); s.set_defaults(f=cmd_ask)
    s = sp.add_parser("oracle", help="independent Book I enumeration (N's parser decides admissible inputs; --unvalidated: exploratory)")
    s.add_argument("files", nargs="+"); s.add_argument("--max-worlds", type=int, default=2_000_000)
    s.add_argument("--unvalidated", action="store_true", help="skip N's parse authority; replies labelled unvalidated"); s.set_defaults(f=cmd_oracle)
    s = sp.add_parser("gen", help="seeded Book I generators (local/house/small)")
    s.add_argument("kind", choices=["local", "house", "small"]); s.add_argument("out")
    s.add_argument("--k", type=int, default=4); s.add_argument("--nb", type=int, default=4); s.add_argument("--cpd", type=int, default=2)
    s.add_argument("--ncons", type=int, default=3); s.add_argument("--seed", type=int, default=0); s.add_argument("--band", type=int)
    s.add_argument("--m", type=int, default=2); s.add_argument("--coupling", default="chain"); s.add_argument("--variant", default="free")
    s.set_defaults(f=cmd_gen)
    s = sp.add_parser("book1-diff", help="N vs oracle, full fields, plus representation changes")
    s.add_argument("--files", nargs="*"); s.add_argument("--small-seeds", nargs="*")
    s.add_argument("--fuzz", help="SEED0:COUNT full-grammar documents independent of the oracle (book1.fuzz)")
    s.add_argument("--transforms", nargs="*", help="NAME:SEED or NAME:map:OLD=NEW,... (NAME: relabel_bearers, permute_descriptions, relabel_blobs; reorder takes SEED)")
    s.add_argument("--modes", default="default"); s.add_argument("--max-worlds", type=int, default=200_000)
    s.add_argument("--rows", help="also write one JSON row per (document, query, mode) to this file"); s.set_defaults(f=cmd_book1_diff)
    s = sp.add_parser("legacy-convert", help="old Book I case JSON → N schema with translation log")
    s.add_argument("inp"); s.add_argument("out"); s.add_argument("--budget-as-allowance", action="store_true"); s.set_defaults(f=cmd_legacy_convert)
    s = sp.add_parser("relational-fuzz", help="seeded differential test: N's relational setting vs the enumeration")
    s.add_argument("seed0", type=int); s.add_argument("count", type=int)
    s.add_argument("--plant", type=int, default=None, help="adverse control: give this seed an impossible expectation")
    s.add_argument("--no-lean", action="store_true"); s.add_argument("--timeout", type=int, default=3000)
    s.set_defaults(f=cmd_relational_fuzz)
    s = sp.add_parser("relational", help="relational family question: N (Lean) vs independent enumeration")
    s.add_argument("spec"); s.add_argument("--entry", default="askWith", choices=["askWith", "ask", "setting"])
    s.add_argument("--kernel", action="store_true", help="also kernel-check answer and semantic verdict")
    s.add_argument("--trace", action="store_true", help="also print validation and every route's own answer/decline")
    s.add_argument("--no-lean", action="store_true"); s.add_argument("--timeout", type=int, default=900); s.set_defaults(f=cmd_relational)
    s = sp.add_parser("lean", help="run a Lean client file against scratch N (axioms verified separately)"); s.add_argument("file"); s.add_argument("--timeout", type=int, default=900)
    s.add_argument("--no-verify-axioms", action="store_true", help="skip the separate axiom check (faster; axioms then UNVERIFIED)"); s.set_defaults(f=cmd_lean)
    s = sp.add_parser("contract-review", help="release-move contract review: snapshot [OUT] · compare OLD NEW [--write] · clear REVIEW ID --judgment J --reason R --by WHO")
    s.add_argument("action", choices=["snapshot", "compare", "clear"]); s.add_argument("args", nargs="*")
    s.add_argument("--write", action="store_true"); s.add_argument("--judgment"); s.add_argument("--reason"); s.add_argument("--by")
    s.set_defaults(f=cmd_contract_review)
    s = sp.add_parser("observability", help="exact linear observability of x'=Ax, y=Cx (and target F): four routes, result-level warrant")
    s.add_argument("spec"); s.add_argument("--witness-bound", type=int); s.set_defaults(f=cmd_observability)
    s = sp.add_parser("sql", help="SQL experiments: run EXP.json · explore EXP.json · replay RESULT.json · diff R1 R2 "
                                  "(realizations of a finite situation in SQLite; raw observations; explicit comparisons)")
    s.add_argument("action", choices=["run", "explore", "replay", "diff"]); s.add_argument("path"); s.add_argument("other", nargs="?")
    s.add_argument("--out"); s.add_argument("--situation", help="run: replace the situation's relations from this JSON")
    s.add_argument("--keep", help="run: write each realization's final database here"); s.add_argument("--experiment", help="replay: the experiment file, if moved")
    s.add_argument("--max-len", type=int); s.add_argument("--sample", type=int); s.add_argument("--seed", type=int, default=0)
    s.add_argument("--allow-uncontrolled", action="store_true"); s.add_argument("--ceiling", type=int)
    s.set_defaults(f=cmd_sql)
    s = sp.add_parser("toy", help="the Toy Box: determine (what evidence determines; witnesses by your check) · "
                                  "witness (first disagreement of a saved SQL run) · keep/reinterpret/show (retain a run "
                                  "and its readings); `toy` alone shows the entrance")
    s.add_argument("action", nargs="?", choices=["determine", "witness", "keep", "reinterpret", "show"])
    s.add_argument("args", nargs="*"); s.add_argument("--budget", type=int); s.add_argument("--compare")
    s.add_argument("--name"); s.add_argument("--claim"); s.add_argument("--interpretation"); s.add_argument("--by")
    s.add_argument("--text"); s.add_argument("--cmd", dest="cmd_line"); s.add_argument("--dir"); s.add_argument("--out")
    s.set_defaults(f=cmd_toy)
    s = sp.add_parser("trial", help="implementation trials: list · show CAP · status CAP · run CAP [--alt A@V] "
                                    "[--workload W] · replay RUN · branch CAP A@V · retire CAP A[@V] --reason · "
                                    "witness RUN · regress CAP WITNESS · grounds CAP [--check] · find TERM · new NAME")
    s.add_argument("action", choices=["list", "show", "status", "run", "replay", "branch", "retire", "witness",
                                      "regress", "grounds", "find", "new"])
    s.add_argument("args", nargs="*"); s.add_argument("--alt"); s.add_argument("--workload")
    s.add_argument("--timeout", type=int, default=60); s.add_argument("--limits", help="JSON merged into the workload's limits")
    s.add_argument("--no-save", action="store_true"); s.add_argument("--as", dest="as_name"); s.add_argument("--note")
    s.add_argument("--demand"); s.add_argument("--reason"); s.add_argument("--by"); s.add_argument("--no-minimize", action="store_true")
    s.add_argument("--out"); s.add_argument("--check", action="store_true"); s.add_argument("--accept"); s.add_argument("--dir")
    s.set_defaults(f=cmd_trial)
    s = sp.add_parser("history", help="update systems: word enumeration vs pair exploration vs descent")
    s.add_argument("--system"); s.add_argument("--seed", type=int, default=0); s.add_argument("--states", type=int, default=4)
    s.add_argument("--labels", type=int, default=2); s.add_argument("--keys", type=int, default=2); s.add_argument("--p-disabled", type=float, default=0.2)
    s.add_argument("--obs", default="trace,final_key,each_key"); s.add_argument("--max-len", type=int); s.set_defaults(f=cmd_history)
    s = sp.add_parser("bank", help="the living case bank — `cascadelab bank` alone shows the everyday commands "
                                   "(draw, open, add, note, flag, retire, exposure, status); the forms below are the "
                                   "portable ledger's lower-level operations")
    s.add_argument("action", choices=["init", "init-synthetic", "selftest", "import-history", "prereg", "select", "open-batch",
                                      "close-batch", "status", "checkpoint", "export", "restore", "branch", "validate-snapshot",
                                      "reconcile", "reader-packet", "record", "rule", "history-from-collection",
                                      "history-evidence", "review-retirement", "migrate"])
    s.add_argument("wd", help="working directory (restore/branch/validate-snapshot: the SNAPSHOT file; "
                              "history-from-collection: the maintained collection)")
    s.add_argument("arg", nargs="?", help="prereg file · prereg id · batch · OUT snapshot · NEW working dir · branch snapshot · evidence")
    s.add_argument("--outcome", choices=["completed", "failed", "withdrawn"])
    s.add_argument("--allow-exploratory-discovery", action="store_true")
    s.add_argument("--trust", help="a head digest recorded outside the ledger (checkpoint)")
    s.add_argument("--archive", help="the exact bank archive (default: this Lab's INPUTS copy)")
    s.add_argument("--branch"); s.add_argument("--protected-out"); s.add_argument("--protected")
    s.add_argument("--participant"); s.add_argument("--questions"); s.add_argument("--out")
    s.add_argument("--kind", choices=["questions", "reading", "formalization", "comparison", "supply", "regression", "outcome", "note"])
    s.add_argument("--file"); s.add_argument("--note"); s.add_argument("--families", type=int, default=5)
    s.add_argument("--label", default="domains"); s.add_argument("--seed"); s.add_argument("--item")
    s.add_argument("--evidence-seq", type=int); s.add_argument("--source-label")
    s.add_argument("--handoff", action="store_true", help="export: MOVE authority (this WD becomes read-only)")
    s.add_argument("--cases", type=int, default=16, help="init-synthetic: number of synthetic cases (2 per family)")
    s.set_defaults(f=cmd_bank)
    s = sp.add_parser("dir", help="source-bound directory of earlier mathematics: build|check|find|show|module|uses|used-by|cites|assemblies|position|duplicates|compare")
    s.add_argument("action", choices=["build", "check", "find", "show", "module", "uses", "used-by", "cites", "same-type",
                                      "passage", "assemblies", "position", "duplicates", "compare"])
    s.add_argument("term", nargs="?"); s.add_argument("--index", action="append", help="index directory (repeatable; default: the selected foundation + registered later assemblies built on it)")
    s.add_argument("--allow-stale", action="store_true", help="label hits STALE instead of refusing")
    s.add_argument("--limit", type=int, default=10); s.add_argument("--kind"); s.add_argument("--module")
    s.add_argument("--fields", default="name,doc,type"); s.add_argument("--source-lines", type=int, default=30)
    s.add_argument("--all-refs", action="store_true", help="uses: include Lean/Mathlib constants")
    s.add_argument("--include-aux", action="store_true", help="find/module: also generated auxiliaries (.eq_1, match_…)")
    s.add_argument("--find", help="passage: list line numbers containing this text")
    s.add_argument("--from", dest="from_module", help="position (and find): the module a result would be used from")
    s.add_argument("--at", help="position: the declaration of --from at which it would be used (later declarations flagged)")
    s.add_argument("--pair", nargs=2, action="append", default=[], metavar=("A", "B"), help="duplicates: also decide this named pair")
    s.add_argument("--rename", action="append", default=[], metavar="A=B", help="duplicates: a renaming tried on every named pair (tier 3); repeat for several")
    s.add_argument("--budget", type=int, default=200000, help="duplicates: heartbeats per definitional-equality check")
    s.add_argument("--max-group", type=int, default=40, help="duplicates: larger same-type groups are listed, not paired")
    s.add_argument("--markdown", action="store_true", help="duplicates: print the report as Markdown")
    s.add_argument("--named-only", action="store_true", help="duplicates: decide only the --pair pairs (no candidate search)")
    s.add_argument("--file", help="compare: the Lean file holding the candidate (Mode A: compiled alongside the original)")
    s.add_argument("--candidate", help="compare: the candidate declaration's name in --file")
    s.add_argument("--equiv", help="compare: a theorem in --file proving orig <-> cand (statements) or orig = cand (values)")
    s.add_argument("--downstream-limit", type=int, default=400, help="compare: downstream declarations listed with their axioms")
    s.add_argument("--deep", action="store_true", help="check: regenerate the foundation index in a scratch dir and compare (≈2 min)")
    s.add_argument("--n-root"); s.add_argument("--out"); s.add_argument("--force", action="store_true")
    s.add_argument("--assembly", help="build: a LATER assembly id (default: the selected foundation's own index)"); s.add_argument("--status", default="provisional", choices=["provisional", "canonical"])
    s.add_argument("--source-root"); s.add_argument("--modules"); s.add_argument("--roots"); s.add_argument("--olean-dir"); s.add_argument("--label")
    s.set_defaults(f=cmd_dir)
    s = sp.add_parser("trace", help="inheritance traces: validate|render|template (identity, not truth)")
    s.add_argument("action", choices=["validate", "render", "template"]); s.add_argument("file", nargs="?")
    s.add_argument("--index", action="append"); s.add_argument("--allow-stale", action="store_true")
    s.add_argument("--run", action="store_true", help="execute lean_file evidence with the Lab Lean runner"); s.set_defaults(f=cmd_trace)
    s = sp.add_parser("existing", add_help=False, help="what already exists under another name, in adopted or research "
                      "Lean (read-only): name DECL · file PATH.lean · family ID · residuals · coverage; runs "
                      "CascadeMemory/consolidation/existing.py of this checkout (`existing -h` is its own help)")
    s.add_argument("args", nargs=argparse.REMAINDER); s.set_defaults(f=cmd_existing)
    s = sp.add_parser("capabilities", help="the capability index"); s.set_defaults(f=cmd_capabilities)
    s = sp.add_parser("selftest", help="run the Lab tests (--lean: also Lean-backed tests; NAME...: only those instruments)")
    s.add_argument("--lean", action="store_true"); s.add_argument("names", nargs="*", metavar="NAME")
    s.add_argument("--receipt", nargs="?", const="default", metavar="PATH",
                   help="write a receipt (needs --lean); default CascadeLab/receipts/<build>/…; '-' prints it")
    s.set_defaults(f=cmd_selftest)
    s = sp.add_parser("freshness", help="execution compatibility per instrument from receipts (current, unchecked, incompatible, historical)")
    s.add_argument("names", nargs="*", metavar="NAME"); s.add_argument("--receipts", action="append", metavar="DIR_OR_FILE")
    s.add_argument("--brief", action="store_true"); s.set_defaults(f=cmd_freshness)
    a = ap.parse_args(argv)
    from . import foundation
    foundation.select(a.foundation)
    try:
        foundation.current()
    except foundation.FoundationUnavailable as e:
        print(json.dumps({"status": "unknown_foundation", "why": str(e)}), file=sys.stderr)
        return 2
    if a.cmd not in NO_SCRATCH:
        from . import env
        if env.in_server_job():                  # 1.3.0: a fresh server workspace gets its scratch source automatically
            r = env.ensure_scratch()
            if r is not None:
                print(json.dumps({"scratch_source": r}), file=sys.stderr)
    rc = a.f(a)
    return rc or 0


# Commands that never read the foundation's scratch source (no extraction is done for them).
NO_SCRATCH = {"bank", "capabilities", "gen", "history", "observability", "legacy-convert", "verify-lab", "setup", "up", "freshness",
              "existing"}


if __name__ == "__main__":
    sys.exit(main())
