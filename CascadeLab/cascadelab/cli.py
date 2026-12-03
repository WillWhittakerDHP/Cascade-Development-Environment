"""`cascadelab` — one discoverable entry point.  `cascadelab capabilities` lists every instrument."""
import argparse
import json
import os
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
    """One command from a fresh directory to a ready Lab: extract+verify N, provision Lean/Mathlib/N through
    CascadeRuntime (local bundle first; network only with --network), then report status.  Exit 0 = ready."""
    import subprocess
    from . import env
    rep = {"lab": LAB_ID, "steps": []}
    s = env.setup(build=False)
    rep["steps"].append({"setup": {"archive_ok": s["archive"]["ok"], "n_verified": s.get("verify_before_build", {}).get("ok"),
                                   "n_root": str(env.n_root())}})
    if not s["archive"]["ok"] or not s.get("verify_before_build", {}).get("ok"):
        rep["status"] = "N archive or scratch copy failed verification"
        _p(rep); return 1
    ready = env.lean_bin_dir() and env.cascade_exe().exists()
    kit = _runtime_kit(a.runtime_kit)
    if kit:
        cmd = [str(kit / "bin" / "cascade-runtime")] + sum((["--bundle", b] for b in a.bundle or []), []) + \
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


REMOTE_ACTIONS = ("draw", "retrieve", "draws", "packet", "remote-record", "remote-close", "desk-status", "desk-check")


def cmd_bank_remote(a):
    """Remote draws through the Case Bank Desk.  Exit 0 delivered/recorded/closed · 3 refused or service error ·
    4 bad input · 5 still pending (retrieve later; retrieval never draws again)."""
    from .bank import remote as R
    env = os.environ.get
    try:
        participant = a.participant or env("CASCADE_PARTICIPANT")
        bank = a.bank or env("CASCADE_BANK", "real")
        act = a.action
        if act == "desk-status":
            _p(R.status()); return 0
        if act == "draws":
            _p(R.listing(a.participant)); return 0
        if act == "retrieve":
            if not a.wd:
                raise SystemExit("bank retrieve REQUEST_ID")
            r = R.retrieve(a.wd, a.out)
        else:
            if not participant:
                raise SystemExit("name yourself: --participant ID (or CASCADE_PARTICIPANT)")
            qs = None
            if a.questions:
                qs = json.loads(Path(a.questions).read_text())["questions"]
            if a.ask:
                qs = (qs or []) + a.ask
            if act == "desk-check":
                req = R.build("check", bank=bank, participant=participant, request_id=a.request_id,
                              families=a.families, label=a.label)
            elif act == "draw":
                inv = a.investigation or env("CASCADE_INVESTIGATION")
                if not inv or not a.question:
                    raise SystemExit("bank draw needs --investigation (or CASCADE_INVESTIGATION) and --question "
                                     "(a neutral research question or provisional claim, written before opening)")
                req = R.build("draw", bank=bank, participant=participant, request_id=a.request_id,
                              investigation=inv, question=a.question, role=a.role or env("CASCADE_ROLE", "investigator"),
                              families=a.families, label=a.label, draw_kind=a.draw_kind, scope=a.scope,
                              counterexample_criterion=a.criterion, repair_of=a.repair_of, questions=qs)
            else:
                if not a.wd:
                    raise SystemExit(f"bank {act} REQUEST_ID_OF_THE_DRAW")
                if act == "packet":
                    req = R.build("packet", bank=bank, participant=participant, request_id=a.request_id, of=a.wd,
                                  questions=qs)
                elif act == "remote-record":
                    if not (a.kind and a.file):
                        raise SystemExit("remote-record needs --kind and --file")
                    f = Path(a.file)
                    req = R.build("record", bank=bank, participant=participant, request_id=a.request_id, of=a.wd,
                                  kind=a.kind, content=f.read_text(), filename=R._slug(f.name), note=a.note)
                else:
                    if not a.outcome:
                        raise SystemExit("remote-close needs --outcome completed|failed|withdrawn")
                    req = R.build("close", bank=bank, participant=participant, request_id=a.request_id, of=a.wd,
                                  outcome=a.outcome)
            r = R.run(req, 0 if a.no_wait else a.timeout, a.out)
        if a.show and r.get("packet_path"):
            print(Path(r["packet_path"]).read_text())
        _p(R.summary(r) if r.get("status") not in ("pending", "unknown") else r)
        return {"pending": 5, "unknown": 4, "refused": 3, "error": 3}.get(r.get("status"), 0)
    except SystemExit as e:
        print(json.dumps({"status": "refused_or_failed", "why": str(e)}), file=sys.stderr)
        return 3
    except (FileNotFoundError, json.JSONDecodeError, KeyError) as e:
        print(json.dumps({"status": "input_error", "why": f"{type(e).__name__}: {e}"}), file=sys.stderr)
        return 4


def cmd_bank(a):
    """Exit 0 ok · 1 status/validation not ok · 3 refused (sampler HOLD, broken chain, identity, conflict) · 4 bad input."""
    from .bank import workflow as w, portable as P
    need = {"import-history": False, "prereg": True, "select": True, "open-batch": True, "close-batch": True,
            "export": True, "restore": True, "validate-snapshot": False, "branch": True, "reconcile": True,
            "reader-packet": True, "record": True, "history-from-collection": True, "history-evidence": True}
    if a.action in REMOTE_ACTIONS:
        return cmd_bank_remote(a)
    try:
        if a.wd is None:
            raise SystemExit(f"bank {a.action} needs a working directory or snapshot (see `bank --help`)")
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
            _p(P.restore(a.wd, a.arg, a.archive, a.trust, None, a.protected)); return 0
        if act == "branch":                      # bank branch SNAPSHOT NEWWD --branch NAME
            if not a.branch:
                raise SystemExit("bank branch needs --branch NAME")
            _p(P.restore(a.wd, a.arg, a.archive, a.trust, a.branch, a.protected)); return 0
        if act == "validate-snapshot":           # bank validate-snapshot SNAPSHOT [--trust HEAD]
            r = P.validate_snapshot(a.wd, a.archive, a.trust); _p(r); return 0 if r["ok"] else 1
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
            if a.assembly and a.assembly != "N":
                _p(build.build_assembly(a.assembly, a.status, a.source_root, a.modules.split(","), a.roots.split(","),
                                        a.olean_dir, out=a.out, label=a.label, force=a.force))
            else:
                _p(build.build_n(a.n_root, a.out, force=a.force))
            return 0
        if a.action == "check":
            dirs = a.index or q.default_indexes()
            rs = [q.check(d, deep=a.deep) for d in dirs]
            _p({"indexes": rs} if rs else {"indexes": [], "why": "no index for the current N (run `dir build`)"})
            return 0 if rs and all(r["fresh"] for r in rs) else 3
        if a.action == "passage":
            r = q.passage(a.term, find_text=a.find)
            _p(r); return 4 if r.get("status") == "not found" else 0
        if a.action == "assemblies":
            _p(json.loads((build.directory_root() / "ASSEMBLIES.json").read_text())); return 0
        ixs = q.open_indexes(a.index, a.allow_stale)
        if not a.term:
            raise SystemExit("this action needs a TERM/NAME")
        if a.action == "find":
            r = q.find(a.term, ixs, a.kind, a.module, a.limit, tuple(a.fields.split(",")), a.include_aux)
            _p(r); return 0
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


def cmd_capabilities(a):
    from .registry import render
    print(render())


def cmd_selftest(a):
    import subprocess
    root = Path(__file__).resolve().parent.parent
    args = [sys.executable, "-I", str(root / "tests" / "run_tests.py")] + (["--lean"] if a.lean else [])
    return subprocess.call(args)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="cascadelab", description=f"{LAB_ID}: research instruments over exact Cascade N")
    ap.add_argument("--version", action="version", version=LAB_ID)
    sp = ap.add_subparsers(dest="cmd", required=True)
    s = sp.add_parser("status", help="toolchain, scratch N, Lab identity"); s.set_defaults(f=cmd_status)
    s = sp.add_parser("up", help="ONE COMMAND: extract+verify N, provision Lean/Mathlib/N via CascadeRuntime, report readiness")
    s.add_argument("--runtime-kit"); s.add_argument("--bundle", action="append"); s.add_argument("--network", action="store_true")
    s.add_argument("--minimal", action="store_true"); s.set_defaults(f=cmd_up)
    s = sp.add_parser("setup", help="extract exact N to scratch, verify; --build runs lake"); s.add_argument("--build", action="store_true"); s.set_defaults(f=cmd_setup)
    s = sp.add_parser("verify-n", help="byte-check scratch N against its manifest"); s.add_argument("--root"); s.set_defaults(f=cmd_verify_n)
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
    s = sp.add_parser("relational", help="relational family question: N (Lean) vs independent enumeration")
    s.add_argument("spec"); s.add_argument("--entry", default="askWith", choices=["askWith", "ask", "setting"])
    s.add_argument("--kernel", action="store_true", help="also kernel-check answer and semantic verdict")
    s.add_argument("--trace", action="store_true", help="also print validation and every route's own answer/decline")
    s.add_argument("--no-lean", action="store_true"); s.add_argument("--timeout", type=int, default=900); s.set_defaults(f=cmd_relational)
    s = sp.add_parser("lean", help="run a Lean client file against scratch N (axioms verified separately)"); s.add_argument("file"); s.add_argument("--timeout", type=int, default=900)
    s.add_argument("--no-verify-axioms", action="store_true", help="skip the separate axiom check (faster; axioms then UNVERIFIED)"); s.set_defaults(f=cmd_lean)
    s = sp.add_parser("history", help="update systems: word enumeration vs pair exploration vs descent")
    s.add_argument("--system"); s.add_argument("--seed", type=int, default=0); s.add_argument("--states", type=int, default=4)
    s.add_argument("--labels", type=int, default=2); s.add_argument("--keys", type=int, default=2); s.add_argument("--p-disabled", type=float, default=0.2)
    s.add_argument("--obs", default="trace,final_key,each_key"); s.add_argument("--max-len", type=int); s.set_defaults(f=cmd_history)
    s = sp.add_parser("bank", help="Gen 9 bank: working copy, portable ledger, branches, reader packets (original sampler)")
    s.add_argument("action", choices=["init", "init-synthetic", "selftest", "import-history", "prereg", "select", "open-batch",
                                      "close-batch", "status", "checkpoint", "export", "restore", "branch", "validate-snapshot",
                                      "reconcile", "reader-packet", "record", "rule", "history-from-collection",
                                      "history-evidence", "review-retirement", "migrate",
                                      "draw", "retrieve", "draws", "packet", "remote-record", "remote-close",
                                      "desk-status", "desk-check"],
                   help="remote (no working directory): draw · retrieve ID · draws · packet ID · remote-record ID · "
                        "remote-close ID · desk-status · desk-check — local: the rest")
    s.add_argument("wd", nargs="?", help="working directory (restore/branch/validate-snapshot: the SNAPSHOT file; "
                              "history-from-collection: the maintained collection; remote actions: the REQUEST ID)")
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
    r = s.add_argument_group("remote draws through the Case Bank Desk (see docs/REMOTE_BANK.md)")
    r.add_argument("--investigation", help="draw: investigation or commission (default CASCADE_INVESTIGATION)")
    r.add_argument("--question", help="draw: neutral research question or provisional claim, written before opening")
    r.add_argument("--role", choices=["lead", "investigator", "subagent", "critic", "reviewer", "reader", "coordinator", "other"],
                   help="draw: default CASCADE_ROLE or investigator")
    r.add_argument("--bank", choices=["real", "synthetic"], help="default CASCADE_BANK or real")
    r.add_argument("--ask", action="append", help="a neutral reader question (repeatable; default: the standard one)")
    r.add_argument("--draw-kind", choices=["evaluation", "discovery"],
                   help="evaluation (default) excludes every family with recorded exposure; discovery accepts exposure")
    r.add_argument("--scope"); r.add_argument("--criterion", help="draw: counterexample criterion, if any")
    r.add_argument("--repair-of", help="draw: the earlier request id this draw challenges a repair of")
    r.add_argument("--request-id", help="reuse to retry the same request safely (identical content only)")
    r.add_argument("--timeout", type=int, default=900, help="seconds to wait for delivery (default 900)")
    r.add_argument("--no-wait", action="store_true"); r.add_argument("--show", action="store_true",
                   help="also print the packet (original narratives) to stdout")
    s.set_defaults(f=cmd_bank)
    s = sp.add_parser("dir", help="source-bound directory of earlier mathematics: build|check|find|show|module|uses|used-by|cites|assemblies")
    s.add_argument("action", choices=["build", "check", "find", "show", "module", "uses", "used-by", "cites", "same-type",
                                      "passage", "assemblies"])
    s.add_argument("term", nargs="?"); s.add_argument("--index", action="append", help="index directory (repeatable; default: current N + registered later assemblies)")
    s.add_argument("--allow-stale", action="store_true", help="label hits STALE instead of refusing")
    s.add_argument("--limit", type=int, default=10); s.add_argument("--kind"); s.add_argument("--module")
    s.add_argument("--fields", default="name,doc,type"); s.add_argument("--source-lines", type=int, default=30)
    s.add_argument("--all-refs", action="store_true", help="uses: include Lean/Mathlib constants")
    s.add_argument("--include-aux", action="store_true", help="find/module: also generated auxiliaries (.eq_1, match_…)")
    s.add_argument("--find", help="passage: list line numbers containing this text")
    s.add_argument("--deep", action="store_true", help="check: regenerate N's index in a scratch dir and compare (≈2 min)")
    s.add_argument("--n-root"); s.add_argument("--out"); s.add_argument("--force", action="store_true")
    s.add_argument("--assembly", help="build: a LATER assembly id (default N)"); s.add_argument("--status", default="provisional", choices=["provisional", "canonical"])
    s.add_argument("--source-root"); s.add_argument("--modules"); s.add_argument("--roots"); s.add_argument("--olean-dir"); s.add_argument("--label")
    s.set_defaults(f=cmd_dir)
    s = sp.add_parser("trace", help="inheritance traces: validate|render|template (identity, not truth)")
    s.add_argument("action", choices=["validate", "render", "template"]); s.add_argument("file", nargs="?")
    s.add_argument("--index", action="append"); s.add_argument("--allow-stale", action="store_true")
    s.add_argument("--run", action="store_true", help="execute lean_file evidence with the Lab Lean runner"); s.set_defaults(f=cmd_trace)
    s = sp.add_parser("capabilities", help="the capability index"); s.set_defaults(f=cmd_capabilities)
    s = sp.add_parser("selftest", help="run the Lab tests (--lean: also Lean-backed tests)"); s.add_argument("--lean", action="store_true"); s.set_defaults(f=cmd_selftest)
    a = ap.parse_args(argv)
    rc = a.f(a)
    return rc or 0


if __name__ == "__main__":
    sys.exit(main())
