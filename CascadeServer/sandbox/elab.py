#!/usr/bin/env python3
"""Research elaboration inside a workspace sandbox (runs as the workspace user, no network).

    elab.py check   FILE...          fresh elaboration + admission audit of each entry point (and its local imports)
    elab.py build   FILE...          check, plus every workspace module that imports them (connected development)
    elab.py snippet                  elaborate Lean read from stdin as a scratch module (imports allowed)
    elab.py controls                 the research runner's compiler controls against this foundation
    elab.py inspect                  run Lean read from stdin once (no admission audit): inspection probes and #eval;
                                     returns its diagnostics and any CASCADE_INSPECT:{json} payloads
    elab.py env                      foundation identity as seen from inside the sandbox

Elaboration semantics are the research runner's own (scripts/research-lean.py: compile_target, admission_audit,
compiler_control), loaded from the copy deployed with the server, so a server check means what a CI research
check means: fresh elaboration of exactly the listed modules against a cached foundation build.
"""
import hashlib, importlib.util, json, os, sys, tempfile, time
from pathlib import Path

WORK = Path(os.environ.get("CASCADE_WORK", "/work"))
FOUNDATION = Path(os.environ.get("CASCADE_FOUNDATION", "/lab/foundation"))
STATE = Path(os.environ.get("HOME", "/home/lab")) / ".cascade"
spec = importlib.util.spec_from_file_location("research_lean", Path(__file__).with_name("research_lean.py"))
rl = importlib.util.module_from_spec(spec); spec.loader.exec_module(rl)


def lean_env():
    STATE.mkdir(parents=True, exist_ok=True)
    key = STATE / f"lean_path-{os.environ.get('CASCADE_BUILD_ID', 'unknown')}.txt"
    if not key.exists():
        p = rl.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=FOUNDATION, env=dict(os.environ))
        key.write_text(os.pathsep.join(str((FOUNDATION / x).resolve()) if not Path(x).is_absolute() else x
                                       for x in p.stdout.strip().split(os.pathsep) if x))
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    env["LEAN_PATH"] = key.read_text()
    return env


def available():
    out = set()
    for top in ("COMMISSIONS", "RESEARCH"):
        for d, dirs, names in os.walk(WORK / top):
            dirs[:] = [x for x in dirs if not x.startswith(".") and x != ".lake"]
            for n in names:
                if n.endswith(".lean"):
                    out.add((Path(d) / n).relative_to(WORK).as_posix())
    return out


def norm(paths):
    res = []
    for p in paths:
        rel = Path(p.removeprefix("/work/")).as_posix()
        if rel.startswith("/") or ".." in Path(rel).parts or not rel.endswith(".lean") or not (WORK / rel).is_file():
            raise rl.Refused(f"not a workspace .lean file: {p}")
        res.append(rel)
    return res


def elaborate(targets, files):
    env, logs = lean_env(), Path(tempfile.mkdtemp(prefix="elab-logs-", dir="/tmp"))
    report = {"ok": True, "foundation_build": os.environ.get("CASCADE_BUILD_ID"),
              "verification": "fresh elaboration of the listed entry points and their local imports; the foundation "
                              "and Mathlib are a cached build (not re-checked here)", "targets": targets, "modules": []}
    for t in targets:
        rows = []
        t0 = time.time()
        try:
            if Path(t).stem.endswith("_INVERTED"):      # liveness control: must fail at its inverted #guard
                rows.append(rl.inverted_control(WORK, t, files, FOUNDATION, env, logs))
            else:
                rl.compile_target(WORK, t, files, FOUNDATION, env, logs, rows)
        except rl.Refused as e:
            report["ok"] = False
            rows.append({"entry_point": t, "refused": str(e)[-4000:]})
        for r in rows:
            r.pop("log", None)
        report["modules"].append({"entry_point": t, "secs": round(time.time() - t0, 1), "rows": rows})
    return report


def main(argv):
    cmd, args = (argv[0] if argv else "env"), argv[1:]
    try:
        if cmd == "env":
            out = {"ok": True, "build_id": os.environ.get("CASCADE_BUILD_ID"), "foundation": str(FOUNDATION),
                   "lean": rl.run(["lean", "--version"], cwd=FOUNDATION, env=dict(os.environ)).stdout.strip()}
        elif cmd in ("check", "build"):
            files = available()
            targets = norm(args)
            if cmd == "build":
                graph = rl.graph(WORK, files, lambda p: (WORK / p).read_text())
                targets = sorted(rl.affected([graph], set(targets)))
            out = elaborate(targets, files | set(targets))
        elif cmd == "snippet":
            code = sys.stdin.read()
            if len(code) > 200_000:
                raise rl.Refused("snippet too large")
            d = Path(tempfile.mkdtemp(prefix="snippet-", dir="/tmp"))
            name = "Snippet" + hashlib.sha256(code.encode()).hexdigest()[:10] + ".lean"
            (d / name).write_text(code)
            env, logs = lean_env(), d / "logs"; logs.mkdir()
            rows = []
            try:
                rl.compile_target(d, name, {name}, FOUNDATION, env, logs, rows)
                ok = True
            except rl.Refused as e:
                ok = False; rows.append({"refused": str(e)[-4000:]})
            out = {"ok": ok, "verification": "scratch elaboration; nothing persisted", "rows": rows}
        elif cmd == "inspect":
            code = sys.stdin.read()
            if len(code) > 100_000:
                raise rl.Refused("probe too large")
            d = Path(tempfile.mkdtemp(prefix="inspect-", dir="/tmp"))
            f = d / "Probe.lean"
            f.write_text(code)
            t0 = time.time()
            p = rl.run(["lean", "--json", f], cwd=FOUNDATION, env=lean_env(), check=False)
            diags = rl.diagnostics(p.stdout + p.stderr)
            payloads = []
            for x in diags:
                data = str(x.get("data", ""))
                if data.startswith("CASCADE_INSPECT:"):
                    payloads.append(json.loads(data.split(":", 1)[1]))
            out = {"ok": p.returncode == 0 and not any(x["severity"] == "error" for x in diags),
                   "secs": round(time.time() - t0, 1), "payloads": payloads,
                   "diagnostics": [{"severity": x["severity"], "line": x.get("pos", {}).get("line"),
                                    "message": str(x.get("data", ""))[:4000]} for x in diags
                                   if not str(x.get("data", "")).startswith("CASCADE_INSPECT:")][:50]}
        elif cmd == "controls":
            logs = Path(tempfile.mkdtemp(prefix="controls-", dir="/tmp"))
            out = {"ok": True, "controls": rl.compiler_control(FOUNDATION, lean_env(), logs)}
        else:
            raise rl.Refused(f"unknown command {cmd}")
    except (rl.Refused, OSError, ValueError) as e:
        out = {"ok": False, "error": str(e)[-4000:]}
    print(json.dumps(out, default=str))
    return 0 if out.get("ok") else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
