#!/usr/bin/env python3
"""Per-kernel native check of one Cascade export: each kernel `lake check --paranoid` bundles, run alone.

`lake check --paranoid` runs its kernels in one fixed sequence (Lean paranoid, lean4lean, nanoda, con-leche,
con-ron, then Lean's own kernel) and stops reporting at the first that dies; it has no option to pick kernels.
On Cascade, nanoda needs more than ~33 GiB (13,266 MiB resident + 20,496 MiB swap when killed at the caps, 4 Dec),
so con-leche and con-ron, the formally verified kernels, never ran. This script runs each kernel on the SAME export,
in its own systemd unit with its own memory cap, so one kernel's death can't hide another's verdict.

The commands are Lake's own (Lake/CLI/Check.lean, `bundledKernels` and `runExternalKernel`, identical in Lean 4.35.0
and 4.36.0): the export path is the last argument, except nanoda, which takes a JSON config naming it;
LEAN_ABORT_ON_PANIC=1; accepted means exit 0. `lake check --from-export` is the Lean-sanctioned path for Lean's
own kernel and the axiom audit (no axiom beyond propext, Classical.choice, Quot.sound).

  native_check.py plan [--include-nanoda]                 the kernels to run, in order, as JSON
  native_check.py export PROJECT_DIR OUT_DIR             build + export the default targets (as `lake check` does)
  native_check.py run KERNEL BIN_DIR EXPORT OUT_DIR [--project DIR] [--memory-max 13G] [--swap-max 20G]
                      [--runtime-max-s 18000] [--no-systemd] [--export-sha256 HEX]
                      [--unit-user NAME] [--unit-property K=V]... [--setenv K=V]... [--jobs N (con-leche, con-ron)]
                                                          one kernel, in its own unit; writes OUT_DIR/KERNEL.json
  native_check.py skip KERNEL OUT_DIR REASON              record a kernel that was not run (never "accepted")
  native_check.py report OUT_DIR                          RESULT.json, title and conclusion from the per-kernel files

Evidence for the Owner's adoption decision, never an adoption. Absent nanoda is one fewer independent check, not a
failure.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]          # Lake.Check.standardAxioms
NANODA_NEEDS = "needs >33 GiB (4 Dec: killed at 13,266 MiB resident + 20,496 MiB swap, the caps)"
# Verified kernels first, then the other independent ones; nanoda last and optional. `lean` is `lake check
# --from-export`: Lean's own kernel plus Lake's axiom audit.
ORDER = ["lean", "con-leche", "con-ron", "lean-paranoid", "lean4lean", "nanoda"]
SHORT = {"lean": "lean", "con-leche": "con-leche", "con-ron": "con-ron", "lean-paranoid": "paranoid",
         "lean4lean": "lean4lean", "nanoda": "nanoda"}
LAKE_NAME = {"lean-paranoid": "Lean paranoid", "lean4lean": "lean4lean", "nanoda": "nanoda",
             "con-leche": "con-leche", "con-ron": "con-ron", "lean": "Lean default"}


def plan(include_nanoda=False):
    return [{"kernel": k, "run": k != "nanoda" or include_nanoda,
             **({} if k != "nanoda" or include_nanoda else {"skip_reason": "not requested: " + NANODA_NEEDS})}
            for k in ORDER]


def command(kernel, bin_dir, export, config=None, jobs=None):
    """Lake's command for the kernel. `jobs` adds --jobs=N for con-leche and con-ron only: their worker count changes
    memory (each worker's stack; con-ron on Cascade 1.0.1 peaked at 12.7 GB RSS with 4) but, by their own --help,
    never the verdict or the declaration a rejection names."""
    b = Path(bin_dir)
    if jobs and kernel in ("con-leche", "con-ron"):
        return [str(b / kernel), f"--jobs={int(jobs)}", str(export)]
    return {"lean": [str(b / "lake"), "check", "--from-export", str(export)],
            "lean-paranoid": [str(b / "leanchecker-paranoid"), "--silent", "--from-export", str(export)],
            "lean4lean": [str(b / "lean4lean"), "--import", str(export)],
            "nanoda": [str(b / "nanoda_bin"), str(config)],
            "con-leche": [str(b / "con-leche"), str(export)],
            "con-ron": [str(b / "con-ron"), str(export)]}[kernel]


def nanoda_config(export, path):
    # As Lake writes it for every external kernel (runExternalKernel), with Lake's standard axioms.
    Path(path).write_text(json.dumps({"use_stdin": False, "export_file_path": str(export),
                                      "permitted_axioms": STANDARD_AXIOMS, "unpermitted_axiom_hard_error": False,
                                      "num_threads": 4, "nat_extension": True, "string_extension": True}))


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def mib(s):
    """systemd's sizes ('1.2G', '512.0M', '0B', '7K') in MiB."""
    m = re.fullmatch(r"([\d.]+)\s*([BKMGT]?)i?B?", s.strip())
    if not m:
        return None
    return round(float(m[1]) * {"B": 1 / 2**20, "": 1 / 2**20, "K": 1 / 1024, "M": 1, "G": 1024, "T": 2**20}[m[2]], 1)


def parse_systemd(text):
    """What `systemd-run --wait` prints when the unit ends: result, exit or signal, runtime, memory and swap peaks."""
    r = {}
    for line in text.splitlines():
        line = line.strip()
        if m := re.match(r"Finished with result: (\S+)", line):
            r["result"] = m[1]
        elif m := re.match(r"Main processes terminated with: code=(\w+)/status=(\S+)", line):
            r["code"], r["status"] = m[1], m[2]
        elif m := re.match(r"Service runtime: (.+)", line):
            r["runtime"] = m[1]
        elif m := re.match(r"Memory peak: (\S+)", line):
            r["memory_peak_mib"] = mib(m[1])
        elif m := re.match(r"Memory swap peak: (\S+)", line):
            r["swap_peak_mib"] = mib(m[1])
    return r


def parse_time(text):
    m = re.search(r"Maximum resident set size \(kbytes\): (\d+)", text)
    e = re.search(r"Exit status: (\d+)", text)
    return {"max_rss_mib": round(int(m[1]) / 1024) if m else None, "time_exit": int(e[1]) if e else None}


def classify(kernel, unit, exit_code):
    """status and verdict line. A kernel is 'accepted' only on exit 0 from a unit that finished with success."""
    name = LAKE_NAME[kernel]
    res = unit.get("result")
    if res == "oom-kill" or (unit.get("code") == "killed" and unit.get("status") in ("KILL", "9") and res != "timeout"):
        return "oom-killed", f"{name} kernel was killed (out of memory): no verdict"
    if res == "timeout":
        return "timeout", f"{name} kernel ran out of time: no verdict"
    if exit_code == 0 and res in (None, "success"):
        return "accepted", f"{name} kernel accepts the solution"
    if unit.get("code") == "killed":
        return "error", f"{name} kernel was killed by signal {unit.get('status')}: no verdict"
    if exit_code is None:
        return "error", f"{name} kernel: no exit status recorded: no verdict"
    return "rejected", f"{name} kernel rejected the solution (exit {exit_code})"


def run(kernel, bin_dir, export, out_dir, project=None, memory_max="13G", swap_max="20G", runtime_max_s=18000,
        use_systemd=True, unit_user=None, unit_properties=(), env_extra=(), jobs=None):
    out = Path(out_dir); out.mkdir(parents=True, exist_ok=True)
    log, timef = out / f"{kernel}.log", out / f"{kernel}.time"
    for f in (log, timef):
        f.unlink(missing_ok=True)
    cwd = Path(project) if kernel == "lean" else Path(tempfile.mkdtemp(prefix=f"nc-{kernel}-", dir=out))
    if unit_user:
        shutil.chown(cwd, unit_user, unit_user) if kernel != "lean" else None
    config = None
    if kernel == "nanoda":
        config = cwd / "nanoda.json"; nanoda_config(export, config)
    cmd = command(kernel, bin_dir, export, config, jobs)
    env_path = f"{bin_dir}:{os.environ.get('PATH', '/usr/bin:/bin')}"
    inner = ["/usr/bin/time", "-v", "-o", str(timef), *cmd] if Path("/usr/bin/time").exists() else cmd
    t0 = time.monotonic(); started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    if use_systemd:
        who = [f"--uid={unit_user}", f"--gid={unit_user}"] if unit_user else [f"--uid={os.getuid()}", f"--gid={os.getgid()}"]
        props = [x for kv in unit_properties for x in ("-p", kv)]
        envs = [f"--setenv={kv}" for kv in env_extra]
        argv = [*([] if os.getuid() == 0 else ["sudo", "-n"]), "systemd-run", "--wait", "--collect", "--no-ask-password",
                *who, f"--working-directory={cwd}", *props, *envs,
                "-p", f"MemoryMax={memory_max}", "-p", f"MemorySwapMax={swap_max}", "-p", "OOMPolicy=kill",
                "-p", f"RuntimeMaxSec={runtime_max_s}", "-p", f"StandardOutput=append:{log}",
                "-p", f"StandardError=append:{log}",
                f"--setenv=PATH={env_path}", f"--setenv=HOME={os.environ.get('HOME', '/tmp')}",
                "--setenv=LEAN_ABORT_ON_PANIC=1", *inner]
        p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        unit = parse_systemd(p.stdout)
        unit["systemd_run_output"] = p.stdout.strip().splitlines()[-12:]
        exit_code = int(unit["status"]) if unit.get("code") == "exited" and unit.get("status", "").isdigit() else None
    else:                                    # tests, and hosts without systemd: no caps, no peaks
        with open(log, "a") as lf:
            p = subprocess.run(inner, cwd=cwd, stdout=lf, stderr=subprocess.STDOUT,
                               env={**os.environ, "PATH": env_path, "LEAN_ABORT_ON_PANIC": "1"})
        unit, exit_code = {"result": "success" if p.returncode == 0 else "exit-code"}, p.returncode
    wall = round(time.monotonic() - t0, 1)
    tm = parse_time(timef.read_text(errors="replace")) if timef.exists() else {"max_rss_mib": None}
    status, verdict = classify(kernel, unit, exit_code)
    tail = log.read_text(errors="replace").splitlines()[-30:] if log.exists() else []
    rec = {"kernel": kernel, "status": status, "verdict_line": verdict, "exit": exit_code, "wall_s": wall,
           "started": started, "command": [Path(cmd[0]).name, *cmd[1:]], "memory_max": memory_max,
           "swap_max": swap_max, "memory_peak_mib": unit.get("memory_peak_mib"),
           "memory_peak_note": "systemd's unit peak; on GitHub-hosted runners it reads near zero (unreliable there): use max_rss_mib",
           "swap_peak_mib": unit.get("swap_peak_mib"), "max_rss_mib": tm.get("max_rss_mib"),
           "unit": {k: v for k, v in unit.items() if k != "systemd_run_output"},
           "systemd_run_output": unit.get("systemd_run_output", []), "output_tail": tail}
    if kernel == "lean":
        rec["axioms_line"] = next((l for l in tail if "axiom" in l.lower()), None)
    (out / f"{kernel}.json").write_text(json.dumps(rec, indent=1) + "\n")
    print(verdict)
    return rec


def skip(kernel, out_dir, reason):
    out = Path(out_dir); out.mkdir(parents=True, exist_ok=True)
    rec = {"kernel": kernel, "status": "skipped", "verdict_line": f"{LAKE_NAME[kernel]} kernel skipped: {reason}",
           "exit": None, "skip_reason": reason}
    (out / f"{kernel}.json").write_text(json.dumps(rec, indent=1) + "\n")
    return rec


def export(project, out_dir):
    """Build and export the project's default targets exactly as `lake check` does: Lake's LAKE_CHECK_EXPORT half
    resolves the default targets, builds them and writes the bundled leanexport's NDJSON to stdout. Run it only on a
    trusted checkout in a disposable or sandboxed environment: unlike `lake check`, nothing here adds bwrap."""
    out = Path(out_dir); out.mkdir(parents=True, exist_ok=True)
    exp, err = out / "export.ndjson", out / "export.err"
    t0 = time.monotonic()
    with open(exp, "wb") as fo, open(err, "wb") as fe:
        rc = subprocess.run(["lake", "check"], cwd=project, stdout=fo, stderr=fe,
                            env={**os.environ, "LEAN_ABORT_ON_PANIC": "1", "LAKE_CHECK_EXPORT": "1"}).returncode
    wall = round(time.monotonic() - t0, 1)
    first = exp.open(errors="replace").readline() if exp.exists() else ""
    meta = None
    try:
        meta = json.loads(first).get("meta")
    except ValueError:
        pass
    rec = {"exit": rc, "wall_s": wall, "bytes": exp.stat().st_size, "sha256": sha256(exp) if rc == 0 else None,
           "exporter": meta, "stderr_tail": err.read_text(errors="replace").splitlines()[-15:]}
    ok = rc == 0 and meta is not None and rec["bytes"] > 0
    rec["ok"] = ok
    (out / "export.json").write_text(json.dumps(rec, indent=1) + "\n")
    print(json.dumps({k: rec[k] for k in ("ok", "exit", "bytes", "sha256", "wall_s")}))
    return rec


MARK = {"accepted": "✓", "rejected": "✗", "oom-killed": "killed (OOM)", "timeout": "timed out", "error": "error",
        "skipped": "skipped"}


def title(kernels):
    parts = []
    for k in ORDER:
        r = kernels.get(k)
        if r is None:
            parts.append(f"{SHORT[k]} missing")
        elif r["status"] == "skipped" and k == "nanoda":
            parts.append("nanoda skipped (needs >33 GiB)")
        else:
            parts.append(f"{SHORT[k]} {MARK[r['status']]}")
    return " ".join(parts)


def conclusion(kernels):
    """failure if any kernel rejected; success if every kernel that ran accepted and none is missing or unfinished
    (a skipped nanoda doesn't count against it); otherwise neutral: incomplete evidence, not a verdict."""
    st = [kernels[k]["status"] if k in kernels else "missing" for k in ORDER]
    if "rejected" in st:
        return "failure"
    if all(s == "accepted" or (s == "skipped" and k == "nanoda") for k, s in zip(ORDER, st)):
        return "success"
    return "neutral"


def report(out_dir, meta=None):
    out = Path(out_dir)
    kernels = {}
    for k in ORDER:
        f = out / f"{k}.json"
        if f.exists():
            kernels[k] = json.loads(f.read_text())
    exp = json.loads((out / "export.json").read_text()) if (out / "export.json").exists() else None
    digests = {k: r.get("export_sha256") for k, r in kernels.items() if r.get("export_sha256")}
    res = {**(meta or {}), "export": exp, "kernels": [kernels.get(k, {"kernel": k, "status": "missing"}) for k in ORDER],
           "title": title(kernels), "conclusion": conclusion(kernels),
           "same_export_everywhere": (len(set(digests.values())) <= 1 and (not exp or not digests
                                      or set(digests.values()) == {exp.get("sha256")})),
           "note": "Per-kernel evidence for the Owner's adoption decision, never an adoption. A skipped nanoda is one "
                   "fewer independent check, not a failure; a kernel is accepted only with its verdict line."}
    if not res["same_export_everywhere"]:
        res["conclusion"] = "failure"; res["title"] = "EXPORT DIGESTS DIFFER — " + res["title"]
    (out / "RESULT.json").write_text(json.dumps(res, indent=1) + "\n")
    return res


def table(res):
    rows = ["| kernel | status | wall | max RSS | unit peak | unit swap peak | verdict |", "|---|---|---|---|---|---|---|"]
    for r in res["kernels"]:
        f = lambda v, u="": "" if v is None else f"{v}{u}"
        rows.append(f"| {r['kernel']} | {r['status']} | {f(r.get('wall_s'), ' s')} | {f(r.get('max_rss_mib'), ' MiB')}"
                    f" | {f(r.get('memory_peak_mib'), ' MiB')} | {f(r.get('swap_peak_mib'), ' MiB')} | {r.get('verdict_line', '')} |")
    return "\n".join(rows)


def main(a):
    if not a or a[0] in ("-h", "--help"):
        print(__doc__); return 0
    cmd, rest = a[0], a[1:]
    opt = lambda name, default=None: (rest[rest.index(name) + 1] if name in rest else default)
    flag = lambda name: name in rest
    if cmd == "plan":
        print(json.dumps(plan(flag("--include-nanoda")))); return 0
    if cmd == "export":
        return 0 if export(rest[0], rest[1])["ok"] else 1
    if cmd == "run":
        kernel, bin_dir, exp, out = rest[:4]
        want = opt("--export-sha256")
        got = sha256(exp)
        if want and got != want:                   # every kernel must check the one export the report names
            print(f"export digest {got} is not the expected {want}: refusing", file=sys.stderr); return 3
        multi = lambda name: [rest[i + 1] for i, x in enumerate(rest) if x == name and i + 1 < len(rest)]
        rec = run(kernel, bin_dir, exp, out, project=opt("--project"), memory_max=opt("--memory-max", "13G"),
                  swap_max=opt("--swap-max", "20G"), runtime_max_s=int(opt("--runtime-max-s", "18000")),
                  use_systemd=not flag("--no-systemd"), unit_user=opt("--unit-user"),
                  unit_properties=multi("--unit-property"), env_extra=multi("--setenv"), jobs=opt("--jobs"))
        rec["export_sha256"] = got
        Path(out, f"{kernel}.json").write_text(json.dumps(rec, indent=1) + "\n")
        return 0                                   # the verdict is in the record; the report decides the conclusion
    if cmd == "skip":
        skip(rest[0], rest[1], " ".join(rest[2:])); return 0
    if cmd == "report":
        meta = json.loads(opt("--meta", "{}"))
        res = report(rest[0], meta)
        print(res["title"]); print(); print(table(res))
        return 0
    print(__doc__); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
