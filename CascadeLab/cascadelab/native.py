"""Run N's native CLI (`cascade`, polar and which JSON only) and classify every reply line.

What N's CLI covers (N `LEAN/Main.lean`, `Cascade/Json.lean`): polar and `which` questions;
`--strict` (no reference fallback) and `--reference` (diagnostic evaluator) — exclusive;
`"allowance": n` (state allowance; in --reference the evaluator's budget); unknown fields are errors.
Everything else (requests, stand-ins, organizations, presentations, joint, relational, supplied,
tree) is asked through Lean (`cascadelab.lean`).

Reply classes per query line (raw line always kept):
  answer          setting polar/which answered: verdict or status list, and the route label
  refusal         Out.refused: `invalid` (one decline) or `allDeclined` (every route and reason)
  parser_boundary the JSON adapter rejected the query (message kept verbatim)
  reference       --reference outcome: verdict / exhausted / unsupported, with instrumentation
Per run: exec_class (ok/nonzero_exit/timeout/env_error). N's driver throws on a bad *file* (JSON
error, unknown field, bad input) and stops: later files are not processed — recorded as
`fatal_file_error` with stderr, never as an answer.
"""
import json
from pathlib import Path

from .env import cascade_exe, n_lean_dir
from .run import run

MODES = ("default", "strict", "reference")


def ask_files(files, mode="default", timeout=600):
    if mode not in MODES:
        raise ValueError(mode)
    exe = cascade_exe()
    cmd = [str(exe)] + ([f"--{mode}"] if mode != "default" else []) + [str(Path(f).resolve()) for f in files]
    res = run(cmd, cwd=n_lean_dir(), timeout=timeout)
    res["mode"] = mode
    res["replies"] = parse_lines(res["stdout"])
    res["fatal_file_error"] = (res["stderr"].strip() or None) if res["exec_class"] != "ok" else None
    res["file_status"] = file_status(files, res)
    return res


def file_status(files, res):
    """Per input file: processed | fatal (N's driver stopped here) | unprocessed (after a fatal file).
    N processes files in order and stops at the first file it cannot read or parse."""
    # Files are passed to N as resolved absolute paths (ask_files), and N echoes exactly that path in each reply
    # and as the prefix of its fatal message ("uncaught exception: <path>: ..."): match on the full path only.
    seen = {r.get("file") for r in res["replies"]}
    msg = (res.get("stderr") or "").strip()
    fatal = None
    if res["exec_class"] == "nonzero_exit":
        for f in files:
            p = str(Path(f).resolve())
            if msg.startswith(f"uncaught exception: {p}: "):
                fatal = p
    out, stopped = [], False
    for f in files:
        p = str(Path(f).resolve())
        if stopped:
            out.append({"file": p, "status": "unprocessed"})
        elif p == fatal:
            out.append({"file": p, "status": "fatal"})
            stopped = True
        elif p in seen:
            out.append({"file": p, "status": "processed"})
        elif res["exec_class"] == "ok" or fatal is not None:
            out.append({"file": p, "status": "processed (no queries)"})
        else:
            out.append({"file": p, "status": f"unknown ({res['exec_class']}; N's message names no input file)"})
    return out


def classify(obj):
    if "parserBoundary" in obj:
        return {"class": "parser_boundary", "message": obj["parserBoundary"]}
    if obj.get("mode") == "reference":
        r = obj["result"]
        return {"class": "reference", "outcome": r.get("outcome"), "result": r}
    if "answer" in obj:
        return {"class": "answer", "setting": obj.get("setting"), "answer": obj["answer"], "route": obj.get("route")}
    if "refusal" in obj:
        rf = obj["refusal"]
        return {"class": "refusal", "setting": obj.get("setting"), "kind": rf.get("refused"),
                "decline": rf.get("decline"), "tried": rf.get("tried")}
    if obj.get("setting") == "other":
        return {"class": "unsupported_setting"}
    return {"class": "unrecognized"}


def parse_lines(stdout):
    out = []
    for line in stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            out.append({"class": "unparsed_line", "raw": line})
            continue
        c = classify(obj)
        c["file"] = obj.get("file")
        c["name"] = obj.get("name")
        c["raw"] = obj
        out.append(c)
    return out


def verdict_view(reply):
    """A comparable view of a polar answer field (a full projection, logged as such by callers)."""
    a = reply.get("answer")
    if reply.get("class") == "reference":
        a = reply["result"]
    if not isinstance(a, dict):
        return None
    o = a.get("outcome")
    if o == "determined":
        return {"outcome": o, "possible": [a["answer"]]}
    if o == "underdetermined":
        return {"outcome": o, "possible": sorted(a["possible"])}
    if o == "noAdmissible":
        return {"outcome": o, "possible": []}
    return {"outcome": o}
