"""Run a Lean client file against the scratch build of N (`lake env lean FILE`), outside N.

The file lives in the Lab work directory, never inside N.  Output lines `LAB {json}` are parsed;
everything else (warnings, `#print axioms`, errors) is preserved raw.  Execution classes are kept
apart from answers: elaboration error (exit≠0), timeout, missing toolchain/build (env_error).
"""
import json
import re
from pathlib import Path

from ..env import lean_bin_dir, n_lean_dir, sha256_file
from ..run import new_run_dir, preserve, run

# Lean prints `'NAME' depends on axioms: [...]`; NAME may itself contain `'` (e.g. `ext_S_S'`), so match greedily
# up to the fixed suffix, line by line (CL-02 T5-Lab investigator finding).
AXIOMS_RE = re.compile(r"^'(.+)' depends on axioms: \[([^\]]*)\]", re.M)
NO_AXIOMS_RE = re.compile(r"^'(.+)' does not depend on any axioms", re.M)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def axiom_status(axs):
    """kernel_checked: only standard axioms · compiled_evaluation: native_decide/ofReduceBool · uses_sorry: sorryAx · nonstandard."""
    if "sorryAx" in axs:
        return "uses_sorry"
    if any("native_decide" in a or "ofReduceBool" in a or "ofReduceNat" in a for a in axs):
        return "compiled_evaluation"
    return "kernel_checked" if set(axs) <= STANDARD_AXIOMS else "nonstandard_axioms"


def _qualified(n):
    return ".".join(f"«{c}»" for c in n.split("."))


def verify_axioms(path, timeout=900):
    """CL-03 (investigator finding: a file can PRINT a fake `'X' does not depend on any axioms` line).  Axioms are
    read from a SEPARATE, Lab-generated process: the file is compiled as a module, its declarations are listed from
    the compiled environment (Lab DeclTrace), and a Lab-written importer prints `#print axioms` for each between two
    random sentinels.  Nothing the file prints is used.  Returns per-declaration kind, direct references and axioms."""
    import secrets
    import subprocess
    import tempfile
    from ..directory import build as b
    from ..env import tool_env
    raw = Path(path).read_bytes()
    tag = __import__("hashlib").sha256(raw).hexdigest()[:12]
    mod = f"CascadeLabEvidence.E{tag}"
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        src = td / "src" / "CascadeLabEvidence" / f"E{tag}.lean"
        src.parent.mkdir(parents=True)
        src.write_bytes(raw)
        out = td / "olean" / "CascadeLabEvidence"
        out.mkdir(parents=True)
        lp = b.lean_path(n_lean_dir(), extra=[td / "olean"])
        e = tool_env(); e["LEAN_PATH"] = lp
        lean = str(lean_bin_dir() / "lean")
        c = subprocess.run([lean, "-o", str(out / f"E{tag}.olean"), "-R", str(td / "src"), str(src)], cwd=str(td / "src"),
                           capture_output=True, text=True, env=e, timeout=timeout)
        if c.returncode != 0:
            return {"verified": False, "why": "the file does not compile as a module", "exit": c.returncode,
                    "tail": (c.stdout + c.stderr)[-600:]}
        from ..nchecks import uses_sorry
        sorry_warning = uses_sorry(c.stdout + c.stderr)
        decls, _, _ = b.run_trace([mod], ["CascadeLabEvidence"], lp, td)
        names = sorted(n for n, d in decls.items() if d["kind"] in ("theorem", "def", "opaque", "axiom"))
        nonce = secrets.token_hex(16)
        w = td / "CheckAxioms.lean"
        w.write_text(f"import {mod}\n#eval IO.println \"BEGIN-{nonce}\"\n" +
                     "".join(f"#print axioms {_qualified(n)}\n" for n in names) + f"#eval IO.println \"END-{nonce}\"\n")
        r = subprocess.run([lean, str(w)], cwd=str(td), capture_output=True, text=True, env=e, timeout=timeout)
        txt = r.stdout
        if r.returncode != 0 or f"BEGIN-{nonce}" not in txt or f"END-{nonce}" not in txt:
            return {"verified": False, "why": "axiom check process failed", "tail": (r.stdout + r.stderr)[-600:]}
        body = txt.split(f"BEGIN-{nonce}", 1)[1].split(f"END-{nonce}", 1)[0]
        ax = {m.group(1): [a.strip() for a in m.group(2).split(",") if a.strip()] for m in AXIOMS_RE.finditer(body)}
        ax.update({m.group(1): [] for m in NO_AXIOMS_RE.finditer(body)})
    out = {}
    for n in names:
        d = decls[n]
        axs = ax.get(n)
        out[n] = {"kind": d["kind"], "type_refs": d["type_refs"], "value_refs": d["value_refs"], "axioms": axs,
                  "axiom_status": "missing" if axs is None else axiom_status(axs)}
    return {"verified": True, "module_sha256": __import__("hashlib").sha256(raw).hexdigest(), "declarations": out,
            "user_axioms": [n for n in names if decls[n]["kind"] == "axiom"], "compile_sorry_warning": sorry_warning,
            "method": "compiled as a module; declarations from the compiled environment; axioms printed by a separate "
                      "Lab-generated importer between random sentinels"}


def run_lean(path, timeout=900, run_dir=None, tag="lean", verify=False):
    path = Path(path).resolve()
    if not lean_bin_dir():
        return {"exec_class": "env_error", "why": f"Lean {__import__('cascadelab.env', fromlist=['x']).expected_lean()['version']} lean/lake not found (CASCADELAB_LEAN_BIN or PATH)", "lab": []}
    if not (n_lean_dir() / ".lake" / "build").exists():
        return {"exec_class": "env_error", "why": f"N not built at {n_lean_dir()} (cascadelab setup --build)", "lab": []}
    res = run(["lake", "env", "lean", str(path)], cwd=n_lean_dir(), timeout=timeout)
    lab, errors = [], []
    for line in res["stdout"].splitlines():
        if line.startswith("LAB "):
            try:
                lab.append(json.loads(line[4:]))
            except json.JSONDecodeError:
                lab.append({"unparsed": line})
        if ": error" in line or line.startswith("error"):
            errors.append(line)
    res["lab"] = lab
    res["errors"] = errors
    res["axioms"] = {m.group(1): [a.strip() for a in m.group(2).split(",") if a.strip()]
                     for m in AXIOMS_RE.finditer(res["stdout"])}
    res["axioms"].update({m.group(1): [] for m in NO_AXIOMS_RE.finditer(res["stdout"])})
    res["axiom_status"] = {k: axiom_status(v) for k, v in res["axioms"].items()}
    res["file_sha256"] = sha256_file(path)
    if verify:
        # The axioms printed by the file itself are UNTRUSTED (the file controls its output).  Keep them apart.
        res["axioms_printed_by_file_untrusted"] = res.pop("axioms")
        res.pop("axiom_status")
        if res["exec_class"] == "ok":
            v = verify_axioms(path, timeout)
            res["axiom_verification"] = {k: v[k] for k in v if k != "declarations"}
            if v["verified"]:
                res["axioms"] = {n: d["axioms"] for n, d in v["declarations"].items()}
                res["axiom_status"] = {n: d["axiom_status"] for n, d in v["declarations"].items()}
                res["verified_declarations"] = v["declarations"]
                if v["user_axioms"] or v["compile_sorry_warning"]:
                    res["axiom_warning"] = {"user_axioms": v["user_axioms"], "sorry_warning": v["compile_sorry_warning"]}
            else:
                res["axioms"], res["axiom_status"] = {}, {}
        else:
            res["axioms"], res["axiom_status"] = {}, {}
    if run_dir:
        preserve(run_dir, tag, res, inputs=[path])
    return res


def ask_relational(spec, name="labAsk", entry="askWith", kernel_check=None, run_dir=None, timeout=900, trace=False):
    from .relational import lean_source
    run_dir = Path(run_dir) if run_dir else new_run_dir("relational")
    src = lean_source(spec, name=name, entry=entry, kernel_check=kernel_check, trace=trace)
    f = run_dir / f"{name}.lean"
    f.write_text(src)
    (run_dir / f"{name}.spec.json").write_text(json.dumps(spec, indent=1))
    res = run_lean(f, timeout=timeout, run_dir=run_dir, tag=name)
    res["run_dir"] = str(run_dir)
    res["source"] = str(f)
    return res


def normalize_answer(ans):
    """N verdict JSON → (outcome, sorted possible answers).  N prints `{"outcome":"determined","answer":a}`
    for determined and `{"outcome":…, "possible":[…]}` otherwise; `noAdmissible` has no answers."""
    if not ans:
        return None
    o = ans.get("outcome")
    if o == "determined":
        return o, [ans["answer"]]
    return o, sorted(ans.get("possible", []))
