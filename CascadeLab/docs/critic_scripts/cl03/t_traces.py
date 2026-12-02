"""T1-T4: `trace validate` accepts checked_theorem on evidence unrelated to the later claim, on sorry, and on an
injected-ref index.  lean_file evidence is executed with the Lab's own client.run_lean parsing; only the process
launch is redirected from `lake env lean` (inside N) to `lean` with the same LEAN_PATH, so that nothing runs in N."""
import sys, json, os, hashlib, shutil, subprocess, glob; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
os.environ.update(ENV); sys.path.insert(0, str(LAB))
from cascadelab.directory import query as q, traces as t
from cascadelab.lean import client
from cascadelab import env
NIX = "/home/claude/rt/labwork/directory/N-554151c131ae7bf8"; FIX = OUT / "fix"
lean_dir = env.n_lean_dir()
LP = ":".join(sorted(glob.glob(str(lean_dir / ".lake/packages/*/.lake/build/lib/lean"))) + [str(lean_dir / ".lake/build/lib/lean")])
def run_direct(cmd, cwd=None, timeout=600, **k):          # same command minus `lake env`, cwd outside N
    e = env.tool_env(); e["LEAN_PATH"] = LP
    p = subprocess.run([str(env.lean_bin_dir() / "lean"), cmd[-1]], cwd=str(OUT), capture_output=True, text=True, env=e, timeout=timeout)
    return {"exec_class": "ok" if p.returncode == 0 else "nonzero_exit", "exit": p.returncode, "stdout": p.stdout, "stderr": p.stderr}
client.run = run_direct
runner = lambda f: client.run_lean(f, timeout=900)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
ixs = q.open_indexes([NIX, FIX / "index_CriticSorry"])
P = "Cascade.Sufficiency.suffOn_mono"; PH = ixs[0].decls[P]["typeHash"]
def trace(tid, evidence, prior=None, later_claim="Book III Thm 9: every cache is a sufficiency (unrelated)"):
    return {"schema": t.SCHEMA, "trace_id": tid, "later": {"assembly": "BookIII-provisional", "claim": later_claim,
            "source_sha256": "0" * 64, "status_of_source": "provisional"},
            "prior": prior or [{"assembly": "N", "name": P, "typeHash": PH}], "relation": "direct_reuse",
            "premises": ["p"], "limitations": ["l"], "status": "checked_theorem", "evidence": evidence, "next_discriminator": ""}
def show(tag, tr, run=False, ix=ixs):
    r = t.validate(tr, ix, env.n_root(), run=run, lean_runner=runner)
    (OUT / "traces" / f"{tag}.json").write_text(json.dumps(tr, indent=1))
    print(f"{tag:34s} valid={r['valid']} errors={r['errors'][:1]} warnings={r['warnings'][:1]}")
show("T1a_evidence_is_the_prior", trace("T1a", [{"kind": "lean_declaration", "assembly": "N", "name": P}]))
show("T1b_sorry_later_theorem", trace("T1b", [{"kind": "lean_declaration", "assembly": "CriticSorry", "name": "CriticFix.bogus_relation"}],
     prior=[{"assembly": "N", "name": "Cascade.Sufficiency.SuffOn", "typeHash": ixs[0].decls["Cascade.Sufficiency.SuffOn"]["typeHash"]}]))
f1 = OUT / "traces" / "Trivial.lean"; f2 = OUT / "traces" / "MaskedSorry.lean"
show("T2a_lean_file_True", trace("T2a", [{"kind": "lean_file", "path": str(f1), "sha256": sha(f1), "declarations": ["CriticTrivial.t"]}]), run=True)
show("T2b_lean_file_masked_sorry", trace("T2b", [{"kind": "lean_file", "path": str(f2), "sha256": sha(f2), "declarations": ["CriticMasked.claim"]}]), run=True)
r = runner(str(f2)); print("   runner axioms for masked file:", r["axioms"], "exec", r["exec_class"])
show("T3_unpinned_typeHash", trace("T3", [{"kind": "lean_declaration", "assembly": "N", "name": P}], prior=[{"assembly": "N", "name": P}]))
# T4: forged index -- inject a reference into an unrelated N theorem and recompute META's own file digests
fx = OUT / "fix" / "N_forged"; shutil.rmtree(fx, ignore_errors=True); shutil.copytree(NIX, fx)
victim = "Cascade.Sufficiency.suffOn_mono"; target = next(n for n, d in ixs[0].decls.items() if d["kind"] == "theorem" and d["module"] == "Cascade.Sufficiency" and n != P and P not in (d["value_refs"] or []) and "Cascade.Sufficiency.SuffOn" not in d["type_refs"])
lines = []
for line in open(fx / "decls.jsonl", encoding="utf-8"):
    d = json.loads(line)
    if d["name"] == target: d["value_refs"] = (d["value_refs"] or []) + [P]
    lines.append(json.dumps(d, ensure_ascii=False) + "\n")
(fx / "decls.jsonl").write_text("".join(lines), encoding="utf-8")
M = json.loads((fx / "META.json").read_text()); M["files"]["decls.jsonl"] = sha(fx / "decls.jsonl")
M["index_sha256"] = hashlib.sha256(json.dumps(M["files"], sort_keys=True).encode()).hexdigest()
(fx / "META.json").write_text(json.dumps(M, indent=1, ensure_ascii=False))
print("   forged index check:", q.check(fx)["fresh"], q.check(fx)["problems"])
fixs = q.open_indexes([fx])
show("T4_injected_ref_index", trace("T4", [{"kind": "lean_declaration", "assembly": "N", "name": target}]), ix=fixs)
print("   (target:", target, ")")
