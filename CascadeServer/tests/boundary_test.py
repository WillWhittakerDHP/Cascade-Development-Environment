"""lean_check's boundary: a transfer that must not rest on, or import, what it was carried over from.
    CASCADE_FOUNDATION=<a compiled Lake project> python3 CascadeServer/tests/boundary_test.py
Real Lean on small files; needs the toolchain and a foundation project, and says so and passes over where there is none."""
import importlib.util, json, os, shutil, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
if not (shutil.which("lean") and os.environ.get("CASCADE_FOUNDATION")):
    print("SKIPPED: no Lean or no foundation here"); sys.exit(0)
T = Path(tempfile.mkdtemp(prefix="boundary-test-")); W = T / "work"; W.mkdir()
os.environ.update(CASCADE_WORK=str(W), HOME=str(T), CASCADE_BUILD_ID="fixture")
sys.modules.pop("research_lean", None)
(T / "elab.py").write_text((REPO / "CascadeServer/sandbox/elab.py").read_text().replace(
    'Path(__file__).with_name("research_lean.py")', f'Path({str(REPO / "scripts/research-lean.py")!r})'))
spec = importlib.util.spec_from_file_location("elab", T / "elab.py")
E = importlib.util.module_from_spec(spec); spec.loader.exec_module(E)
E.lean_env = lambda: {k: v for k, v in os.environ.items() if k != "LEAN_PATH"} | {"LEAN_PATH": ""}
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:1200]}]" if not c else ""))


FILES = {"Kitchen.lean": "namespace Kitchen\ntheorem full (n : Nat) : n ≤ n + 1 := Nat.le_succ n\ndef pot : Nat := 3\nend Kitchen\n",
         "Between.lean": "import Kitchen\nnamespace Between\ntheorem via (n : Nat) : n ≤ n + 1 := Kitchen.full n\ntheorem own (n : Nat) : n ≤ n + 1 := Nat.le_succ n\nend Between\n",
         "Alone.lean": "namespace Garage\ntheorem full (n : Nat) : n ≤ n + 1 := Nat.le_succ n\nend Garage\n",
         "Direct.lean": "import Kitchen\ntheorem Garage.full (n : Nat) : n ≤ n + 1 := Kitchen.full n\n",
         "Indirect.lean": "import Between\ntheorem Garage.full (n : Nat) : n ≤ n + 1 := Between.via n\n",
         "OnlyImports.lean": "import Between\ntheorem Garage.full (n : Nat) : n ≤ n + 1 := Between.own n\n"}
for n, t in FILES.items():
    (W / n).write_text(t)


def run(f, uses=("Kitchen",), imports=()):
    r = E.elaborate([f], E.available(), limits={"uses": list(uses), "imports": list(imports)})
    return r, r["boundary"]["entry_points"].get(f) or r


r, b = run("Alone.lean", imports=["Kitchen"])
check(r["ok"] and b["uses"]["ok"] and b["imports"]["ok"], "an independent transfer passes both", r)
r, b = run("Direct.lean")
check(not r["ok"] and b["uses"]["crossed"] == [{"forbidden": "Kitchen", "directly": True, "path": ["Garage.full", "Kitchen.full"]}], "a direct dependency fails it, with the path", b)
r, b = run("Indirect.lean")
check(not r["ok"] and b["uses"]["crossed"][0]["path"] == ["Garage.full", "Between.via", "Kitchen.full"], "so does one behind another theorem", b)
r, b = run("OnlyImports.lean")
check(r["ok"], "importing without using is not a dependency", r)
r, b = run("OnlyImports.lean", imports=["Kitchen"])
check(not r["ok"] and b["uses"]["ok"] and b["imports"]["crossed"][0]["path"] == ["OnlyImports", "Between", "Kitchen"], "it is an import, when that is what is asked", b)
r, b = run("Direct.lean", uses=["Kitchen.pot"])
check(r["ok"], "a declaration can be forbidden alone", r)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
