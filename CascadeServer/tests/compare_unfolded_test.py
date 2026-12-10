"""CE-16 pairwise unfolding (compare_unfolded): probe generation, result assembly and polling. Runs without a server."""
import asyncio
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import checks, core as C, inspect as I  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


def raises(fn, exc):
    try:
        fn()
    except exc:
        return True
    return False


# probe generation: names are quoted, never interpolated; depth bounded; owned roots and pinned modules filled
code = I.compare_code(["Ops.Certified", "Combined.Public", "Ops.Certified"], "Combined.Public.tOcc_eq", "Ops.vOcc_eq", 2,
                      mods=["Records"])
check(code.count("import «Ops».«Certified»") == 1 and "import «Combined».«Public»" in code, "imports deduplicated and quoted")
check("`«Combined».«Public».«tOcc_eq»" in code and "`«Ops».«vOcc_eq»" in code, "declaration names quoted")
check('"CascadeResearch"' in code and '"Cascade"' in code and "mods := [`«Records»]" in code,
      "owned roots and pinned modules in the probe")
check("@@" not in code and "side cfg a 2" in code, "all placeholders filled")
check(raises(lambda: I.compare_code(["A"], "A.x", "A.y", 5), C.GatewayError) and
      raises(lambda: I.compare_code(["A"], "A.x", "A.y", True), C.GatewayError) and
      raises(lambda: I.compare_code(["A"], "A.x", "A.y", -1), C.GatewayError), "depth outside 0-4 refused")
check(raises(lambda: I.compare_code(["A"], "A.x`\nrun_cmd", "A.y", 1), C.GatewayError),
      "a name that is not a Lean name is refused")

# result assembly (a payload as the live probe printed it, 10 December 2026, abbreviated)
side = lambda n, st, un: {"found": True, "name": n, "module": n.rsplit(".", 1)[0], "kind": "theorem", "statement": st,
                          "unfolded": un, "unfolds": 2, "rounds": 1, "unfolded_constants": []}
U = "∀ {X Y : Type} (K : X → Y → Prop), (∃ I ι κ, ∀ (x : X) (y : Y), K x y ↔ ι x = κ y) ↔ ∀ (x x' : X) (y y' : Y), K x y → K x' y → K x' y' → K x y'"
payload = {"a": side("Cascade.Assembly.eqRep_iff_difunctional",
                     "∀ {X Y : Type} (K : X → Y → Prop), Cascade.Assembly.EqRep K ↔ Cascade.Assembly.Difunctional K", U),
           "b": side("R.globalIds_iff_difunctional", "∀ {N M : Type} (ρ : N → M → Prop), R.GlobalIds ρ ↔ R.Difunctional ρ",
                     U.replace("K", "ρ").replace("X", "N").replace("Y", "M")),
           "defeq": False, "structure_original": {"same": True, "constants": 3, "renamed": [["a", "b"]]},
           "structure_unfolded": {"same": True, "constants": 4, "renamed": []}}
r = I.compare_result(payload, "Cascade.Assembly.eqRep_iff_difunctional", "R.globalIds_iff_difunctional", 2)
check(r["same_shape_unfolded"] and r["same_shape_original"] and r["first_difference_unfolded"] is None,
      "renamed bound variables: same unfolded shape")
check(r["same_structure_unfolded"]["same"] and r["definitionally_equal"] is False, "structural and defeq answers passed through")
check("establishes nothing" in r["note"] and "lean_check" in r["note"] and "CascadeResearch" in r["owned"],
      "limits stated; owned roots listed")
p2 = {**payload, "b": side("R.x", "∀ (n : ℕ), n = n", "∀ (n : ℕ), n = n")}
r2 = I.compare_result(p2, "Cascade.Assembly.eqRep_iff_difunctional", "R.x", 2)
check(not r2["same_shape_unfolded"] and r2["first_difference_unfolded"]["token"] >= 0, "a difference is located")
check(raises(lambda: I.compare_result({**payload, "b": {"found": False, "name": "R.x"}}, "Cascade.Assembly.eqRep_iff_difunctional",
                                      "R.x", 2), C.NotFound), "a missing declaration is NotFound")
check(raises(lambda: I.compare_result({**payload, "b": {**payload["b"], "error": "maximum heartbeats"}},
                                      "Cascade.Assembly.eqRep_iff_difunctional", "R.globalIds_iff_difunctional", 2),
             C.GatewayError), "an unfolding that ran out of budget is reported, not compared")


# polling: one job per identical request, result retrieved by repeating the call
async def polling():
    calls = []
    gate = asyncio.Event()

    async def fake(a, b, depth=2, build=None, release=None):
        calls.append((a, b, depth))
        await gate.wait()
        return {"a": a, "b": b}

    I.compare_unfolded = fake
    checks.LONG_POLL = 0.05
    first = await I.poll_compare("p", "A.x", "B.y", 2)
    second = await I.poll_compare("p", "A.x", "B.y", 2)
    gate.set()
    await asyncio.sleep(0)
    third = await I.poll_compare("p", "A.x", "B.y", 2)
    check(first["state"] == "running" and second["state"] == "running" and len(calls) == 1,
          "repeated calls while running share one job")
    check(third["state"] == "complete" and third["a"] == "A.x", "the result is retrieved by repeating the call")
    try:
        await I.poll_compare("p", "A.x", "B.y", 2, workspace="w")
        ok = False
    except C.GatewayError:
        ok = True
    check(ok, "an experimental side needs workspace, source and path together")

asyncio.run(polling())
print("fails:", fails)
sys.exit(1 if fails else 0)
