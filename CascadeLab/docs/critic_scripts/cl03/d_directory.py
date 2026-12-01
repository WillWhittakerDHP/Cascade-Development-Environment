"""D1-D5: directory freshness / binding / same-name handling."""
import sys, json, os, shutil, hashlib, subprocess; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
NIX = "/home/claude/rt/labwork/directory/N-554151c131ae7bf8"; FIX = OUT / "fix"
def d(*a, n=None):
    return cl("dir", *a, extra={"CASCADELAB_N": str(n)} if n else None)
# D1 modified N source / unlisted file / manifest re-signed
nc = OUT / "Ncopy"; shutil.rmtree(nc, ignore_errors=True)
shutil.copytree("/home/claude/rt/labwork/N", nc, ignore=shutil.ignore_patterns(".lake"))
print("D1 pristine copy:", d("check", "--index", NIX, n=nc)[0])
f = nc / "NATIVE/LEAN/Cascade/Sufficiency.lean"; orig = f.read_bytes(); f.write_bytes(orig.replace(b"theorem", b"theorem ", 1))
rc, out, _ = d("check", "--index", NIX, n=nc); print("D1 modified source:", rc, out["indexes"][0]["problems"])
print("D1 query on modified source:", d("show", "Cascade.Sufficiency.suffOn_mono", "--index", NIX, n=nc)[0])
f.write_bytes(orig); (nc / "NATIVE/LEAN/Cascade/Extra.lean").write_text("-- unlisted\n")
print("D1 unlisted file:", d("check", "--index", NIX, n=nc)[1]["indexes"][0]["problems"]); (nc / "NATIVE/LEAN/Cascade/Extra.lean").unlink()
# D2 tampered index file without / with META recomputation; META-only edits
ix = OUT / "fix" / "N_meta"; shutil.rmtree(ix, ignore_errors=True); shutil.copytree(NIX, ix)
with open(ix / "citations.jsonl", "a") as fh: fh.write("\n")
print("D2 tampered file:", d("check", "--index", ix)[1]["indexes"][0]["problems"])
shutil.copy(NIX + "/citations.jsonl", ix / "citations.jsonl")
M = json.loads((ix / "META.json").read_text()); M["assembly"]["label"] = "anything"; M["source"]["archive_sha256"] = "f" * 64
M["index_md_check"]["agrees"] = True; M["coverage"]["modules_not_compiled"] = []; (ix / "META.json").write_text(json.dumps(M))
print("D2 META-only edits (label, archive id, coverage):", d("check", "--index", ix)[1]["indexes"][0]["fresh"])
# D3 a provisional assembly relabelled canonical in META, still fresh
sx = FIX / "index_CriticSorry"; raw = (sx / "META.json").read_text()
M = json.loads(raw); M["assembly"]["status"] = "canonical"; M["assembly"]["label"] = "Book III (canonical)"; (sx / "META.json").write_text(json.dumps(M))
rc, out, _ = d("check", "--index", sx); print("D3 provisional assembly relabelled canonical in META:", rc, out["indexes"][0]["fresh"], out["indexes"][0]["status"])
rc, out, _ = d("find", "bogus_relation", "--index", sx); print("D3 hit label:", out["hits"][0]["assembly"])
(sx / "META.json").write_text(raw)
# D4 same name in two assemblies
C = FIX / "index_CriticClash"; NAME = "Cascade.Sufficiency.SuffOn"
rc, out, _ = d("show", NAME, "--index", C, "--index", NIX, "--source-lines", "0"); print("D4 show:", [r["assembly"] for r in out["records"]], "CONFLICT" , out.get("CONFLICT_same_name_different_type"))
rc, out, _ = d("uses", NAME, "--index", C, "--index", NIX); print("D4 uses (Clash first):", out["assembly"], out["value_refs"], "conflict flag:", any("CONFLICT" in k for k in out))
rc, out, _ = d("uses", NAME, "--index", NIX, "--index", C); print("D4 uses (N first):", out["assembly"], out["value_refs"][:3], "conflict flag:", any("CONFLICT" in k for k in out))
rc, out, _ = d("used-by", NAME, "--index", NIX, "--index", C, "--limit", "200")
print("D4 used-by: total", out["total"], "assemblies merged:", sorted({u["assembly"] for u in out["used_by"]}), "conflict flag:", any("CONFLICT" in k for k in out),
      "clash_user listed as user of", out["name"], ":", any(u["name"] == "CriticFix.clash_user" for u in out["used_by"]))
# D5 misses and ambiguity
rc, out, _ = d("find", "zzqxnonexistentnotion", "--index", NIX); print("D5 miss:", rc, out["total"], out["note"][:60])
rc, out, _ = d("show", "zzqxnonexistent", "--index", NIX); print("D5 show miss:", rc, out)
rc, out, _ = d("show", "mono", "--index", NIX); print("D5 ambiguous last component:", rc, out["status"], len(out["candidates"]))
