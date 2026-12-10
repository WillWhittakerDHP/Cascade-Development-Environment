"""Lake .hash normalization (deploy/lake_hashes.py).   python3 CascadeServer/tests/lake_hashes_test.py

The 1.0.1+lean4.36.0 foundation held three Mathlib .hash files the cache wrote with 15 digits; Lake 4.36 accepts only
16, so it tried to rewrite them in the read-only store and Beam's setup-file failed with EACCES (10 Dec 2026)."""
import importlib.util, json, os, stat, subprocess, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("lh", REPO / "CascadeServer/deploy/lake_hashes.py")
lh = importlib.util.module_from_spec(spec); spec.loader.exec_module(lh)
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


def tree():
    T = Path(tempfile.mkdtemp())
    b = T / "project/.lake/packages/mathlib/.lake/build"
    files = {  # the real cases from the server, with the value Lake's computeFileHash gave for each
        "lib/lean/Mathlib/Topology/Order/Real.olean.hash": b"985716560142465",
        "lib/lean/Mathlib/Analysis/Convex/Slope.ir.sig.hash": b"647518938701982",
        "ir/Mathlib/RingTheory/Ideal/Basis.c.hash": b"862738888366786",
        "lib/lean/Mathlib/Init.ir.hash": b"0118f9769d76050b",     # already well-formed
    }
    for rel, data in files.items():
        p = b / rel; p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(data)
        os.utime(p, ns=(1_700_000_000_000_000_000, 1_700_000_000_000_000_000))
    return T, b


T, b = tree()
real = b / "lib/lean/Mathlib/Topology/Order/Real.olean.hash"
shelf = T / "shelf-link.hash"; os.link(real, shelf)                 # a shelf entry is a hard-linked copy
subprocess.run(["chmod", "-R", "a+rX,go-w,u-w", str(T / "project")], check=True)   # sealed as foundation_build does
before = real.stat()

r = lh.normalize(T / "project", check=True)
check(len(r["repaired"]) == 3 and real.read_bytes() == b"985716560142465", "--check finds the three, writes nothing", r)

r = lh.normalize(T / "project")
check(r["scanned"] == 4 and len(r["repaired"]) == 3 and not r["unrepairable"], "three short hashes repaired, one left", r)
check(real.read_bytes() == b"0985716560142465", "zero-padded to Lake's 16-digit value", real.read_bytes())
check((b / "lib/lean/Mathlib/Analysis/Convex/Slope.ir.sig.hash").read_bytes() == b"0647518938701982" and
      (b / "ir/Mathlib/RingTheory/Ideal/Basis.c.hash").read_bytes() == b"0862738888366786", "the other two too")
after = real.stat()
check(after.st_ino == before.st_ino and shelf.read_bytes() == b"0985716560142465", "in place: the hard link is repaired")
check(stat.S_IMODE(after.st_mode) == stat.S_IMODE(before.st_mode) == 0o444, "read-only mode kept",
      oct(stat.S_IMODE(after.st_mode)))
check(after.st_mtime_ns == before.st_mtime_ns, "mtime kept")
check(all(lh.GOOD.fullmatch(p.read_bytes()) for p in b.rglob("*.hash")), "every .hash now reads under Lake's rule")
check(lh.normalize(T / "project")["repaired"] == [], "idempotent")

T2, b2 = tree()
(b2 / "lib/lean/Mathlib/Bad.olean.hash").write_bytes(b"not-a-hash")
(b2 / "lib/lean/Mathlib/Upper.olean.hash").write_bytes(b"ABCDEF0123456789\n")
p = subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeServer/deploy/lake_hashes.py"), str(T2 / "project")],
                   capture_output=True, text=True)
out = json.loads(p.stdout)[0]
check(p.returncode == 1 and [u["file"].rsplit("/", 1)[-1] for u in out["unrepairable"]] == ["Bad.olean.hash"],
      "non-hex content is reported, not guessed, and the CLI exits 1", p.stdout)
check((b2 / "lib/lean/Mathlib/Upper.olean.hash").read_bytes() == b"abcdef0123456789", "upper case / newline normalized")
check((b2 / "lib/lean/Mathlib/Bad.olean.hash").read_bytes() == b"not-a-hash", "unrepairable file left alone")

fb = (REPO / "CascadeServer/deploy/foundation_build.py").read_text()
check(fb.index("lake_hashes.normalize(project)") < fb.index('"chmod", "-R", "a+rX,go-w,u-w"'),
      "foundation_build normalizes before sealing the store")
s50 = (REPO / "CascadeServer/deploy/50-foundations.sh").read_text()
check('lake_hashes.py" "$d/project"' in s50, "step 50 repairs published foundations")
check("lake_hashes.py" in (REPO / "CascadeServer/deploy/52-mathlib.sh").read_text(), "step 52 repairs shelf entries")

print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
