"""Regenerate the oracle full-answer fixtures from a run against N (needs Lean; run with the `lab`-tool cwd, the
repository root: python3 -I -B CascadeLab/tests/fixtures/oracle/make_expected.py). Every line is then checked by hand
before it is committed; the test compares on everything but the incidental `file` path."""
import json, subprocess, sys
from pathlib import Path
here = Path(__file__).resolve().parent
for f in sorted(here.glob("*.json")):
    p = subprocess.run([sys.executable, "-I", "-B", str(here.parents[2] / "bin" / "cascadelab"), "oracle", str(f)],
                       capture_output=True, text=True)
    lines = [{k: v for k, v in json.loads(l).items() if k != "file"} for l in p.stdout.splitlines() if l.strip()]
    (here / (f.stem + ".expected.json")).write_text(json.dumps({"exit": p.returncode, "lines": lines}, indent=1) + "\n")
    print(f.name, p.returncode, len(lines))
