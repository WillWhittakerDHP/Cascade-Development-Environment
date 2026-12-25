"""Check actual dependency checkout revisions against the committed manifest."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
manifest = json.loads((root / "lake-manifest.json").read_text())
assert len(manifest["packages"]) == 9, "Unexpected dependency population"
for package in manifest["packages"]:
    directory = root / manifest["packagesDir"] / package["name"]
    actual = subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True
    ).strip()
    if actual != package["rev"]:
        raise SystemExit(f'{package["name"]}: {actual} != {package["rev"]}')
    print(f'{package["name"]}: {actual}')
