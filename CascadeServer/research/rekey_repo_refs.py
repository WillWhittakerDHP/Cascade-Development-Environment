#!/usr/bin/env python3
"""Carry the card-key migration (CE-09) into this repository's live references to research cards.

    rekey_repo_refs.py KEYMAP.json [FILE ...] [--check]

KEYMAP.json is the memory's research/keys/former-ids.json (or the `key_map.map` a dry run returns with
include_map=true: {"<former id>": "<key>"}). Each FILE (default: the files below, which name cards the live system
relies on) has every whole former id replaced by its key; URLs are left alone. --check writes nothing and exits 1 if
anything would change. History (CHANGES.md, design notes, commission texts, the earlier register) is not touched:
those name cards as they were, and the key map traces them.

After rewriting CascadeLab/cascadelab/registry.py, regenerate its index:
    python3 -I -B CascadeLab/bin/cascadelab capabilities > CascadeLab/CAPABILITIES.md
"""
from __future__ import annotations

import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIVE = ["CascadeLab/cascadelab/registry.py"]          # instruments' forward links to research cards
URL = re.compile(r"https?://[^\s<>\])\"']+")


def rewrite(text: str, km: dict) -> tuple[str, int]:
    names = sorted(km, key=len, reverse=True)
    if not names:
        return text, 0
    rx = re.compile(r"(?<![\w-])(" + "|".join(map(re.escape, names)) + r")(?![\w-])")
    out, pos, n = [], 0, 0
    for u in list(URL.finditer(text)) + [None]:
        end = u.start() if u else len(text)
        part, k = rx.subn(lambda x: km[x.group(1)], text[pos:end])
        out.append(part); n += k
        if u:
            out.append(u.group(0)); pos = u.end()
    return "".join(out), n


def main(argv):
    if not argv or argv[0].startswith("-"):
        print(__doc__); return 2
    data = json.loads(Path(argv[0]).read_text())
    km = data.get("keys") or data.get("map") or data.get("key_map", {}).get("map") or data
    check = "--check" in argv
    files = [a for a in argv[1:] if not a.startswith("--")] or LIVE
    changed = 0
    for f in files:
        p = ROOT / f
        text = p.read_text()
        new, n = rewrite(text, km)
        print(f"{f}: {n} reference(s)" + (" (would change)" if check and n else ""))
        if n:
            changed += n
            if not check:
                p.write_text(new)
    return 1 if check and changed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
