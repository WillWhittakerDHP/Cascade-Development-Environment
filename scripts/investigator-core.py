#!/usr/bin/env python3
"""Keep the shared investigator core identical in every investigator persona.

The single source is GUIDANCE/INVESTIGATOR_CORE.md.  Everything after its first paragraph (the note addressed to
maintainers) is copied between the BEGIN/END INVESTIGATOR CORE markers of each .claude/agents/*-investigator.md.

  python3 scripts/investigator-core.py --write   # regenerate the copies
  python3 scripts/investigator-core.py --check   # exit 1 if any copy differs (CI)
"""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "GUIDANCE" / "INVESTIGATOR_CORE.md"
BEGIN = "<!-- BEGIN INVESTIGATOR CORE: generated from GUIDANCE/INVESTIGATOR_CORE.md by scripts/investigator-core.py; do not edit here -->"
END = "<!-- END INVESTIGATOR CORE -->"


def body() -> str:
    text = SRC.read_text()
    m = re.match(r"# [^\n]*\n\n.*?\n\n", text, re.S)   # drop the H1 and the maintainer paragraph
    if not m:
        sys.exit(f"{SRC}: expected an H1 followed by one maintainer paragraph")
    return text[m.end():].strip() + "\n"


def render(persona: str, core: str) -> str:
    i, j = persona.find(BEGIN), persona.find(END)
    if i < 0 or j < i:
        raise ValueError("markers missing or out of order")
    return persona[: i + len(BEGIN)] + "\n\n" + core + "\n" + persona[j:]


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    if mode not in ("--check", "--write"):
        sys.exit(__doc__)
    core, bad = body(), []
    personas = sorted((ROOT / ".claude" / "agents").glob("*-investigator.md"))
    if not personas:
        sys.exit("no investigator personas found")
    for p in personas:
        old = p.read_text()
        try:
            new = render(old, core)
        except ValueError as e:
            bad.append(f"{p.relative_to(ROOT)}: {e}"); continue
        if new != old:
            if mode == "--write":
                p.write_text(new); print(f"updated {p.relative_to(ROOT)}")
            else:
                bad.append(f"{p.relative_to(ROOT)}: core differs from GUIDANCE/INVESTIGATOR_CORE.md")
    for b in bad:
        print(b, file=sys.stderr)
    if not bad and mode == "--check":
        print(f"investigator core identical in {len(personas)} persona(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
