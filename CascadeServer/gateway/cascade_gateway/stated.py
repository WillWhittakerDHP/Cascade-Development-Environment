"""Whether a text names something there is: the one rule for a hypothesis, a name or a reference that somebody files
and somebody else reads (reviews, first readings, the case bank).

    declaration   a declaration of the served corpus
    reference     a declaration, a commission number, a full commit, or a path of the repository's main branch
    hypothesis    a declaration, or text that stands in a statement being judged: a binder's name, its type, or any
                  other whole piece of the statement as Lean prints it, or of the definitions it is stated with

Each is looked up in the mathematics, never judged by its wording. The rule is asked when a text is written and again
when it is read, so a stored text that names nothing now is withheld; a hypothesis is of the statement judged, so one
that was looked up when it was filed keeps the `mark` of that. What a case says of its situation or a
claim of its meaning is not of these kinds: whether such a text is faithful is a reader's judgment.
"""
from __future__ import annotations

import hashlib
import json
import re

from . import core as C, research as R

COMMIT = re.compile(r"[0-9a-f]{40}")
WORD = r"[\w.'!?✝]"                                       # what a Lean name is made of


def declaration(v, f):
    return isinstance(v, str) and f.get(v) is not None


def mark(*filed):
    """Kept with texts that were looked up in the statements judged: they are what they were then, whatever has been
    renamed or restated since."""
    return hashlib.sha256(json.dumps(filed, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def _mirror(*args):
    try:
        return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", *args, bare_dir=C.MIRROR, check=False) if C.MIRROR.is_dir() else ""
    except (ValueError, OSError):                          # what no command can be given names nothing
        return ""


def path(v):
    return isinstance(v, str) and _mirror("ls-tree", "-z", "--name-only", "refs/heads/main", "--", v).rstrip("\0") == v != ""


def reference(v, f):
    return isinstance(v, str) and (declaration(v, f) or R.is_commission_number(v) or bool(COMMIT.fullmatch(v)) or path(v))


def printed(row):
    """A declaration as Lean prints it: its signature, a short definition's body, and its fields or constructors."""
    out = row.get("sig") or row["name"]
    if row.get("value"):
        out += " :=\n  " + row["value"].replace("\n", "\n  ")
    return out + "".join("\n  | " + p.replace("\n", "\n    ") for p in row.get("parts") or ())


def statements(names, f):
    """These declarations and what each is stated with, as Lean prints them."""
    return [printed(f.get(x)) for n in names if f.get(n) for x in (n, *f.stated_with(n)) if f.get(x)]


def hypothesis(v, f, texts):
    if declaration(v, f):
        return True
    v = " ".join(v.split()) if isinstance(v, str) else ""
    if not v:
        return False
    piece = re.compile((rf"(?<!{WORD})" if re.match(WORD, v[0]) else "") + re.escape(v) + (rf"(?!{WORD})" if re.match(WORD, v[-1]) else ""))
    return any(piece.search(" ".join(t.split())) for t in texts)
