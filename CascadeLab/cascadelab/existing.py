"""`cascadelab existing …` — the repository's read-only "what already exists" instrument, reached from the Lab.

The lookup is `CascadeMemory/consolidation/existing.py`, which answers from the index committed beside it
(`CascadeMemory/consolidation/index/`).  This module finds that script in the checkout this Lab sits in and runs it
with the caller's words: standard output, standard error and exit status are the script's own.  Nothing is
implemented or copied here, so an answer is the one `python_script("CascadeMemory/consolidation/existing.py", …)`
gives in the same checkout.

The one thing decided here: a Lab that has no such script beside it (a copy outside a repository checkout, or a
checkout from before the instrument existed) says so and exits 2.  It never answers a question it could not ask.
"""
import json
import subprocess
import sys
from pathlib import Path

SCRIPT = "CascadeMemory/consolidation/existing.py"


def repository():
    """The checkout this Lab sits in (CascadeLab's parent)."""
    return Path(__file__).resolve().parents[2]


def main(args, repo=None):
    repo = Path(repo) if repo else repository()
    script = repo / SCRIPT
    if not script.is_file():
        print(json.dumps({"error": "unavailable",
                          "why": f"{SCRIPT} is not in the checkout this Lab sits in ({repo}); nothing was looked up, "
                                 "so this is not an answer about any declaration",
                          "what_to_do": "run it from a repository checkout that holds the script and its index "
                                        "(a research workspace made from main has both)"}, indent=1))
        return 2
    rc = subprocess.call([sys.executable, "-I", "-B", str(script), *args])
    return rc if rc >= 0 else 128 - rc          # ended by a signal: the shell's convention, never 0
