"""Phase C and trial commissions that work on a corpus revision.

A Phase C commission (C001, CT-01) opens on one revision of the corpus:

    commission_open("CT-01", …, store="corpus:<full commit>")

Its record sits in the commission registry with that revision in it. From then on every call that names it reads the
corpus edition made from that revision and nothing newer: `edition.served` answers with it, so facts, views, search,
`existing`, first readings and reviews all follow. While that edition is not on the server they say so; none of them
falls back to the production corpus. Anything that reads or writes a store the revision does not hold (the sweep,
Loogle's index, the Library, bank draws) is refused rather than answered from production.

`state/gateway/editions/corpus-pins.json` tells the refresh job (sbin/cascade-corpus-refresh) which revisions to make
and keep; `shared/corpus/pinned.json` is what it says about each.
"""
from __future__ import annotations

import json
import re

from . import core as C, edition as ED

STORE_RE = re.compile(r"^corpus:([0-9a-f]{40})$")
PINS = C.STATE / "editions" / "corpus-pins.json"

# What such a commission may call. A tool added later is refused until somebody decides it cannot answer from production.
MAY = frozenset("""
    commission_open commission_amend commission_status commission_stop commission_close
    participant_issue question_answer lab_status lab_usage status
    landscape development opening_leads residual_questions inspect_definition decl_lookup search_theorems trace_dependencies existing inspect_experimental first_reading review_declaration
    compare_unfolded compare_versions inspect_proof_goals goals evaluate_expression provenance find_related_mathlib_results
    get_active_foundation source_list source_read search fetch
    beam beam_tools lab lake lean_check lean_snippet lean_verify python python_script job_cancel experiment_with_histories
    file_edit file_list file_read file_write workspace_create workspace_list workspace_publish workspace_retire
    workspace_status workspace_sync migrate ws_create ws_list ws_retire publish sync
    bank_find bank_open bank_status bank_catalogue
    release_workspace_create release_check
""".split())


# What is still asked of one that is not on a corpus revision: its record.
RECORD_ONLY = frozenset(("commission_status", "commission_stop", "commission_close"))


def store_of(name):
    """The revision in "corpus:<commit>", or None."""
    m = STORE_RE.match(name) if isinstance(name, str) else None
    return m[1] if m else None


def pin(revision, commission):
    """Ask the refresh job for this revision's edition, and to keep it."""
    try:
        pins = json.loads(PINS.read_text())
    except (OSError, ValueError):
        pins = {}
    row = pins.setdefault(revision, {"commissions": [], "at": C.now()})
    if commission not in row["commissions"]:
        row["commissions"].append(commission)
    PINS.parent.mkdir(parents=True, exist_ok=True)
    C.atomic_json(PINS, pins)


def _elsewhere(population, rev, cid):
    """Why a named population is not this commission's to search, or None."""
    kind, _, what = str(population or "").partition(":")
    if kind == "revision" and not rev.startswith(what):
        return "a population of another revision was named"
    if kind == "workspace":
        try:
            own = C.get_ws(what).get("commission")
        except C.GatewayError:
            own = None
        if own != cid:
            return "that workspace is not one of this commission's"
    return None


async def gate(tool, args):
    """Where a call reads from: sets the pinned revision for a commission that has one, and refuses what would leave
    it. Runs before every tool, on both transports."""
    from . import research as R
    ED.PIN.set(None)
    a = args if isinstance(args, dict) else {}
    cid = a.get("commission")
    if not R.is_phase_c(cid) or tool in ("commission_open", "ops_commission_delete"):
        return
    rev = store_of(R._registry().get(R.canonical(cid)))
    if rev is None:
        if tool in RECORD_ONLY:
            return
        raise R.Unrouted(f"{R.canonical(cid)} is a Phase C commission without a corpus revision: nothing was read or written")
    ED.PIN.set(rev)
    why = None
    if tool not in MAY:
        why = f"{tool} reads or writes outside that revision"
    elif tool == "release_workspace_create" and a.get("probe") is not True:
        why = "a release branch is made by engineering; probe=true gives the adopted release to change and rebuild"
    elif tool == "search_theorems" and a.get("match") == "loogle":
        why = "Loogle's index is of the production corpus; match=\"shape\" or \"words\" searches the revision"
    elif tool == "search_theorems" and (away := _elsewhere(a.get("population"), rev, R.canonical(cid))):
        why = away
    elif tool == "search_theorems" and (a.get("population") == "adopted" or a.get("build")):
        why = "the adopted build is searched together with the revision; leave population out"
    if why:
        raise R.Unrouted(f"{R.canonical(cid)} works on corpus revision {rev[:12]} alone, and {why}. Nothing was read "
                         "from or sent to production")
