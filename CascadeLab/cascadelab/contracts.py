"""Contract review at a release move (CascadeLab 1.7.0, commission CE-02 step 6).

An instrument's `cites` name the Cascade modules and declarations its meaning relies on. When a release move changes
any of them, a passing self-test is not enough: someone has to judge whether the instrument still means what it
says. This module is the change detector for that judgment. It is not a guarantee.

  snapshot   in a workspace on a build: for every instrument's cited declarations, their typeHash and module, and
             the transitive cone of Cascade declarations they reference (types and values, from the Lab directory's
             own reference tracing); plus the byte digest of every native module (NATIVE_MANIFEST.sha256)
  compare    two snapshots → per instrument:
               review needed   a cited module's bytes changed, a cited declaration's typeHash changed or it vanished,
                               or a declaration in its cone changed type or vanished
               advisory        only modules holding cone declarations changed bytes (a definition body may have
                               changed without any type changing); listed, not flagged, to keep false alarms down
               clear           nothing it cites or reaches changed
  clear      a recorded judgment that clears one flag: `meaning-unchanged` or `contract-updated`, with a reason and
             who judged. A passing self-test never clears a review.

Review records live in Git under CascadeLab/contracts/ (`<old>__<new>.json`); `freshness` shows the contract state of
the record whose `new` side is the active build beside the execution state, and never merges the two.

Compiler-generated auxiliaries (`.match_N`, `.proof_N`, `_private…`) are traversed but never reported: their
numbers shift between toolchains (18 of 26 cone "changes" on the 1.0.0 → 1.0.1 move were such renumberings).

Limitations (also in the runbook): typeHash covers a declaration's type, not its body; bodies are covered only through
module byte digests, directly for cited modules and as advisory for the cone; references come from compiled terms
and are direct per declaration, so the cone is as complete as those terms; Mathlib changes are outside the cone
(it follows Cascade declarations only); and the judgment itself is human or agent work, not the script's.
"""
import json
import time
from pathlib import Path

from . import LAB_ID, foundation
from .env import LAB_ROOT, sha256_file

SCHEMA_SNAPSHOT = "CASCADELAB-CONTRACT-SNAPSHOT-1"
SCHEMA_REVIEW = "CASCADELAB-CONTRACT-REVIEW-1"
CONTRACTS = LAB_ROOT / "contracts"
JUDGMENTS = ("meaning-unchanged", "contract-updated")


def _active_cites(capabilities, fid):
    """Instruments whose cites apply to foundation `fid` (pinned cites apply only to their own foundation)."""
    return {c["id"]: c["cites"] for c in capabilities
            if (c["cites"].get("modules") or c["cites"].get("declarations"))
            and c["cites"].get("foundation", fid) == fid}


def snapshot(capabilities, decls, native_manifest, build, fid):
    """decls: name → {typeHash, module, type_refs, value_refs} (a directory index); native_manifest: path → sha256."""
    cites = _active_cites(capabilities, fid)
    keep = {}
    todo = [d for c in cites.values() for d in c.get("declarations", [])]
    while todo:
        n = todo.pop()
        if n in keep:
            continue
        d = decls.get(n)
        keep[n] = None if d is None else {"typeHash": d["typeHash"], "module": d["module"],
                                          "refs": sorted(set((d.get("type_refs") or []) + (d.get("value_refs") or [])) & set(decls))}
        if d is not None:
            todo += [r for r in keep[n]["refs"] if r not in keep]
    return {"schema": SCHEMA_SNAPSHOT, "lab": LAB_ID, "build": build, "foundation": fid,
            "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "modules": dict(sorted(native_manifest.items())), "declarations": keep, "cites": cites}


def _cone(snap, names):
    seen, todo = set(), list(names)
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        d = snap["declarations"].get(n)
        if d:
            todo += d["refs"]
    return seen


_AUX = __import__("re").compile(r"^(match|proof|eq|fun|_?unfold|_sunfold|_unsafe_rec|_cstage\d*|_spec|_lambda|_closed)(_\d+)+$|^_")


def is_aux(name):
    """Compiler-generated auxiliaries (`f.match_1_7`, `f.proof_2`, `_private…`): their numbering shifts between
    toolchains, so their own type changes are noise. Their references are still followed."""
    return any(_AUX.match(part) for part in name.split("."))


def _module_path(mod):
    return "LEAN/" + mod.replace(".", "/") + ".lean"


def compare(old, new, capabilities):
    """Flag instruments whose cited modules or declarations (or their cone) changed between two snapshots."""
    out = {}
    cites_new = _active_cites(capabilities, new["foundation"])
    for i, c in cites_new.items():
        mods, decs = c.get("modules", []), c.get("declarations", [])
        changed_mods = [m for m in mods if old["modules"].get(m) != new["modules"].get(m)]
        changed_decls, vanished = [], []
        for d in decs:
            a, b = old["declarations"].get(d), new["declarations"].get(d)
            if b is None:
                vanished.append(d)
            elif a is None or a["typeHash"] != b["typeHash"]:
                changed_decls.append(d)
        cone_old, cone_new = _cone(old, decs) - set(decs), _cone(new, decs) - set(decs)
        cone_type = sorted(n for n in cone_old | cone_new if not is_aux(n)
                           and (old["declarations"].get(n) or {}).get("typeHash") != (new["declarations"].get(n) or {}).get("typeHash"))
        cone_mods = sorted({_module_path((new["declarations"].get(n) or old["declarations"].get(n))["module"])
                            for n in cone_new | cone_old
                            if (new["declarations"].get(n) or old["declarations"].get(n))} - set(mods))
        advisory = [m for m in cone_mods if old["modules"].get(m) != new["modules"].get(m)]
        flagged = bool(changed_mods or changed_decls or vanished or cone_type)
        out[i] = {"state": "review needed" if flagged else "clear",
                  "changed_modules": changed_mods, "changed_declarations": changed_decls, "vanished": vanished,
                  "cone_type_changes": cone_type[:200], "cone_size": len(cone_new),
                  "advisory_cone_modules_changed": advisory}
    return {"schema": SCHEMA_REVIEW, "lab": LAB_ID, "old": old["build"], "new": new["build"],
            "old_foundation": old["foundation"], "new_foundation": new["foundation"],
            "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "rule": "a flag is cleared only by a recorded judgment (meaning-unchanged or contract-updated); a passing "
                    "self-test never clears it",
            "instruments": out, "clearances": {}}


def clear(review, instrument, judgment, reason, by):
    if judgment not in JUDGMENTS:
        raise ValueError(f"judgment must be one of {JUDGMENTS}")
    if instrument not in review["instruments"]:
        raise ValueError(f"{instrument} is not in this review")
    if review["instruments"][instrument]["state"] != "review needed":
        raise ValueError(f"{instrument} was not flagged in this review")
    if not reason or not by:
        raise ValueError("a clearance needs a reason and who judged")
    review["clearances"][instrument] = {"judgment": judgment, "reason": reason, "by": by,
                                        "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    return review


def review_path(old_build, new_build, root=None):
    return Path(root or CONTRACTS) / f"{old_build}__{new_build}.json".replace("/", "_")


def states(capabilities, root=None, active=None):
    """Contract state per instrument for freshness: from the latest review whose new side is the active build."""
    if active is None:
        from .receipts import active_build
        active = active_build()[0]
    root = Path(root or CONTRACTS)
    reviews = []
    for f in sorted(root.glob("*__*.json")) if root.is_dir() else []:
        try:
            r = json.loads(f.read_text())
        except Exception:
            continue
        if r.get("schema") == SCHEMA_REVIEW and r.get("new") == active:
            reviews.append((r["created_at"], f, r))
    out = {}
    if not reviews:
        return {c["id"]: {"state": "not reviewed", "note": f"no contract review recorded for a move to {active}"}
                for c in capabilities}
    _, f, r = sorted(reviews, key=lambda x: x[0])[-1]
    for c in capabilities:
        x = r["instruments"].get(c["id"])
        if x is None:
            cites = c.get("cites") or {}
            out[c["id"]] = {"state": "clear", "review": str(f.name),
                            "note": ("not in this review: the instrument was added after the move, so its contract "
                                     "was written against this foundation and has no earlier one to compare"
                                     if cites.get("modules") or cites.get("declarations")
                                     else "cites no Cascade module or declaration of this foundation")}
        elif x["state"] == "review needed" and c["id"] in r["clearances"]:
            out[c["id"]] = {"state": "clear (judged)", "review": str(f.name), **r["clearances"][c["id"]]}
        elif x["state"] == "review needed":
            out[c["id"]] = {"state": "review needed", "review": str(f.name),
                            "question": {k: x[k] for k in ("changed_modules", "changed_declarations", "vanished",
                                                           "cone_type_changes") if x[k]}}
        else:
            out[c["id"]] = {"state": "clear", "review": str(f.name),
                            **({"advisory_cone_modules_changed": x["advisory_cone_modules_changed"]}
                               if x["advisory_cone_modules_changed"] else {})}
    return out


def native_manifest(root):
    man = Path(root) / "NATIVE_MANIFEST.sha256"
    out = {}
    for line in man.read_text().splitlines():
        if line.strip():
            d, rel = line.split(None, 1)
            out[rel.strip().lstrip("*").removeprefix("./")] = d
    return out
