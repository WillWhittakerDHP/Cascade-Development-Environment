#!/usr/bin/env python3
"""The casebook sampler: the ORIGINAL Gen 9 sampler plus one feature, a recorded sampling population.

CascadeLab 1.13.0 (Owner, 8 Dec 2026: casebooks). Derived line by line from `INPUTS/bank_sampler/case_bank.py`
(9f354e50…), which stays unchanged and keeps doing every draw that names no casebook. The only addition: a rule
may carry `population` = {"casebook": ID, "definition_sha256": SHA, "families": [FAMILY, ...]}. Selection then
considers only those families; everything else (current versions, reservations, exclusions, distinct families,
seeded ordering, matching) is the original's. A batch drawn this way records one of the two v5 algorithm ids, and
its rule (stored with the batch) carries the exact family list, so the draw can be reconstructed without the
casebook definitions. `validate` checks v5 batches as the original checks v4 ones, plus population membership.

Minimal originals, reproducible family selection and exposure. No scientific acceptance."""
import argparse
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import os
import re
from pathlib import Path
import tempfile

SCHEMA = "GEN9-CASES-1"
LABELS = ("domains", "scale", "complexity", "difficulty", "source_channel")
# v2 drew from every research case; v3 draws only current versions (no valid `corrects` successor).
ALGORITHM = "sha256-family-matching-v3-current-versions"
EVALUATION_ALGORITHM = "sha256-family-matching-v4-claim-specific"
# CascadeLab 1.13.0: the same algorithms over a recorded casebook population (rule["population"]).
POPULATION_ALGORITHM = "sha256-family-matching-v5-casebook-population"
POPULATION_EVALUATION_ALGORITHM = "sha256-family-matching-v5-casebook-claim-specific"
CLAIM_SPECIFIC = (EVALUATION_ALGORITHM, POPULATION_EVALUATION_ALGORITHM)
COMMISSION = re.compile(r"\b(?:CasePop(?:-Pilot|-Continuation)?|MathTest)\d+\b")
LEGACY_BATCH_COMMISSION = {"CONT01-D1": "MathTest01", "MT04-D1": "MathTest04",
                           # CasePop06 closeout: rules and seeds of these issued batches name MathTest08
                           "MT08-D1": "MathTest08", "MT08-D2": "MathTest08",
                           "MT08-C1": "MathTest08", "MT08-C2": "MathTest08"}


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def sha(x):
    return hashlib.sha256(x).hexdigest()


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def timestamp(x):
    t = dt.datetime.fromisoformat(x.replace("Z", "+00:00"))
    if t.tzinfo is None:
        raise ValueError("timestamp requires timezone")
    return t


def require(test, message):
    if not test:
        raise ValueError(message)


def validate(d):
    require(d.get("schema") == SCHEMA, "unsupported collection schema")
    require(isinstance(d.get("cases"), list) and isinstance(d.get("batches"), list), "missing cases/batches")
    cases = {}
    for c in d["cases"]:
        for k in ("id", "original"):
            require(isinstance(c.get(k), str) and bool(c[k].strip()), "case needs " + k)
        if "family" in c:
            require(isinstance(c["family"], str) and bool(c["family"].strip()), "bad family")
        require(c["id"] not in cases, "duplicate case ID")
        require(c.get("original_sha256") == sha(c["original"].encode()), "original hash mismatch: " + c["id"])
        if "domains" in c:
            require(isinstance(c["domains"], list) and all(isinstance(v, str) for v in c["domains"]), "bad domains")
        for opening in c.get("opened_outside_batches", []):
            timestamp(opening["at"])
            require(bool(opening.get("reason")), "outside opening needs reason")
        for use in c.get("usage_notes", []):
            validate_use(use)
        cases[c["id"]] = c
    for c in cases.values():
        if "corrects" in c:
            t = c["corrects"]
            require(isinstance(t, str) and bool(t.strip()), "corrects must be a nonempty case ID: " + c["id"])
            require(t != c["id"], "case cannot correct itself: " + c["id"])
            require(t in cases, "missing corrected original")
            require(cases[t].get("family") == c.get("family"), "correction must retain family")
            # A correction never changes intended use, so it cannot silently retire a research original.
            require(cases[t].get("use", "research") == c.get("use", "research"), "correction must retain use: " + c["id"])
    for c in cases.values():
        seen, x = set(), c
        while "corrects" in x:
            require(x["id"] not in seen, "correction cycle through " + c["id"])
            seen.add(x["id"])
            x = cases[x["corrects"]]
    ids = set()
    for b in d["batches"]:
        require(b["id"] not in ids, "duplicate batch ID")
        ids.add(b["id"])
        require(b.get("kind") in ("discovery", "evaluation"), "invalid batch kind")
        require(b.get("state") in ("reserved", "opened", "closed"), "invalid batch state")
        require(len(b["selected"]) == len(b["rule"]["slots"]), "batch allocation changed")
        fam = set()
        for x in b["selected"]:
            require(x["id"] in cases, "missing selected original")
            c = cases[x["id"]]
            require(c["family"] == x["family"] and c["original_sha256"] == x["original_sha256"], "selected original changed")
            require(c["family"] not in fam, "two variants of one family in batch")
            fam.add(c["family"])
        timestamp(b["created_at"])
        if b.get("opened_at"):
            require(timestamp(b["opened_at"]) >= timestamp(b["created_at"]), "opening predates selection")
        if b["state"] == "opened":
            require(bool(b.get("opened_at")), "opened batch lacks exposure")
        if b["kind"] == "evaluation":
            validate_evaluation(b["rule"], b["created_at"])
            if b.get("algorithm") in CLAIM_SPECIFIC:
                excluded = evaluation_usage(b["rule"])
                require(not fam.intersection(excluded), "evaluation selected an excluded family")
        if b.get("algorithm") in (POPULATION_ALGORITHM, POPULATION_EVALUATION_ALGORITHM):
            require(fam <= population_families(b["rule"]), "batch selected a family outside its recorded population")
    return cases


def validate_evaluation(rule, selected_at):
    e = rule.get("evaluation", {})
    for k in ("candidate_sha256", "frozen_at", "scope", "capabilities", "material_change_rule"):
        require(bool(e.get(k)), "evaluation requires " + k)
    h = e["candidate_sha256"]
    require(isinstance(h, str) and len(h) == 64 and all(x in "0123456789abcdef" for x in h), "candidate needs exact SHA-256")
    require(timestamp(e["frozen_at"]) <= timestamp(selected_at), "candidate must be frozen before selection")


def validate_use(use):
    for key in ("commission", "purpose"):
        require(isinstance(use.get(key), str) and bool(use[key].strip()),
                "usage needs " + key)
    for key in ("phase", "reference"):
        if key in use:
            require(isinstance(use[key], str) and bool(use[key].strip()),
                    "bad usage " + key)


def note_uses(d, entries):
    cases = validate(d)
    require(isinstance(entries, list), "usage import expects a list")
    added = 0
    for entry in entries:
        case = cases[entry["case_id"]]
        require(set(entry) <= {"case_id", "original_sha256", "commission", "purpose", "phase", "reference"},
                "unknown usage field")
        require(entry.get("original_sha256") in (None, case["original_sha256"]),
                "usage original hash mismatch: " + case["id"])
        note = {k: v for k, v in entry.items() if k not in ("case_id", "original_sha256")}
        validate_use(note)
        history = case.setdefault("usage_notes", [])
        if note not in history:
            history.append(note)
            added += 1
    return added


def opening_commission(opening):
    if opening.get("commission"):
        return opening["commission"]
    reason = opening["reason"]
    codes = list(dict.fromkeys(COMMISSION.findall(reason)))
    if reason.startswith("Actual prior examination in CasePop-Pilot01:") or "Pilot examination at " in reason:
        return "CasePop-Pilot01"
    if reason.startswith("CasePop03 ("):
        return "CasePop03"
    return codes[0] if len(codes) == 1 else None


def usage_history(d, case_id=None):
    cases = validate(d)
    ids = [case_id] if case_id is not None else list(cases)
    history = {key: [] for key in ids}
    for key in ids:
        case = cases[key]
        for index, opening in enumerate(case.get("opened_outside_batches", []), start=1):
            history[key].append({
                "commission": opening_commission(opening),
                "purpose": opening.get("purpose") or (
                    "population drafting and review" if "drafted by" in opening["reason"]
                    and "review" in opening["reason"] else "examination"
                ),
                **({"phase": opening["phase"]} if "phase" in opening else {}),
                "basis": f"opened_outside_batches[{index - 1}]",
                "recorded_at": opening["at"],
                "reason": opening["reason"],
            })
        for note in case.get("usage_notes", []):
            history[key].append(dict(note, basis="usage_note"))
    for batch in d["batches"]:
        if not batch.get("opened_at"):
            continue
        for selected in batch["selected"]:
            if selected["id"] in history:
                history[selected["id"]].append({
                    "commission": batch["rule"].get("commission") or
                    LEGACY_BATCH_COMMISSION.get(batch["id"]),
                    "purpose": batch["kind"] + " batch opening",
                    "basis": "batch:" + batch["id"],
                    "recorded_at": batch["opened_at"],
                })
    return {key: {"family": cases[key].get("family"), "uses": history[key]} for key in ids}


def evaluation_usage(rule):
    review = rule.get("evaluation", {}).get("usage_review")
    require(isinstance(review, dict) and isinstance(review.get("basis"), str)
            and bool(review["basis"].strip()),
            "evaluation requires a claim-specific usage_review basis")
    commission = rule.get("commission")
    require(isinstance(commission, str) and bool(commission.strip()),
            "evaluation requires a commission code")
    excluded = review.get("excluded_families", [])
    require(isinstance(excluded, list) and all(isinstance(f, str) and f.strip() for f in excluded),
            "excluded_families must be a list of family IDs")
    return set(excluded)


def population_families(rule):
    """The recorded sampling population of a rule, or None (the whole collection, as in the original)."""
    p = rule.get("population")
    if p is None:
        return None
    require(isinstance(p, dict), "population must be an object")
    # 1.16.0: a population is a casebook's families, a setting's families, or a setting within a casebook
    require("casebook" in p or "setting" in p, "population needs a casebook ID or a setting")
    require("setting" not in p or p["setting"] in ("residential", "other"),
            "population setting must be residential or other")
    if "casebook" in p:
        require(isinstance(p.get("casebook"), str) and p["casebook"].strip(), "population needs a casebook ID")
        require(isinstance(p.get("definition_sha256"), str) and len(p["definition_sha256"]) == 64,
                "population needs the SHA-256 of the casebook definition it was taken from")
    f = p.get("families")
    require(isinstance(f, list) and f and all(isinstance(x, str) and x.strip() for x in f) and len(set(f)) == len(f),
            "population families must be a nonempty list of distinct family IDs")
    return set(f)


def exposures(d):
    """Family exposure, including variants and closed/failed batches."""
    counts = {}
    for c in d["cases"]:
        key = c.get("family", "unclassified:" + c["id"])
        counts[key] = counts.get(key, 0) + len(c.get("opened_outside_batches", []))
    for b in d["batches"]:
        if b.get("opened_at"):
            for f in {x["family"] for x in b["selected"]}:
                counts[f] = counts.get(f, 0) + 1
    return counts


def reservations(d, except_batch=None):
    return {x["family"] for b in d["batches"] if b["id"] != except_batch and b["state"] != "closed" for x in b["selected"]}


def superseded(d):
    """Predecessor ID -> direct successor IDs. Only cases absent from this map are current versions."""
    out = {}
    for c in d["cases"]:
        if "corrects" in c:
            out.setdefault(c["corrects"], []).append(c["id"])
    return {k: sorted(v) for k, v in out.items()}


def metadata(c):
    return {k: c[k] for k in ("id", "family", "original_sha256", "use", *LABELS) if k in c}


def matches(c, slot):
    for k, values in slot.get("where", {}).items():
        require(k in LABELS, "unknown selection label: " + k)
        require(isinstance(values, list) and len(values) > 0, "slot values must be a nonempty list")
        value = c.get(k)
        if not value:
            return False
        if isinstance(value, list):
            if not set(value).intersection(values):
                return False
        elif value not in values:
            return False
    return True


def feasible(groups, used):
    """Bipartite matching detects whether remaining slots can get distinct families."""
    owner = {}
    def assign(i, seen):
        for c in groups[i]:
            f = c["family"]
            if f in used or f in seen:
                continue
            seen.add(f)
            if f not in owner or assign(owner[f], seen):
                owner[f] = i
                return True
        return False
    return all(assign(i, set()) for i in range(len(groups)))


def choose(d, rule, seed, kind):
    validate(d)
    require(kind in ("discovery", "evaluation"), "unknown selection kind")
    require(isinstance(rule.get("slots"), list) and rule["slots"], "finite nonempty slot allocation required")
    names = [s.get("name") for s in rule["slots"]]
    require(all(names) and len(set(names)) == len(names), "slot names must be unique")
    ex, reserved, old = exposures(d), reservations(d), superseded(d)
    # Superseded originals stay recorded, openable, exposing and reserving, but are not newly selectable.
    pool = [
        c for c in d["cases"]
        if c.get("use", "research") == "research" and c.get("family") and c["family"] not in reserved
        and c["id"] not in old
    ]
    if kind == "evaluation":
        excluded = evaluation_usage(rule)
        pool = [c for c in pool if c["family"] not in excluded]
    within = population_families(rule)
    if within is not None:
        pool = [c for c in pool if c["family"] in within]
    population = sha(canonical(sorted([metadata(c) for c in pool], key=lambda x: x["id"])))
    groups = []
    for slot in rule["slots"]:
        def order(c):
            # A fixed seed and population produce the same draw on every Python platform.
            return (ex.get(c["family"], 0) if kind == "discovery" else 0, sha(canonical([str(seed), population, slot["name"], c["family"]])), sha(canonical([str(seed), slot["name"], c["id"]])))
        groups.append(sorted([c for c in pool if matches(c, slot)], key=order))
    require(feasible(groups, set()), "insufficient eligible distinct families for this allocation; no draw committed")
    used, chosen = set(), []
    for i, group in enumerate(groups):
        for c in group:
            if c["family"] not in used and feasible(groups[i + 1:], used | {c["family"]}):
                chosen.append(c)
                used.add(c["family"])
                break
        else:
            raise ValueError("allocation became infeasible")
    return chosen, population


def add_case(d, c):
    existing = validate(d)
    require(c["id"] not in existing, "ID already exists; originals cannot be overwritten")
    c = dict(c)
    require(not c.get("opened_outside_batches"), "record actual opening with open-case")
    c["original_sha256"] = sha(c["original"].encode())
    d["cases"].append(c)
    validate(d)


def select(d, rule, seed, kind, batch_id, before_sha):
    require(not any(b["id"] == batch_id for b in d["batches"]), "batch ID already exists; no redraw")
    created = now()
    if kind == "evaluation":
        validate_evaluation(rule, created)
        evaluation_usage(rule)
    selected, population = choose(d, rule, seed, kind)
    b = {"id": batch_id, "kind": kind, "state": "reserved", "created_at": created, "seed": str(seed),
         "rule": rule, "algorithm": algorithm_for(rule, kind), "collection_before_sha256": before_sha,
         "population_sha256": population, "superseded_excluded": sorted(superseded(d)), "selected": [dict(metadata(c), slot=s["name"]) for c, s in zip(selected, rule["slots"])]}
    d["batches"].append(b)
    return b


def algorithm_for(rule, kind):
    if population_families(rule) is not None:
        return POPULATION_EVALUATION_ALGORITHM if kind == "evaluation" else POPULATION_ALGORITHM
    return EVALUATION_ALGORITHM if kind == "evaluation" else ALGORITHM


def open_batch(d, batch_id):
    cases = validate(d)
    b = next(x for x in d["batches"] if x["id"] == batch_id)
    require(b["state"] != "closed", "closed batch: use open-case for further examination")
    if not b.get("opened_at"):
        if b["kind"] == "evaluation" and b.get("algorithm") not in CLAIM_SPECIFIC:
            ex = exposures(d)
            require(all(ex.get(x["family"], 0) == 0 for x in b["selected"]),
                    "historical reservation requires an unopened family")
        b["opened_at"] = now()
    b["state"] = "opened"
    return [cases[x["id"]] for x in b["selected"]]


def open_case(d, case_id, reason, *, commission=None, purpose=None, phase=None):
    c = validate(d)[case_id]
    require(bool(reason.strip()), "reason is required")
    opening = {"at": now(), "reason": reason}
    if commission is not None:
        use = {"commission": commission, "purpose": purpose or "examination"}
        if phase is not None:
            use["phase"] = phase
        validate_use(use)
        opening.update(use)
    else:
        require(purpose is None and phase is None, "usage detail requires --commission")
    c.setdefault("opened_outside_batches", []).append(opening)
    return c


def close_batch(d, batch_id, outcome):
    b = next(x for x in d["batches"] if x["id"] == batch_id)
    require(b["state"] != "closed", "batch already closed")
    require(outcome in ("completed", "failed", "withdrawn"), "invalid outcome")
    require(outcome == "withdrawn" or bool(b.get("opened_at")), "cannot complete or fail an unopened batch")
    b.update(state="closed", outcome=outcome, closed_at=now())
    return b


@contextlib.contextmanager
def locked(path):
    """Serialize bank mutations with an advisory exclusive flock on the collection file itself.

    No lock file is created or removed (1March03 repair: the working set must not need deletion).
    A held lock refuses at once (HOLD) rather than waiting. Because `save` replaces the file, a
    lock taken on a since-replaced inode is released and retaken on the current file; the
    compare-before-replace guard in `save` remains the final protection against lost updates."""
    require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1, "use a regular, unlinked collection file")
    while True:
        fd = os.open(path, os.O_RDONLY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            os.close(fd)
            raise ValueError("collection is locked by another bank operation; hold without overwrite")
        held, current = os.fstat(fd), path.stat()
        if (held.st_dev, held.st_ino) == (current.st_dev, current.st_ino):
            break
        fcntl.flock(fd, fcntl.LOCK_UN)
        os.close(fd)
    try:
        yield
    finally:
        fcntl.flock(fd, fcntl.LOCK_UN)
        os.close(fd)


def save(path, d, before):
    validate(d)
    require(path.read_bytes() == before, "collection changed during operation; hold without overwrite")
    raw = json.dumps(d, indent=2, ensure_ascii=False).encode() + b"\n"
    fd, tmp = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        require(path.read_bytes() == before, "collection changed before replacement")
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    require(path.read_bytes() == raw, "collection readback mismatch")
    return sha(raw)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("collection", type=Path)
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("validate")
    sub.add_parser("index", help="metadata only; no descriptions")
    p = sub.add_parser("usage", help="usage history without original descriptions")
    p.add_argument("--case")
    p = sub.add_parser("note-use", help="import documented uses without opening cases")
    p.add_argument("usage_json", type=Path)
    p = sub.add_parser("add"); p.add_argument("case_json", type=Path)
    p = sub.add_parser("select", help="reserve fixed draw; no descriptions")
    p.add_argument("--rule", type=Path, required=True); p.add_argument("--seed", required=True)
    p.add_argument("--kind", choices=["discovery", "evaluation"], required=True); p.add_argument("--batch", required=True)
    p = sub.add_parser("open-batch"); p.add_argument("batch")
    p = sub.add_parser("open-case"); p.add_argument("case_id"); p.add_argument("--reason", required=True)
    p.add_argument("--commission"); p.add_argument("--purpose"); p.add_argument("--phase")
    p = sub.add_parser("close-batch"); p.add_argument("batch"); p.add_argument("--outcome", choices=["completed", "failed", "withdrawn"], required=True)
    args = ap.parse_args()
    try:
        if args.command == "usage":
            result = usage_history(json.loads(args.collection.read_bytes()), args.case)
        elif args.command in ("validate", "index"):
            d = json.loads(args.collection.read_bytes()); validate(d)
            ex = exposures(d)
            result = {"status": "VALID", "cases": len(d["cases"]), "labelled_families": len({c["family"] for c in d["cases"] if c.get("family")}), "batches": len(d["batches"])}
            if args.command == "index":
                old = superseded(d)
                result["index"] = [dict(metadata(c), exposures=ex.get(c.get("family", "unclassified:" + c["id"]), 0), reserved=c.get("family") in reservations(d),
                                        **({"corrects": c["corrects"]} if "corrects" in c else {}), superseded_by=old.get(c["id"], [])) for c in d["cases"]]
        else:
            with locked(args.collection):
                before = args.collection.read_bytes(); d = json.loads(before); validate(d)
                if args.command == "add":
                    add_case(d, json.loads(args.case_json.read_bytes())); result = {"status": "ADDED"}
                elif args.command == "select":
                    result = select(d, json.loads(args.rule.read_bytes()), args.seed, args.kind, args.batch, sha(before))
                elif args.command == "open-batch": result = {"cases": open_batch(d, args.batch)}
                elif args.command == "open-case":
                    result = {"case": open_case(d, args.case_id, args.reason,
                                                commission=args.commission, purpose=args.purpose, phase=args.phase)}
                elif args.command == "note-use":
                    result = {"usage_notes_added": note_uses(d, json.loads(args.usage_json.read_bytes()))}
                else: result = close_batch(d, args.batch, args.outcome)
                after_hash = save(args.collection, d, before)
                result = {"collection_before_sha256": sha(before), "collection_after_sha256": after_hash, "result": result}
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except (ValueError, OSError, KeyError, StopIteration, TypeError) as exc:
        ap.exit(1, "HOLD: " + str(exc) + "\n")


if __name__ == "__main__":
    main()
