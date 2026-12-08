"""Portable case-bank ledger: snapshot export/restore/validate, branches, reconciliation.

A SNAPSHOT (schema CASCADELAB-BANK-SNAPSHOT-1) is one small JSON file that, together with the exact original
bank archive (551ec32b…), restores a working directory anywhere — no Mac, no network, no particular path:

  identities      archive / frozen collection / sampler / tests digests (checked against this Lab's pins)
  ledger          the complete hash-chained ledger (header + events); its head digest is the checkpoint
  collection      SHA-256 of the working collection plus a NON-NARRATIVE delta from the frozen original:
                  the sampler's batch records, and per changed case only its usage_notes /
                  opened_outside_batches (and key order).  Restoring re-serializes exactly as the sampler does
                  and must reproduce the recorded SHA-256 byte for byte, or the restore is refused.
  prereg_files    the immutable preregistration bytes (base64)
  protected       digests (only) of opened stages, reader packets and frozen records; their bytes travel
                  separately (`--protected-out`), at the access level of the bank, because they carry originals

Authority.  One designated writable ledger per active commission is authoritative ("main").  A snapshot handed
to an isolated agent and continued there is a BRANCH: it is never a new head until `reconcile` imports it into
the authoritative working directory.  Reconciliation requires a common base checkpoint inside the authoritative
history, keeps every exposure (including failed and conflicting attempts), flags duplicate family reservations /
openings, batch-ID and preregistration collisions, and never certifies mutual exclusion after the fact.  There is
no last-writer-wins: the authoritative collection only ever gains records.

Threat boundary: see workflow.py.  A snapshot's internal `content_sha256` detects accidental damage; tampering is
detected relative to a trusted checkpoint (`--trust HEAD`) recorded outside the snapshot.
"""
import json
import shutil
import tempfile
from pathlib import Path

from .. import BANK_ARCHIVE_SHA256, BANK_COLLECTION_SHA256, BANK_SAMPLER_SHA256, BANK_TESTS_SHA256, LAB_ID
from ..env import sha256_file
from . import workflow as w

SNAPSHOT = "CASCADELAB-BANK-SNAPSHOT-1"
MUTABLE_CASE_KEYS = ("usage_notes", "opened_outside_batches", "use")   # use: retirement (living bank)
ADDED_CASES = "added_cases.json"           # living bank: cases added after the frozen original (protected)
STATE_RANK = {"reserved": 0, "opened": 1, "closed": 2}


class SnapshotError(SystemExit):
    pass


# ------------------------------------------------------------------------------------- delta

def sampler_bytes(d):
    """Exactly how the original sampler's `save` serializes a collection."""
    return json.dumps(d, indent=2, ensure_ascii=False).encode() + b"\n"


def collection_delta(orig_raw, work_raw):
    if orig_raw == work_raw:
        return {"format": "identical-to-original", "cases": [], "batches": None}
    o, wk = json.loads(orig_raw), json.loads(work_raw)
    if list(o) != list(wk) or any(o[k] != wk[k] for k in o if k not in ("cases", "batches")):
        raise SnapshotError("working collection's top level differs from the original beyond cases/batches")
    if len(wk["cases"]) < len(o["cases"]) or [c["id"] for c in wk["cases"][:len(o["cases"])]] != \
            [c["id"] for c in o["cases"]]:
        raise SnapshotError("working collection removes or reorders original case records")
    appended = wk["cases"][len(o["cases"]):]       # living bank: added cases carry narratives -> protected file
    changed = []
    for i, (oc, wc) in enumerate(zip(o["cases"], wk["cases"])):
        if oc == wc:
            continue
        if oc["id"] != wc["id"]:
            raise SnapshotError(f"case order changed at index {i}")
        bad = [k for k in set(oc) | set(wc) if oc.get(k) != wc.get(k) and k not in MUTABLE_CASE_KEYS]
        gone = [k for k in oc if k not in wc]
        if bad or gone:
            raise SnapshotError(f"case {wc['id']}: frozen fields changed {sorted(bad + gone)}")
        changed.append({"index": i, "id": wc["id"], "key_order": list(wc),
                        "set": {k: wc[k] for k in MUTABLE_CASE_KEYS if k in wc and oc.get(k) != wc[k]}})
    out = {"format": "sampler-json-indent2", "cases": changed, "batches": wk["batches"]}
    if appended:
        out["appended"] = [{"id": c["id"], "sha256": w.sha_bytes(w.canon(c))} for c in appended]
    return out


def appended_cases(work_raw, orig_raw):
    return json.loads(work_raw)["cases"][len(json.loads(orig_raw)["cases"]):]


def apply_delta(orig_raw, delta, appended=None):
    if delta["format"] == "identical-to-original":
        return orig_raw
    o = json.loads(orig_raw)
    if delta.get("appended"):
        if appended is None:
            raise SnapshotError("this living bank has added cases; they travel with the protected artifacts "
                                "(restore/validate with --protected DIR)")
        if [{"id": c["id"], "sha256": w.sha_bytes(w.canon(c))} for c in appended] != delta["appended"]:
            raise SnapshotError("added cases in the protected artifacts do not match the snapshot")
    for ch in delta["cases"]:
        c = o["cases"][ch["index"]]
        if c["id"] != ch["id"] or not set(ch["set"]) <= set(MUTABLE_CASE_KEYS):
            raise SnapshotError(f"delta does not fit the original at case {ch['id']}")
        if set(ch["key_order"]) != set(c) | set(ch["set"]):
            raise SnapshotError(f"delta key order does not fit case {ch['id']}")
        o["cases"][ch["index"]] = {k: (ch["set"][k] if k in ch["set"] else c[k]) for k in ch["key_order"]}
    o["batches"] = delta["batches"]
    if delta.get("appended"):
        o["cases"] += appended
    return sampler_bytes(o)


# ----------------------------------------------------------------------------------- export

def _protected(wd, L):
    out = []
    for e in L["events"]:
        if e["event"] == "open_batch" and e.get("opened_file"):
            out.append({"kind": "opened_stage", "path": e["opened_file"], "sha256": e["stdout_sha256"]})
        elif e["event"] == "record":
            out.append({"kind": "record:" + e["record_kind"], "path": e["file"], "sha256": e["sha256"]})
        elif e["event"] == "history_evidence" and e.get("evidence_file"):
            out.append({"kind": "history_evidence", "path": e["evidence_file"], "sha256": e["evidence_sha256"]})
        elif e["event"] == "open_case" and e.get("shown_file"):
            out.append({"kind": "case_view", "path": e["shown_file"], "sha256": e["shown_sha256"]})
        elif e["event"] == "find" and e.get("shown_file"):                       # 1.2.0 reference shelf
            out.append({"kind": "shelf_view", "path": e["shown_file"], "sha256": e["shown_sha256"]})
        elif e["event"] in ("seal", "answers", "amend") and e.get("stored"):     # 1.2.0 sealed claims
            out.append({"kind": {"seal": "sealed_claim", "answers": "answers", "amend": "amendment"}[e["event"]],
                        "path": e["stored"], "sha256": e["stored_sha256"]})
        elif e["event"] == "migrated_from_v1":
            out.append({"kind": "v1_ledger", "path": e["v1_file"], "sha256": e["v1_sha256"]})
    seen, uniq = set(), []
    for x in out:                   # an opened stage regenerated by a second open-batch: keep the latest digest
        if x["path"] in seen:
            uniq = [y for y in uniq if y["path"] != x["path"]]
        seen.add(x["path"])
        uniq.append(x)
    return uniq


def _base(L):
    b = [e for e in L["events"] if e["event"] == "branch_from"]
    return {"base_head": b[-1]["base_head"], "base_seq": b[-1]["base_seq"]} if b else None


def export(wd, out, protected_out=None, handoff=False):
    """Write a snapshot of the working directory.  Read-only on WD, except `handoff=True`: the authoritative ledger
    MOVES — a `handoff` event is chained first, after which this WD refuses mutations and the restored copy is the
    designated writable ledger."""
    if handoff:
        with w._session(wd) as (wdd, L):
            w._append(wdd, L, "handoff", note="authority moves to the copy restored from the snapshot exported now")
    with w._locked(Path(wd).resolve()):
        wd = Path(wd).resolve()
        L = w._ledger(wd)
        w._require_chain(L)
        if w._journal(wd).exists():
            raise SnapshotError("a journal is pending; run `bank status`/any command to recover first")
        orig = (wd / "original" / "cases" / "collection.json").read_bytes()
        work = w._coll(wd).read_bytes()
        last = L["events"][-1]["collection_sha256"]
        if w.sha_bytes(work) != last:
            raise SnapshotError("working collection does not match the last ledger event (unrecorded change); "
                                "investigate before exporting")
        pre = {}
        for e in L["events"]:
            if e["event"] == "preregister":
                pre[e["stored"]] = w.encode_b64((wd / e["stored"]).read_bytes())
            elif e["event"] == "reconcile":
                for x in (e.get("branch_preregistrations") or {}).values():
                    if x.get("stored") and (wd / x["stored"]).exists():
                        pre[x["stored"]] = w.encode_b64((wd / x["stored"]).read_bytes())
        prot = _protected(wd, L)
        # 1.13.0: casebook definitions hold no narratives; they travel in the snapshot, like preregistrations
        cbf = {e["stored"]: w.encode_b64((wd / e["stored"]).read_bytes())
               for e in L["events"] if e["event"] in ("casebook", "survey") and e.get("stored")}
        S = {"schema": SNAPSHOT, "exported_by": LAB_ID, "exported_at": w.now(), "kind": L["kind"],
             "ledger_id": L["ledger_id"], "branch": L.get("branch", "main"), "base": _base(L),
             "identities": {k: L.get(k) for k in ("archive_sha256", "frozen_collection_sha256", "sampler_sha256",
                                                    "tests_sha256", "synthetic_n_cases")},
             "head": w.head(L), "seq": len(L["events"]) - 1,
             "unresolved": w.unresolved(L),
             "ledger": L, "collection": {"sha256": w.sha_bytes(work), "delta": collection_delta(orig, work)},
             "prereg_files": pre, "protected": prot, **({"casebook_files": cbf} if cbf else {}),
             "protected_note": "protected artifacts (originals, readings) are NOT in this file; they travel separately "
                               "at the access level of the bank"}
        if L.get("NOTICE"):
            S = {"NOTICE": L["NOTICE"]} | S
        S["content_sha256"] = w.sha_bytes(w.canon({k: v for k, v in S.items() if k != "content_sha256"}))
        w.atomic_write(Path(out), json.dumps(S, indent=1, ensure_ascii=False).encode())
        if protected_out:
            po = Path(protected_out)
            po.mkdir(parents=True, exist_ok=True)
            man = []
            for x in prot:
                src = wd / x["path"]
                if src.exists():
                    dst = po / x["path"]
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(src, dst)
                    man.append(dict(x, present=w.sha_bytes(src.read_bytes()) == x["sha256"]))
                else:
                    man.append(dict(x, present=False))
            added = appended_cases(work, orig)
            if added:
                (po / ADDED_CASES).write_text(json.dumps(added, ensure_ascii=False, indent=1))
            (po / "PROTECTED_MANIFEST.json").write_text(json.dumps({"head": S["head"], "items": man,
                                                                    "added_cases": len(added)}, indent=1))
    return {"snapshot": str(out), "head": S["head"], "seq": S["seq"], "content_sha256": S["content_sha256"],
            "kind": S["kind"], "branch": S["branch"], "protected_items": len(prot)}


def checkpoint(wd):
    """The values to record OUTSIDE the ledger (e.g. in the commission return) as a trusted anchor."""
    wd = Path(wd).resolve()
    L = json.loads((wd / "LEDGER.json").read_text())
    v = w.verify_chain(L)
    return {"ledger_id": L.get("ledger_id"), "kind": L.get("kind"), "branch": L.get("branch"), "head": v["head"],
            "seq": v["seq"], "chain_ok": v["ok"], "collection_sha256": sha256_file(w._coll(wd))}


# ---------------------------------------------------------------------------------- restore

def load_snapshot(path, trust=None):
    S = json.loads(Path(path).read_text())
    if S.get("schema") != SNAPSHOT:
        raise SnapshotError(f"not a {SNAPSHOT} file")
    if S.get("content_sha256") != w.sha_bytes(w.canon({k: v for k, v in S.items() if k != "content_sha256"})):
        raise SnapshotError("snapshot content does not match its content_sha256 (damaged or edited)")
    L = S["ledger"]
    v = w.verify_chain(L, trust)
    if not v["ok"]:
        raise SnapshotError("snapshot ledger does not verify: " + "; ".join(v["problems"][:5]))
    if v["head"] != S["head"]:
        raise SnapshotError("snapshot head does not match its ledger")
    ids = {k: L.get(k) for k in S["identities"]}
    if ids != S["identities"] or L["ledger_id"] != S["ledger_id"] or L["kind"] != S["kind"]:
        raise SnapshotError("snapshot identities disagree with its ledger header")
    if S["kind"] == "real":
        want = {"archive_sha256": BANK_ARCHIVE_SHA256, "frozen_collection_sha256": BANK_COLLECTION_SHA256,
                "sampler_sha256": BANK_SAMPLER_SHA256, "tests_sha256": BANK_TESTS_SHA256}
        bad = [k for k, x in want.items() if S["identities"].get(k) != x]
        if bad:
            raise SnapshotError(f"population/sampler identity mismatch with this Lab's pins: {bad}")
    elif S["kind"] == "SYNTHETIC":
        if S["identities"].get("sampler_sha256") != BANK_SAMPLER_SHA256:
            raise SnapshotError("sampler identity mismatch")
    else:
        raise SnapshotError("unknown ledger kind")
    if w.unresolved(L) != S["unresolved"]:
        raise SnapshotError("snapshot's unresolved list differs from the code-derived list")
    derived = {"base": _base(L), "seq": len(L["events"]) - 1, "branch": L.get("branch", "main")}
    bad = [k for k, x in derived.items() if S.get(k) != x]
    if bad:
        raise SnapshotError(f"snapshot fields {bad} disagree with its chained ledger (they are derived, never trusted)")
    return S, v


def restore(snapshot, new_wd, archive=None, trust=None, branch=None, protected=None, _event=True):
    """Restore a snapshot into an EMPTY directory and verify it byte for byte.  `branch`: start an isolated branch
    (recorded as `branch_from` with the snapshot head as base).  Appends a `restored` event (history up to the
    snapshot head is unchanged; that head stays an ancestor, so earlier checkpoints still verify)."""
    S, v = load_snapshot(snapshot, trust)
    if branch:
        w.check_branch_name(branch)
    final = Path(new_wd).resolve()
    if final.exists() and any(final.iterdir()):
        raise SnapshotError(f"{final} is not empty")
    final.parent.mkdir(parents=True, exist_ok=True)
    # built in a temporary sibling and renamed into place only when complete (a killed restore leaves no usable copy)
    wd = Path(tempfile.mkdtemp(prefix=f".{final.name}.restoring-", dir=final.parent))
    try:
        if S["kind"] == "real":
            w.extract_original(wd, archive)
        else:
            got = w.build_synthetic_original(wd, S["identities"]["synthetic_n_cases"], archive)
            if got != S["identities"]["frozen_collection_sha256"]:
                raise SnapshotError("synthetic original could not be reproduced")
        orig = (wd / "original" / "cases" / "collection.json").read_bytes()
        added = None
        if S["collection"]["delta"].get("appended") and protected and (Path(protected) / ADDED_CASES).exists():
            added = json.loads((Path(protected) / ADDED_CASES).read_text())
        work = apply_delta(orig, S["collection"]["delta"], added)
        if w.sha_bytes(work) != S["collection"]["sha256"]:
            raise SnapshotError("restored collection does not reproduce the recorded SHA-256")
        L = S["ledger"]
        if L["events"] and L["events"][-1]["collection_sha256"] != S["collection"]["sha256"]:
            raise SnapshotError("snapshot collection does not match the ledger head's collection digest")
        (wd / "working").mkdir()
        (wd / "working" / "collection.json").write_bytes(work)
        want = {}
        for e in L["events"]:
            if e["event"] == "preregister":
                want[e["stored"]] = (e["file_sha256"], e["prereg_id"])
            elif e["event"] == "reconcile":
                for pid, x in (e.get("branch_preregistrations") or {}).items():
                    if x.get("stored"):
                        want[x["stored"]] = (x["file_sha256"], pid)
        for stored, (digest, pid) in want.items():
            raw = w.decode_b64(S["prereg_files"].get(stored, ""))
            if w.sha_bytes(raw) != digest:
                raise SnapshotError(f"preregistration bytes for {pid} ({stored}) do not match the ledger")
            p = wd / stored
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(raw)
            w._readonly(p)
        for e in L["events"]:          # 1.13.0: casebook definitions and survey orders, checked against the ledger
            if e["event"] in ("casebook", "survey") and e.get("stored"):
                raw = w.decode_b64(S.get("casebook_files", {}).get(e["stored"], ""))
                if w.sha_bytes(raw) != e.get("definition_sha256", e.get("order_sha256")):
                    raise SnapshotError(f"{e['event']} file {e['stored']} does not match the ledger")
                p = wd / e["stored"]
                if not p.exists():
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_bytes(raw)
                    w._readonly(p)
        prot_ok = None
        if protected:
            prot_ok = []
            for x in S["protected"]:
                src = Path(protected) / x["path"]
                ok = src.exists() and w.sha_bytes(src.read_bytes()) == x["sha256"]
                if ok:
                    dst = wd / x["path"]
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(src, dst)
                    if not x["kind"] == "opened_stage":
                        w._readonly(dst)
                prot_ok.append({"path": x["path"], "restored": ok})
        val = w._require_ok(w._run_sampler(wd, "validate"), "restore validate")
        w._save_ledger(wd, L)
        res = {"wd": str(wd), "head_restored": S["head"], "seq": S["seq"], "kind": S["kind"], "chain": v,
               "validate": val["stdout"].strip()[-200:], "protected": prot_ok}
        if _event:
            L = w._ledger(wd)
            e = w._append(wd, L, "restored", from_head=S["head"], from_seq=S["seq"],
                          snapshot_content_sha256=S["content_sha256"], trust=trust,
                          anchored_through=v.get("anchored_through"), protected_restored=prot_ok is not None)
            last = S["ledger"]["events"][-1]["event"] if S["ledger"]["events"] else None
            if branch:
                L["branch"] = branch
                e = w._append(wd, L, "branch_from", base_head=S["head"], base_seq=S["seq"], branch=branch)
            elif last != "handoff" and S["branch"] == "main":
                # CL-03 recheck I3: only a snapshot exported with --handoff carries the authority to write as main;
                # any other copy of main is a read-only reference (use --branch to work on it in isolation)
                e = w._append(wd, L, "reference_copy", note="restored from a snapshot that was not handed off: read-only "
                                                            "reference copy (use --branch NAME for isolated work)")
            res["head"] = e["hash"]
            res["authority"] = ("writable main (this snapshot was handed off to you; restore it ONCE — a second "
                                "restore would duplicate authority, which reconcile reports)"
                                if not branch and last == "handoff" else
                                f"branch {branch} (not a head until reconciled)" if branch else "read-only reference copy")
        if final.exists():
            final.rmdir()
        wd.rename(final)
        res["wd"] = str(final)
        if S.get("NOTICE"):
            res["NOTICE"] = S["NOTICE"]
        return res
    except BaseException:
        shutil.rmtree(wd, ignore_errors=True)
        raise


def validate_snapshot(snapshot, archive=None, trust=None, protected=None):
    """Full restore into a temporary directory (nothing kept): identity, chain, byte reproduction, sampler."""
    with tempfile.TemporaryDirectory() as td:
        r = restore(snapshot, Path(td) / "wd", archive=archive, trust=trust, protected=protected, _event=False)
        st = w.status(Path(td) / "wd", trust)
    S = json.loads(Path(snapshot).read_text())
    au = st.get("authority")
    if au and au.startswith("HANDED OFF"):
        au = "handed off from its previous location: `bank restore` makes the restored copy the writable ledger"
    return {"ok": st["ok"], "authority": au, "kind": S["kind"], "ledger_id": S["ledger_id"], "branch": S["branch"], "base": S["base"],
            "head": S["head"], "seq": S["seq"], "chain": r["chain"], "unresolved": st["unresolved"],
            "batches": st["batches"], "excluded_families": st["excluded_families"],
            **({"NOTICE": S["NOTICE"]} if S.get("NOTICE") else {})}


# -------------------------------------------------------------------------------- reconcile

def _families(events):
    """(family, batch, how) for every reservation/opening recorded in a list of events."""
    sel, out = {}, []
    for e in events:
        if e["event"] == "select" and e.get("exit") == 0:
            for x in e.get("selected", []):
                sel.setdefault(e["batch"], set()).add(x["family"])
                out.append((x["family"], e["batch"], "reserved"))
        elif e["event"] == "open_batch" and e.get("exit") == 0:
            out += [(f, e["batch"], "opened") for f in sel.get(e["batch"], ())]
        elif e["event"] == "recovered_interrupted":
            for b in e.get("changes", {}).get("new_batches", []) + e.get("changes", {}).get("changed_batches", []):
                out += [(f, b["batch"], "opened" if b.get("opened_at") else "reserved") for f in b.get("families", [])]
        elif e["event"] == "reconcile":
            out += [(f, b, "opened") for f, b in e.get("family_batches_exposed", [])]
            out += [(f, b, "reserved") for f, b in e.get("family_batches_reserved", [])]
    return out


def reconcile(wd, snapshot, trust=None):
    """Import a branch (or stale copy) snapshot into the AUTHORITATIVE working directory."""
    S, _ = load_snapshot(snapshot, trust)
    with w._session(wd) as (wd, L):
        if S["ledger_id"] != L["ledger_id"] or S["kind"] != L["kind"]:
            raise SnapshotError("snapshot belongs to a different ledger lineage; it cannot be reconciled here")
        if S["head"] in w.state(L)["reconciled_heads"]:
            return {"status": "already reconciled", "branch_head": S["head"]}
        mine = {e["hash"]: e["seq"] for e in L["events"]}
        be = S["ledger"]["events"]
        if S["base"]:
            base_seq, base_head = S["base"]["base_seq"], S["base"]["base_head"]
            if mine.get(base_head) != base_seq:
                raise SnapshotError("the branch's base checkpoint is not in the authoritative history "
                                    "(missing or untrusted parent); reconcile it into the ledger it was cut from")
        else:                                 # a copy that never declared a branch: longest common prefix
            base_seq = -1
            for i, e in enumerate(be):
                if i < len(L["events"]) and L["events"][i]["hash"] == e["hash"]:
                    base_seq = i
                else:
                    break
            if base_seq < 0:
                raise SnapshotError("no common checkpoint with the authoritative history")
            base_head = be[base_seq]["hash"]
        already = w.state(L)["reconciled_event_hashes"]
        new = [e for e in be[base_seq + 1:] if e["hash"] not in mine and e["hash"] not in already]
        if not [e for e in new if e["event"] not in ("restored", "branch_from")]:
            return {"status": "stale or empty: nothing new after the common checkpoint", "base_seq": base_seq}
        main_after = L["events"][base_seq + 1:]
        bf, mf = _families(new), _families(main_after)
        # openings of batches reserved BEFORE the cut: their families come from the branch's own batch record
        bcoll = {b["id"]: b for b in json.loads(apply_delta((wd / "original" / "cases" / "collection.json").read_bytes(),
                                                            S["collection"]["delta"]))["batches"]}
        known_b = {b for _, b, _ in bf}
        for e in new:
            if e["event"] == "open_batch" and e.get("exit") == 0 and e["batch"] not in known_b and e["batch"] in bcoll:
                bf += [(x["family"], e["batch"], "opened") for x in bcoll[e["batch"]]["selected"]]
        conflicts = []
        mfam = {}
        for f, b, how in mf:
            mfam.setdefault(f, []).append((b, how))
        for f, b, how in bf:
            for mb, mhow in mfam.get(f, []):
                if mb != b:
                    conflicts.append({"kind": "duplicate_family_" + ("open" if "opened" in (how, mhow) else "reservation"),
                                      "family": f, "batches": sorted({b, mb}),
                                      "note": "isolated draws chose the same family; independence between these "
                                              "batches is compromised — treat conservatively"})
        mine_handoffs = {e.get("from_head") for e in L["events"] if e["event"] == "restored"}
        if S["branch"] == "main" and any(e["event"] == "restored" and e.get("from_head") in mine_handoffs for e in new):
            conflicts.append({"kind": "duplicate_authority", "batches": sorted({b for _, b, _ in bf}),
                              "note": "this copy was restored from the same handed-off snapshot as the authoritative "
                                      "ledger: two writable mains existed; every exposure is kept, independence "
                                      "between their batches is compromised"})
        s = w.state(L)
        bpre = {e["prereg_id"]: e for e in new if e["event"] == "preregister"}
        for pid, e in bpre.items():
            others = ([s["preregistrations"][pid]["file_sha256"]] if pid in s["preregistrations"] else []) + \
                     [x["file_sha256"] for x in s["reconciled_preregs"].get(pid, [])]
            if any(o != e["file_sha256"] for o in others):
                conflicts.append({"kind": "prereg_id_collision", "prereg_id": pid, "batches": [e["batch_id"]],
                                  "note": "the same preregistration ID was registered with different bytes elsewhere; "
                                          "both are kept"})
        # merge the collections: the authoritative one only gains records
        orig = (wd / "original" / "cases" / "collection.json").read_bytes()
        braw = apply_delta(orig, S["collection"]["delta"])
        if w.sha_bytes(braw) != S["collection"]["sha256"]:
            raise SnapshotError("branch collection could not be reproduced")
        M, B = json.loads(w._coll(wd).read_bytes()), json.loads(braw)
        mb = {b["id"]: i for i, b in enumerate(M["batches"])}
        collided, added, advanced = [], [], []
        for b in B["batches"]:
            if b["id"] not in mb:
                M["batches"].append(b)
                added.append(b["id"])
                continue
            m = M["batches"][mb[b["id"]]]
            if m == b:
                continue
            same = all(m.get(k) == b.get(k) for k in ("created_at", "seed", "kind", "selected", "rule", "algorithm"))
            if same and STATE_RANK[b["state"]] >= STATE_RANK[m["state"]] and \
                    (m.get("opened_at") in (None, b.get("opened_at"))):
                M["batches"][mb[b["id"]]] = b
                advanced.append(b["id"])
            elif same and STATE_RANK[b["state"]] < STATE_RANK[m["state"]]:
                continue
            else:
                collided.append(b)
                conflicts.append({"kind": "batch_id_collision", "batch": b["id"], "batches": [b["id"]],
                                  "note": "different draws under one batch ID; the authoritative record is kept, "
                                          "the branch record is preserved in this event and its openings are "
                                          "noted as uses"})
        notes_added = 0
        for mc, bc in zip(M["cases"], B["cases"]):
            if mc["id"] != bc["id"]:
                raise SnapshotError("case order differs between collections")
            for k in MUTABLE_CASE_KEYS:
                extra = [x for x in bc.get(k, []) if x not in mc.get(k, [])]
                if extra:
                    mc.setdefault(k, []).extend(extra)
                    notes_added += len(extra)
        uses = []
        for b in collided:
            if b.get("opened_at"):
                uses += [{"case_id": x["id"], "original_sha256": x["original_sha256"],
                          "commission": b["rule"].get("commission") or f"branch {S['branch']}",
                          "purpose": f"opened in branch {S['branch']} batch {b['id']} (batch-ID collision on reconcile)",
                          "phase": "reconciled-branch", "reference": f"branch head {S['head']}"} for x in b["selected"]]
        merged = sampler_bytes(M)

        def action():
            tmp = wd / "working" / ".reconcile_candidate.json"
            tmp.write_bytes(merged)
            v = w._run_sampler(wd, "validate", collection=tmp)
            if v["exit"] != 0:
                tmp.unlink()
                return {"exit": v["exit"], "stderr": v["stderr"]}
            w.atomic_write(w._coll(wd), merged)
            tmp.unlink()
            r = {"exit": 0, "stderr": ""}
            if uses:
                up = Path("working") / f"reconcile_uses_{S['head'][:16]}.json"
                (wd / up).write_text(json.dumps(uses, indent=1))
                r = w._run_sampler(wd, "note-use", str(wd / up))
            return r

        exposed = sorted({(f, b) for f, b, how in bf if how == "opened"})
        reserved = sorted({(f, b) for f, b, how in bf if how == "reserved"} - {(f, b) for f, b in exposed})
        bdir = Path("prereg") / f"branch-{w.check_branch_name(S['branch']) if S['branch'] != 'main' else 'copy'}-{S['head'][:12]}"
        r, e = w._journalled(wd, L, "reconcile", ("reconcile", S["branch"], S["head"]), action, lambda r: {
            "exit": r["exit"], "stderr": r["stderr"][-400:], "from_branch": S["branch"], "branch_head": S["head"],
            "branch_seq": S["seq"], "base_seq": base_seq, "base_head": base_head,
            "snapshot_content_sha256": S["content_sha256"], "branch_events": new,
            "batches_added": added, "batches_advanced": advanced,
            "collided_branch_batches": collided, "usage_notes_merged": notes_added, "collision_uses_noted": len(uses),
            "families_exposed": sorted({f for f, _ in exposed}), "families_reserved": sorted({f for f, _ in reserved}),
            "family_batches_exposed": [list(x) for x in exposed], "family_batches_reserved": [list(x) for x in reserved],
            "conflicts": conflicts,
            "mutual_exclusion": "NOT certified: isolated branches could not see each other's reservations",
            "branch_preregistrations": {pid: {"file_sha256": x["file_sha256"], "batch_id": x["batch_id"],
                                              "role": x.get("role"), "participant_id": x.get("participant_id"),
                                              "stored": str(bdir / Path(x["stored"]).name)}
                                        for pid, x in bpre.items()}}, families={f for f, _, _ in bf})
        if r["exit"] != 0:
            raise SnapshotError("merged collection refused by the original sampler: " + r["stderr"][-300:])
        for pid, x in bpre.items():
            raw = w.decode_b64(S["prereg_files"][x["stored"]])
            p = wd / bdir / Path(x["stored"]).name
            p.parent.mkdir(parents=True, exist_ok=True)
            if not p.exists():
                p.write_bytes(raw)
                w._readonly(p)
    return {"status": "reconciled", "seq": e["seq"], "head": e["hash"], "from_branch": S["branch"],
            "base_seq": base_seq, "events_imported": len(new), "batches_added": added, "batches_advanced": advanced,
            "conflicts": conflicts, "mutual_exclusion": e["mutual_exclusion"]}
