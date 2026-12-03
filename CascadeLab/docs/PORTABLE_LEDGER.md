# Portable case-bank ledger (CL-03)

> **Since the remote service (2026-12-03):** the authoritative writer is the private Cascade-Case-Bank service,
> and researchers draw with `bank draw` ([REMOTE_BANK.md](REMOTE_BANK.md)). This manual covers the local tools that
> remain for historical reproduction, maintenance, recovery and returned branches. Handing the ledger to the next
> commission is no longer an ordinary step.

One authoritative writable ledger per active commission, carried between sessions as one small snapshot file.
No Mac, no network, no particular path. The original sampler (`9f354e50…`) still does every selection, opening,
closing and usage import. Nothing here re-implements it.

## What a snapshot is

`bank export WD OUT.json` writes **CASCADELAB-BANK-SNAPSHOT-1**, typically under 100 KB:

- **The ledger.** The header plus hash-chained events. The chain head is the *checkpoint*.
- **A non-narrative delta of the working collection.** It holds the sampler's batch records, plus each changed case's
  `usage_notes` and `opened_outside_batches`. A restore re-serializes exactly as the sampler does and must reproduce
  the recorded SHA-256 byte for byte.
- **Preregistration bytes**, including those imported from reconciled branches.
- **Digests only** of protected artifacts: opened stages, reader packets, frozen records and history evidence. Their
  bytes carry originals and travel separately: `--protected-out DIR`, then `restore --protected DIR`. They keep the
  bank's own access level.

`base`, `seq`, `branch` and `unresolved` are *derived* from the chained ledger and checked on load. `NOTICE` is
derived from the hashed `kind`. A SYNTHETIC ledger cannot pass as real, and the reverse also fails.

## Commands

| purpose | command |
|---|---|
| start the real ledger once (done: see the CL-03 return) | `bank init WD` → `bank import-history WD` |
| record a checkpoint outside the ledger | `bank checkpoint WD` (keep `head` in the commission return) |
| hand the authoritative ledger to the next session | `bank export WD OUT.json --handoff` (WD becomes read-only) |
| continue it anywhere | `bank restore OUT.json NEWWD --trust HEAD` (one command; needs the exact bank archive). Restore a handed-off snapshot **once** |
| look at a ledger without authority | `bank restore SNAP.json REFWD` on a snapshot exported without `--handoff`: a read-only reference copy |
| check a snapshot without restoring | `bank validate-snapshot OUT.json [--trust HEAD]` |
| give an isolated agent its own copy | `bank export WD base.json` → agent: `bank branch base.json WD2 --branch critic-1` |
| bring the branch back | agent: `bank export WD2 critic.json` → coordinator: `bank reconcile WD critic.json` |
| see everything | `bank status WD [--trust HEAD]` (no narratives) |

Only a `--handoff` snapshot restores as writable main. Any other snapshot restores as a read-only reference copy
(a `reference_copy` event is appended and mutation is refused); restore it with `--branch NAME` to work on it in
isolation. The Lab cannot stop the same handed-off file being restored twice; if both copies draw, `reconcile`
reports `duplicate_authority` and keeps every exposure.

Restores are built in a hidden sibling directory and renamed into place only when complete, so a killed restore
leaves no usable copy behind. Any mutation is refused when one of the following holds:
- the working collection differs from the last ledger state (a sync rollback, a stale copy or another writer);
- a journal is pending (the next command records what actually happened);
- the WD was handed off;
- the chain does not verify.

## Concurrency and isolation

- **One host:** commands serialize on `.ledger.lock`, and the sampler keeps its own non-blocking lock. Reserve distinct
  families *before* opening: an unclosed batch's families are never drawn again.
- **Isolated agents:** prefer central draws in the authoritative WD plus reader packets. If an agent must draw alone,
  give it a branch. `reconcile` does the following:
  - It requires the branch's base checkpoint inside the authoritative history and the same ledger lineage.
  - It imports every branch event verbatim (failed and recovered attempts included).
  - It merges sampler records. The authoritative collection only gains records: a batch-ID collision keeps both, the
    branch's openings become uses, and nothing is ever last-writer-wins.
  - It flags `duplicate_family_reservation/open`, `batch_id_collision` and `prereg_id_collision`.
  - It reports **"mutual exclusion NOT certified"**.
  - Re-reconciling the same branch, or an older copy of it, is a no-op.
- A branch of a branch is reconciled into its parent first.

## Threat boundary

- The chain detects any change relative to a checkpoint recorded elsewhere.
- It cannot detect a consistently re-hashed forgery of the whole file without that anchor (`--trust`).
- Participant IDs are declarations, not authentication.
- The Lab cannot judge whether questions are neutral or a reading faithful. Record-first is only an ordering check
  of frozen records.

## History that is still missing

The real snapshot keeps three unresolved items, and they are fixed in code:
- D1/D2 recorder draws;
- the D3 registration and reservations (PA-F01);
- the maintained Mac history after the 2026-11-18 freeze.

Until they are resolved, every label is `exploratory`. Even after reconciliation, labels never say fresh or unseen:
claim-relative independence must be established for the specific claim.

**One-time migration of the Mac history (when available):**
1. Copy the maintained `collection.json`. It contains narratives, so keep it at the bank's access level.
2. Run `bank history-evidence WD MAC_COLLECTION.json --item "maintained Mac ledger after 2026-11-18 freeze"
   --participant P --source-label mac-YYYY-MM-DD`. This derives metadata-only evidence after the original sampler
   validates the file. Opened batches and outside openings become uses through `note-use`. Reserved-unopened families
   are excluded without inventing a use.
3. A *different* participant reviews it: `bank review-retirement WD --item … --evidence-seq N --participant Q
   --note "what was compared"`.

D1/D2/D3 records arrive the same way if they come as a maintained collection. Exact selection files of another
shape need a small converter (docket X-14). Never invent them.

**Older CL-02 working directories:** `bank migrate WD` once. The v1 events, imports and exclusions are kept verbatim.

## Draws by role (entitlement, not quota)

- **Registration.** Every preregistration names `role` (lead, investigator, subagent, critic, reviewer, reader,
  coordinator, other), `participant_id` and `purpose`. A repair adds `repair_of` and `regressions`.
- **Batch size.** Default 4–5 families spanning domains per batch: `bank rule WD --families 5 --seed S` reads only
  the metadata index.
- **Reader packets.** `bank reader-packet WD BATCH --questions Q.json --participant R --out DIR` writes the opened
  originals (id, hash, text) and the neutral questions. Nothing else: no family or domain metadata, no claims,
  encodings or answers.
- **Record-first.** Freeze with `bank record WD BATCH --kind reading|formalization|comparison|supply|regression|outcome`.
  `status` shows whether the reading preceded the formalization.

Worked synthetic run: `examples/ledger_demo/run_demo.sh OUT` (transcript in the CL-03 evidence).
