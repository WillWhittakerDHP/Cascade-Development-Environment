# Case-bank ledger: where it lives (not here)

This repository intentionally contains **no ledger state**: no snapshots, `LEDGER.json`, opened stages, reader
packets or bank archive. Exposure records and narratives must not live in material every agent can clone. A private
repository is not per-file access control.

## The protected store (Owner-controlled, independent of the Mac)

- **Location:** the Owner's Google Drive folder **"Cascade Protected Ledger Store (restricted)"** (created in CL-04,
  2026-12-01; inherited permissions disabled; owner-only access). Only the Owner grants access to it.
- **`CURRENT_HEAD.txt`** in that folder is the external trust anchor: current head digest, current snapshot filename,
  and who (if anyone) holds the writable ledger. The hash chain inside a snapshot cannot authenticate a wholly
  rehashed forgery; this externally kept head can. Only the Owner edits it.
- **Contents to keep there:** the exact bank archive `Cascade_Gen9_Case_Bank_Companion.zip` (`551ec32b…`), every
  returned snapshot (immutable; never overwritten), and `CURRENT_HEAD.txt`.
- **Current state (CL-04):** the CL-03 initial real snapshot `CascadeBank_Ledger_REAL_2026-12-01_1b2a495d0637.json`,
  head `1b2a495d0637e1529a5a7738497c4135916ae048853fc58c4f7f7cd091f1e769`, and the bank archive have **not yet been
  placed** in the folder. Until they are, the real ledger is wherever the Owner kept the CL-03 return. No reset:
  continue from that snapshot.

## One writable lineage: check out, work, return

1. **Check out (Owner or coordinator):** set `writer:` in `CURRENT_HEAD.txt` to the commission/participant and UTC
   time, then give that session the bank archive and the current snapshot (attach both to the session; a session with
   the Drive connector may instead download them — small JSON only in practice).
2. **Restore once** (session):
   ```sh
   python3 -I -B CascadeLab/bin/cascadelab bank restore SNAPSHOT.json "$CASCADE_HOME/bank" \
       --archive Cascade_Gen9_Case_Bank_Companion.zip --trust <head from CURRENT_HEAD.txt>
   ```
   A wrong or stale head is refused (`trusted checkpoint is not in this history`); an edited snapshot is refused
   (`does not match its content_sha256`). A handed-off snapshot becomes the one writable ledger; a copy exported
   without `--handoff` restores read-only (add `--branch NAME` to work on it in isolation).
3. **Return:** `bank export "$CASCADE_HOME/bank" NEXT.json --handoff`, then `bank validate-snapshot NEXT.json`; send
   `NEXT.json` back (session file or Drive upload) and put its printed `head` in the commission return.
4. **Check in (Owner):** add `NEXT.json` to the folder, update `CURRENT_HEAD.txt` (new head, new filename,
   `writer: none`). The old snapshot stays.

The tool cannot stop one handoff being restored twice. If it is and both copies draw, `bank reconcile` reports
`duplicate_authority` and duplicate reservations; every exposure is kept, but independence is qualified. The
`writer:` line is what prevents it. Participant IDs are declarations, not authentication.

**Isolated agents** (several investigators at once): give each a read-only base snapshot and `bank branch`; reconcile
every branch into the writable ledger (`bank reconcile`). Collision flags preserve exposures; they do not guarantee
mutual exclusion. See `CascadeLab/docs/PORTABLE_LEDGER.md`.

**Blinded readers** get `bank reader-packet` output only (original records + neutral questions), never this folder.

## What is demonstrated, and what is not

- Demonstrated on **synthetic** ledgers only (CL-03 acceptance sessions; CL-04 two-context test in
  `COMMISSIONS/CL-04/CLOSEOUT.md`): handoff/restore, refusal of a wrong head and of an edited snapshot, old copy
  refusing mutation after handoff, branch/reconcile, `duplicate_authority` on a double restore.
- **Not** demonstrated: that the real snapshot is retrievable from the store (it is not there yet). A synthetic test is
  not evidence of the real store's accessibility.
- The three history gaps (D1/D2 opened, refuted recorder draws; D3's frozen registration/reservations; the Mac history
  after 2026-11-18) remain open. Every real draw is exploratory; never call a new challenge D3 or open a potentially
  reserved D3 narrative. If a maintained `collection.json` is supplied, use `bank history-evidence` and a *different*
  participant's `review-retirement`, as `PORTABLE_LEDGER.md` documents; never invent selections.
