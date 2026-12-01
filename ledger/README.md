# Case-bank ledger: where it lives (not here)

This repository intentionally contains **no ledger state**: no snapshots, `LEDGER.json`, opened stages, reader
packets or bank archive. Exposure records and narratives must not live in material every agent can clone.

- **The authoritative ledger** is the latest snapshot file the Owner hands to a commission (Owner-controlled storage:
  for example a restricted Drive folder, or a direct file handoff). The CL-03 initial real snapshot is
  `CascadeBank_Ledger_REAL_2026-12-01_1b2a495d0637.json`, checkpoint (head)
  `1b2a495d0637e1529a5a7738497c4135916ae048853fc58c4f7f7cd091f1e769`.
- **To use it:** the session needs the exact bank archive `Cascade_Gen9_Case_Bank_Companion.zip` (`551ec32b…`) and
  that snapshot, both supplied separately. Then run:
  ```sh
  python3 -I -B CascadeLab/bin/cascadelab bank restore SNAPSHOT.json "$CASCADE_HOME/bank" \
      --archive Cascade_Gen9_Case_Bank_Companion.zip --trust <head>
  ```
  Restore a handed-off snapshot **once**: it becomes the one writable ledger. A snapshot exported without
  `--handoff` restores only as a read-only reference copy; add `--branch NAME` to work on it in isolation. If one
  handoff is restored twice and both copies draw, `bank reconcile` reports `duplicate_authority`.
- **To hand it on:** `bank export "$CASCADE_HOME/bank" NEXT.json --handoff`. Record the printed `head` in the
  commission return.
- **Isolated agents:** `bank branch` / `bank reconcile`; see `CascadeLab/docs/PORTABLE_LEDGER.md`.

The three history gaps (D1/D2, D3, the Mac history after 2026-11-18) remain open. Every draw is exploratory.
