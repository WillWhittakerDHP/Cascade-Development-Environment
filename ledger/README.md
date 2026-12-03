# Case bank and exposure ledger

Researchers draw from the Gen 9 case bank remotely:

```sh
. scripts/env.sh
cascadelab bank draw --investigation ID --participant P --role R --question "…" --families 5
```

In a Claude Code session, attach the private repository `WillWhittakerDHP/Cascade-Case-Bank-Desk` first. The draw happens in the private case-bank service:
1. The original sampler (`9f354e50…`) selects from the frozen population (`99b12c53…`).
2. The exposure is recorded in the authoritative ledger.
3. Only then are the selected original narratives delivered, as a reader packet, to `$CASCADE_HOME/bank-draws/`.

[Remote draws](../CascadeLab/docs/REMOTE_BANK.md) explains requests, retrieval, qualifications and independent draws. [Phase A advice](../GUIDANCE/PHASE_A.md#explore-with-independent-case-bank-draws) explains how draws support exploration and discovery. They are strongly encouraged in Phase A and remain useful in Phase B.

Case narratives, opened stages, reader packets and real ledger state are protected material. They stay out of this public repository, its releases and its workflow logs.

## Where the material lives

The private repository **Cascade-Case-Bank** (Owner only) is the operational home of:
- the companion archive;
- the original sampler and its tests;
- the authoritative ledger and its history;
- the migrated exposure evidence;
- the service itself.

Its git history is the ledger's recoverable history. Researchers never need it: the **Cascade-Case-Bank-Desk** repository carries requests and deliveries only.

The Google Drive folder **Cascade Protected Ledger Store (restricted)** keeps the frozen companion `Cascade_Gen9_Case_Bank_Companion.zip`, the earlier snapshots and `CURRENT_HEAD.txt` as the archival backup. `CURRENT_HEAD.txt` records that the service is the canonical writer, together with the head at migration. Commissions no longer need a new checkpoint or working copy.

## Eligibility and exposure

The recovered history still has gaps:
- D1/D2 recorder draws;
- D3 registration and reservations;
- Mac activity after the November 18 freeze.

Every draw is therefore exploratory, and every receipt says so. Missing history is not evidence that a case is unseen. Draws exclude every family with recorded exposure by default, but they cannot exclude reservations that were never recorded. The D3 reservations are the case in point. Describe a comparison's independence and freshness in light of the actual exposure information. If access is unavailable, say the comparison is unperformed or qualified; the mathematical investigation can continue on the evidence it has.

## Local tools for reproduction, maintenance and recovery

The [portable-ledger manual](../CascadeLab/docs/PORTABLE_LEDGER.md) documents the local commands that remain available. `bank --help` gives the interface.
- Working copies, registration, sampling, reader packets and recording.
- Snapshots, handoff and restore.
- Isolated branches and reconciliation.
- History evidence.

They need the protected archive and a snapshot, and they are meant for historical reproduction, maintenance or recovery rather than ordinary research. A branch issued from an earlier snapshot can still be returned. For example, the B3-A12 reference issued from head `addf3aa7…`: the maintainer reconciles it into the service's ledger, and every exposure is kept. Participant names are declarations, not authentication.
