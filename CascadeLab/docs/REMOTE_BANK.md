# Drawing from the case bank remotely

You can consult the Gen 9 case bank at any point in an investigation: while forming a question, considering a rival interpretation, testing an assumption or trying a construction. One command asks for a draw and returns the selected original narratives. You do not need the companion archive, a checkpoint, a working ledger or a branch. The draw happens in the private case-bank service, which uses the original sampler and records exposure in the authoritative ledger. You receive the draws, not the population.

## Before the first draw

- **Claude Code cloud session:** attach the private repository `WillWhittakerDHP/Cascade-Case-Bank-Desk` to the session. It is the only access needed. Do not attach `Cascade-Case-Bank`; ordinary research never needs it.
- **Anywhere else:** git credentials that can read and push to that repository.

Then, from the repository root:

```sh
. scripts/env.sh
```

`cascadelab bank desk-status` should print the service's current state. If it reports that the Desk is not reachable, the repository is not attached.

## Request a draw

```sh
cascadelab bank draw --investigation B3-A13 --participant lead-1 --role lead \
    --question "What does a record leave open when two descriptions might name the same thing?" \
    --families 5
```

- `--question` is your neutral research question or provisional claim. It is written down before anything is opened, which keeps the comparison intelligible later. It is registered with the draw, but readers never see it.
- `--participant` names who is reading. `--role` is one of `lead`, `investigator`, `subagent`, `critic`, `reviewer`, `reader`, `coordinator` or `other`. Both are declarations that describe the draw; they do not grant anything.
- `--families` (default 5) asks for that many distinct families, spread across distinct values of `--label` (default `domains`).
- `--ask "…"` (repeatable) or `--questions FILE` gives the neutral questions the packet poses to its reader. The default asks what each record establishes, rules out, leaves open or does not address.
- `CASCADE_INVESTIGATION`, `CASCADE_PARTICIPANT` and `CASCADE_ROLE` can be set once per session instead of passing the flags each time.

The command waits for the delivery, usually a few minutes, and prints a summary that contains no narratives. `--no-wait` returns at once.

## Receive the narratives

The delivery is written outside every repository, to `$CASCADE_HOME/bank-draws/<request>/`:

- `packet.json`: the selected original records (id, original hash, original text) and the neutral questions. Nothing else: no family or domain labels, and no claims or encodings.
- `receipt.json`: the batch, case ids, ledger position and qualifications.

Read the packet with your ordinary file tools. `--show` also prints it. Keep narratives out of the public repository, its commits and its logs; the client refuses to write packets inside the repository tree.

`cascadelab bank retrieve <request>` fetches a delivery again, from any session. Retrieval never draws again, so it is always safe to repeat. `cascadelab bank draws --participant P` lists requests and shows which have been delivered.

If a draw is refused (for example, too few eligible families for the size asked), the receipt explains why and no families are consumed. Exit codes:

| code | meaning |
|---|---|
| 0 | delivered |
| 3 | refused, or a service error |
| 4 | bad input |
| 5 | not yet delivered; retrieve later |

## Interpret what you drew

Every receipt carries the sampling qualifications, and they belong in any account of the comparison:

- **Exploratory.** The recorded exposure history still has gaps: D1/D2 recorder draws, the D3 registration and reservations, and Mac activity after the 2026-11-18 freeze. Missing history is not evidence that a case is unseen. The service never labels a draw fresh or unseen. Describe independence and freshness relative to your specific claim, in light of the exposure information.
- **What was excluded.** By default a draw is an `evaluation` draw: every family with recorded exposure is excluded, covering imported history, every earlier draw by anyone, and reconciled branches. `--draw-kind discovery` accepts exposed families and says so.
- **Recorded exposure is permanent.** The opening is recorded before you receive anything. A packet you never read still counts as exposure.

## Draws by several contributors

Independent contributors draw their own families: a critic, a reviewer or a subagent each runs `bank draw` under their own participant name. Later draws exclude earlier ones, so different contributors encounter different families. That is often where the interesting disagreements come from. To repair an account after a case changes it, draw again with `--repair-of <request>`. The earlier case remains a regression, and new families can challenge the repair.

A **second reading of the same cases** is a different kind of comparison:

```sh
cascadelab bank packet <request> --participant reader-2 --ask "What does each record leave open?"
```

This gives another participant a reader packet of an existing draw, without drawing again.

To keep a reading prior to a formalization, freeze it in the ledger:

```sh
cascadelab bank remote-record <request> --kind reading --participant reader-2 --file reading.md
cascadelab bank remote-record <request> --kind formalization --participant lead-1 --file Encoding.lean
```

Each later receipt reports whether the reading was frozen first. `remote-close <request> --outcome completed` closes a draw when you are finished with it.

`cascadelab bank desk-check --families 8` asks whether a draw of that size is feasible now. It opens and records nothing.

Delivered packets are visible to everyone with Desk access. For an independent reading, read only the packets drawn or shared for you.

## How it works

The technical design is documented in the private repository's README: storage, authentication, remote execution, ledger continuity, concurrency, recovery and maintenance. Local tools (`bank init|restore|branch|reconcile …`, [PORTABLE_LEDGER.md](PORTABLE_LEDGER.md)) remain available for historical reproduction, maintenance and recovery.
