# Protected case bank and portable ledger

The original Gen 9 sampler is available in [CascadeLab](../CascadeLab/INPUTS/bank_sampler/README.md). Case narratives, opened stages, reader packets and the real exposure ledger are protected material. They are kept outside this public repository, its releases and workflow logs. [Phase A advice](../GUIDANCE/PHASE_A.md#explore-with-independent-case-bank-draws) explains how independent draws support exploration and discovery; they are strongly encouraged in Phase A and remain useful in Phase B.

## The living bank

The case bank is a living collection on the research server. It started from the Gen 9 companion and the ledger, and keeps their case IDs, families, original wording, corrections and exposure history. `cascadelab bank` lists everything a session needs:

```sh
cascadelab bank draw families 5            # independent family draw: reader packet + provenance
cascadelab bank open ID --reason "…"       # a known case, for a regression, rereading or comparison
cascadelab bank add                        # the authoring brief; `bank add case.json` saves a case
cascadelab bank note ID --commission C --purpose "…"   # a use that happened elsewhere
cascadelab bank flag ID "…"  ·  bank retire ID --reason "…"  ·  bank exposure [ID …]  ·  bank status
```

CascadeLab 1.2.0 (a candidate until the Owner adopts it) adds a reference shelf and sealed claims:

```sh
cascadelab bank find "topic words" --commission C --purpose "…"   # cases to think with (IDs + one-line descriptions)
cascadelab bank open ID --commission C --reason "…"                # commission now required
cascadelab bank seal --commission C --claim "…"                    # the bank keeps the claim; prints a seal_id
cascadelab bank draw families 5 --commission C --seal SEAL_ID      # a draw tied to the seal (no --claim)
cascadelab bank answers REQUEST_ID answers.json  ·  bank unseal SEAL_ID REQUEST_ID  ·  bank amend REQUEST_ID "…"
```

Looking at a family for reference, by opening it or seeing it in a `find` result, excludes it from evaluation draws only for the participant who looked, and only within that commission. In any other commission it can again be drawn for anyone, including that participant. The ledger keeps the opening permanently. Outside uses, authoring, and openings recorded before 1.2.0 still exclude the family for everyone. `find` searches only families in no open draw and not recorded as reserved. A sealed claim is released only after the blind answers for every draw tied to it are registered, and the ledger shows that order.

With `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN` set, these commands use the server's authoritative bank. The same operations are MCP tools (`bank_draw`, `bank_open`, `bank_add`, …). Every change runs through the original sampler under the hash-chained ledger, and what a reader was shown is kept so it can be recovered exactly. A correction is a new case that `corrects` an earlier one. A retired case leaves future draws and stays openable. The service is the single canonical writer, independent of Cascade's mathematical versions; its encrypted backups carry the ledger head as an external checkpoint. The lower-level commands below remain for isolated branches and recovery (`cascadelab bank --help-ledger`).

## Where the material lives

The Google Drive folder **Cascade Protected Ledger Store (restricted)** holds the frozen companion, returned snapshots and `CURRENT_HEAD.txt`. The companion is named `Cascade_Gen9_Case_Bank_Companion.zip`.

`CURRENT_HEAD.txt` records the authoritative snapshot, its external head digest and any designated writer. The external checkpoint matters because a hash chain alone cannot authenticate a wholly rehashed replacement. Existing access to the protected material can be used directly; the repository is not its download location. A working session needs the actual archive, snapshot and checkpoint accessible in that session.

Use the actual supplied archive, snapshot and checkpoint for a session. No reconstruction from remembered examples can substitute for them. Keep private results and returned exposure information with the protected material.

## Bringing the material into a session

A session that has the Google Drive connector and the Owner's access can read the store directly: the companion, the snapshots and `CURRENT_HEAD.txt` sit at its top level (checked by file listing on December 3, 2026; contents not opened). Otherwise an authorized person uploads the three files to the session. Either way, place them **outside the checkout**:

```sh
mkdir -p -m 700 "$CASCADE_HOME/protected"
# Cascade_Gen9_Case_Bank_Companion.zip, the snapshot named by CURRENT_HEAD.txt, and CURRENT_HEAD.txt go here
```

The Lab looks for the companion there (or at `$CASCADE_BANK_ARCHIVE`) and checks its digest on every use; `scripts/session-check.sh` reports whether it is present. Never copy protected files into the repository, a release, an artifact upload or a log. A Claude Code cloud environment's setup script has no Drive access, so this step happens inside the session that will draw.

## Work in an isolated branch

A researcher with the protected inputs can use the existing branch command without taking over the canonical writer. From the repository root, substitute the supplied paths, checkpoint and a distinct branch name:

```sh
. scripts/env.sh
python3 -I -B CascadeLab/bin/cascadelab bank branch SNAPSHOT.json "$CASCADE_HOME/bank-investigation" \
    --archive Cascade_Gen9_Case_Bank_Companion.zip --trust CHECKPOINT --branch investigation
python3 -I -B CascadeLab/bin/cascadelab bank status "$CASCADE_HOME/bank-investigation"
```

`bank branch` checks the archive and snapshot, preserves prior exposure and establishes an isolated writable history. Branches do not guarantee collision-free selection; their exposures can be reconciled. (`bank restore` does not make branches; since CascadeLab 1.1.0 it refuses `--branch` instead of silently restoring a reference copy.)

`--trust` accepts the recorded head **or an ancestor of it**: a wrong lineage is refused, but an older snapshot of the right lineage is not. Compare the snapshot's `head` (printed by `bank validate-snapshot`) with `CURRENT_HEAD.txt` before drawing; a successful validation does not show the snapshot is current.

Independent contributors can each take their own branch from the same snapshot, or one coordinator can draw separate batches for them on one branch; the second avoids overlapping families, the first gives each contributor autonomous access. A contributor who should read cases blind receives a `reader-packet`, not the companion.

The [portable-ledger manual](../CascadeLab/docs/PORTABLE_LEDGER.md) documents registration, sampling, reader packets and recording. `bank --help` gives the delivered interface. Its fields describe the experiment and its provenance, rather than assigning a permanent research role. A blind reader receives original descriptions and neutral questions through a reader packet, separately from the encoder's conclusions.

Export the branch's result privately:

```sh
python3 -I -B CascadeLab/bin/cascadelab bank export "$CASCADE_HOME/bank-investigation" RETURN.json
python3 -I -B CascadeLab/bin/cascadelab bank validate-snapshot RETURN.json
```

The holder of the authoritative ledger can use `bank reconcile WD RETURN.json`. Preserve all exposure, including interrupted attempts and collisions; a comparison's independence is described in light of that history.

## Continuing the authoritative ledger

The designated writer can restore a handed-off snapshot once with `bank restore SNAPSHOT.json WD --archive ARCHIVE.zip --trust CHECKPOINT`. To transfer that authority, `bank export WD NEXT.json --handoff` makes the old working copy read-only. The returned snapshot and its printed head go into the protected store; the store maintainer updates `CURRENT_HEAD.txt` and retains earlier snapshots.

A snapshot exported without `--handoff` restores as a reference copy; use a branch for isolated work. Restoring the same handoff twice can create duplicate authority that the tool reports during reconciliation. Participant names are declarations, not authentication.

## Eligibility and exposure

The recovered history still has gaps around D1/D2 recorder draws, D3 registration/reservations and Mac activity after the November 18 freeze. Current real draws therefore remain exploratory. Missing history is not evidence that a case is unseen. Avoid potentially reserved D3 narratives until eligibility is established; the portable-ledger manual describes importing available history evidence.

If material or eligibility is unavailable, describe the comparison as unperformed or qualified. The mathematical investigation can continue on the evidence it has.
