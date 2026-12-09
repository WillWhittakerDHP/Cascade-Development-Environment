# The case bank and portable ledger

The original Gen 9 sampler is available in [CascadeLab](../CascadeLab/INPUTS/bank_sampler/README.md). Case text is not secret: quoting a case in a lesson, a document or a record is fine (Owner, 4 December 2026), and reading cases to think with is encouraged. What is protected is the integrity of independent examination: the bank's own store (the population, opened stages, reader packets, sealed claims and the real exposure ledger) lives on the research server and its encrypted backups, outside this public repository, its releases and workflow logs, so that draws stay accountable and sealed claims stay sealed. [Phase A advice](../GUIDANCE/PHASE_A.md#explore-with-independent-case-bank-draws) explains how reading and independent draws support exploration and discovery.

## The living bank

The case bank is a living collection on the research server. It started from the Gen 9 companion and the ledger, and keeps their case IDs, families, original wording, corrections and exposure history. `cascadelab bank` lists everything a session needs:

```sh
cascadelab bank draw families 5            # independent family draw: reader packet + provenance
cascadelab bank open ID --reason "…"       # a known case, for a regression, rereading or comparison
cascadelab bank add                        # the authoring brief; `bank add case.json` saves a case
cascadelab bank note ID --commission C --purpose "…"   # a use that happened elsewhere
cascadelab bank flag ID "…"  ·  bank retire ID --reason "…"  ·  bank exposure [ID …]  ·  bank status
```

CascadeLab 1.2.0 (adopted 4 December 2026) added a reference shelf and sealed claims:

```sh
cascadelab bank find "topic words" --commission C --purpose "…"   # cases to think with (IDs + one-line descriptions)
cascadelab bank open ID --commission C --reason "…"                # commission now required
cascadelab bank seal --commission C --claim "…"                    # the bank keeps the claim; prints a seal_id
cascadelab bank draw families 5 --commission C --seal SEAL_ID      # a draw tied to the seal (no --claim)
cascadelab bank answers REQUEST_ID answers.json  ·  bank unseal SEAL_ID REQUEST_ID  ·  bank amend REQUEST_ID "…"
```

Looking at a family for reference, by opening it or seeing it in a `find` result, excludes it from evaluation draws only for the participant who looked, and only within that commission. In any other commission it can again be drawn for anyone, including that participant. The ledger keeps the opening permanently. Drawing a family (1.17.0) marks it as used rather than spending it: it is excluded from later draws in the same line of work (the commission, those it continues and those that continue it), from later draws for the same claim record, and from every draw while its own draw is open. Other lines of work can draw it again once that draw is closed, and their provenance lists it as drawn earlier. Since 1.2.1, outside uses, readings with no commission and authoring exclude nothing by themselves (1.13.0 adds the authoring exclusions below). `find` searches only families in no open draw and not recorded as reserved. A sealed claim is released only after the blind answers for every draw tied to it are registered, and the ledger shows that order.

### Casebooks (CascadeLab 1.13.0)

Casebooks are collections over the one population: a title, a description of the situations they hold and why they repay thought, curators' sketches, and member families with a note on why each belongs. A family may belong to several; its identity and exposure are the bank's, so a family drawn through one casebook counts as drawn in every casebook.

```sh
cascade-lab bank catalogue                                  # the casebooks and the whole bank (metadata only)
cascadelab bank …  /  MCP: bank_find(casebook=ID)           # read a few at random (read=true; variants=true for every variant)
MCP: bank_survey(action=start|extend|status) + bank_find(survey=…, offset=…|remaining=true)   # systematic reading
cascade-lab bank draw --families 4 --casebook ID …          # independent families from that casebook
MCP: bank_casebook(action=define|assign|unassign, …)        # shape a casebook; bank_add(casebooks=…) places a new case
```

**The original population's documentation** (CascadeLab 1.14.1). The frozen companion's own documents, among them the population guide and the freeze notes, are read through `bank_catalogue`: its `population_documents` lists them, and `bank_catalogue(document=PATH)` returns one with the companion archive's digest and the member's SHA-256. They are history: how the Gen 9 population was written, labelled, frozen and sampled. Current authoring guidance is `bank_add`'s brief and this file.

**Whole-bank draws pool small fields** (CascadeLab 1.15.0; Owner, 9 Dec 2026). Domains with fewer than 20 eligible families share one `other fields` slot, so a field of a handful of families is not spent at the rate of one with hundreds; each draw's rule records the pooled values (`pooling`). From 1.16.0 casebook draws pool too, and a draw may name a setting (residential or other), recorded with its families in the rule. Retired casebooks stay in the ledger's definition snapshots, so draws from them remain reconstructible.

**Splits carry exposure** (CascadeLab 1.16.0; issue #327). A split (`bank_add` with `split_of`) records the old case and family in its `add_case` event; from then on every exclusion of the old family also applies to the new one (global, scoped and authored, transitively), so moving a variant into a family of its own never makes it look unexposed.

A draw that names a casebook is made by `cascadelab/bank/casebook_sampler.py`, the original sampler plus a recorded population (pinned digest; algorithm ids `sha256-family-matching-v5-casebook-…`). The batch's rule carries the exact family list, and every casebook change is a `casebook` ledger event with an immutable definition snapshot (`casebooks/def-*.json`, carried in exports), so any draw's population can be reconstructed. Draws that name no casebook still go through the original sampler unchanged. Casebooks are curated on the authoritative bank; a branch's casebook changes do not change the definitions in force on main.

Authoring records its origin. A case written while developing a claim names it (`developed_for`, `claim_record`): its family is excluded from draws that name that claim record and from draws by its author within the authoring commission, and every draw that includes a bank-authored case lists its origin, so claim-relative independence can be judged from the record rather than assumed from operational eligibility.

With `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN` set, these commands use the server's authoritative bank. The same operations are MCP tools (`bank_draw`, `bank_open`, `bank_add`, …). Every change runs through the original sampler under the hash-chained ledger, and what a reader was shown is kept so it can be recovered exactly. A correction is a new case that `corrects` an earlier one. A retired case leaves future draws and stays openable. The service is the single canonical writer, independent of Cascade's mathematical versions; its encrypted backups carry the ledger head as an external checkpoint. The lower-level commands below remain for isolated branches and recovery (`cascadelab bank --help-ledger`).

## Where the material lives

**The bank is the research server's** (4 December 2026, Owner: the server and GitHub are the system of record). Its service holds the companion, the ledger and the reader packets; draws, openings and every other bank operation go through the `bank_*` tools. The live head is in `bank_status` (and the server's health report), and the server's encrypted backups (private repository `Cascade-Case-Bank`, `HEAD.txt`) carry each head as the external checkpoint, which matters because a hash chain alone cannot authenticate a wholly rehashed replacement. A research session needs no local copy of anything.

The Google Drive folder **Cascade Protected Ledger Store (restricted)** is an archive: the frozen companion (`Cascade_Gen9_Case_Bank_Companion.zip`), snapshots from 1 and 3 December that are behind the live head, the 3 December writer record and the CL-05 register originals. `CURRENT_HEAD.txt` there was retired on 4 December (renamed `SUPERSEDED_CURRENT_HEAD_2026-12-03.txt`). Don't take a head, a snapshot or a writer from Drive.

## Bringing the material into a session (isolated branches and recovery only)

Ordinary work never does this. For an isolated branch or a recovery exercise, the Owner supplies the companion, a snapshot and its checkpoint from the server's backups. Place them **outside the checkout**:

```sh
mkdir -p -m 700 "$CASCADE_HOME/protected"
# Cascade_Gen9_Case_Bank_Companion.zip, the snapshot and its checkpoint go here
```

The Lab looks for the companion there (or at `$CASCADE_BANK_ARCHIVE`) and checks its digest on every use; `scripts/session-check.sh` reports whether it is present. Never copy protected files into the repository, a release, an artifact upload or a log.

## Work in an isolated branch

A researcher with the protected inputs can use the existing branch command without taking over the canonical writer. From the repository root, substitute the supplied paths, checkpoint and a distinct branch name:

```sh
. scripts/env.sh
python3 -I -B CascadeLab/bin/cascadelab bank branch SNAPSHOT.json "$CASCADE_HOME/bank-investigation" \
    --archive Cascade_Gen9_Case_Bank_Companion.zip --trust CHECKPOINT --branch investigation
python3 -I -B CascadeLab/bin/cascadelab bank status "$CASCADE_HOME/bank-investigation"
```

`bank branch` checks the archive and snapshot, preserves prior exposure and establishes an isolated writable history. Branches do not guarantee collision-free selection; their exposures can be reconciled. (`bank restore` does not make branches; since CascadeLab 1.1.0 it refuses `--branch` instead of silently restoring a reference copy.)

`--trust` accepts the recorded head **or an ancestor of it**: a wrong lineage is refused, but an older snapshot of the right lineage is not. Compare the snapshot's `head` (printed by `bank validate-snapshot`) with the live head (`bank_status`) before drawing; a successful validation does not show the snapshot is current.

Independent contributors can each take their own branch from the same snapshot, or one coordinator can draw separate batches for them on one branch; the second avoids overlapping families, the first gives each contributor autonomous access. A contributor who should read cases blind receives a `reader-packet`, not the companion.

The [portable-ledger manual](../CascadeLab/docs/PORTABLE_LEDGER.md) documents registration, sampling, reader packets and recording. `bank --help` gives the delivered interface. Its fields describe the experiment and its provenance, rather than assigning a permanent research role. A blind reader receives original descriptions and neutral questions through a reader packet, separately from the encoder's conclusions.

Export the branch's result privately:

```sh
python3 -I -B CascadeLab/bin/cascadelab bank export "$CASCADE_HOME/bank-investigation" RETURN.json
python3 -I -B CascadeLab/bin/cascadelab bank validate-snapshot RETURN.json
```

The holder of the authoritative ledger can use `bank reconcile WD RETURN.json`. Preserve all exposure, including interrupted attempts and collisions; a comparison's independence is described in light of that history.

## Continuing the authoritative ledger

The designated writer can restore a handed-off snapshot once with `bank restore SNAPSHOT.json WD --archive ARCHIVE.zip --trust CHECKPOINT`. To transfer that authority, `bank export WD NEXT.json --handoff` makes the old working copy read-only. The returned snapshot and its printed head go to the server's backups; earlier snapshots are retained there.

A snapshot exported without `--handoff` restores as a reference copy; use a branch for isolated work. Restoring the same handoff twice can create duplicate authority that the tool reports during reconciliation. Participant names are declarations, not authentication.

## Eligibility and exposure

The recovered history still has gaps around D1/D2 recorder draws, D3 registration/reservations and Mac activity after the November 18 freeze. Current real draws therefore remain exploratory. Missing history is not evidence that a case is unseen. Avoid potentially reserved D3 narratives until eligibility is established; the portable-ledger manual describes importing available history evidence.

If material or eligibility is unavailable, describe the comparison as unperformed or qualified. The mathematical investigation can continue on the evidence it has.
