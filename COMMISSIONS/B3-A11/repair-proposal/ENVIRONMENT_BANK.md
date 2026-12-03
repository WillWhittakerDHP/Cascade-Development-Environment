# A11 repair proposal: protected case-bank asset, session branches, and draw practice

**Status: proposal only.** Prepared against public repository main `c9270eb5f3c9a7c6632814ccd73c17913af4bc87`. No operative files, bank, protected-store permissions, ledger state, or commission have been changed. No real archive was fetched, and no real draw was made. This is the bank component of the held repair proposal, not a reissued commission. The canonical asset and sampling choices below are the managing recommendation; they are not unresolved choices sent back to Will.

## 1. Findings established by the current source

| Diagnostic point | What the source supports | Consequence |
| --- | --- | --- |
| The bank is not where the default expects it | `CascadeLab/cascadelab/bank/workflow.py::extract_original` defaults to `CascadeLab/INPUTS/Cascade_Gen9_Case_Bank_Companion.zip`. That file is withheld from the public tree. `VERSIONS.json` identifies it as a withheld input. | Fix asset resolution and session provisioning. The public source package being installed does not mean real-bank access is ready. |
| The bank is accessible through GitHub | The current public tree supplies exact sampler code, tests, hash pins and synthetic examples. It does not supply the real companion archive or authoritative ledger. `COMMISSIONS/CL-03/VISIBILITY.md` explicitly prohibits both Git and release-asset publication. | Do not offer a GitHub download for real cases or make the repository private without a separate Owner decision. |
| The protected store has not been initialized | Current `ledger/README.md` records that the real snapshot and exact frozen archive were downloaded from the restricted Drive store, byte-compared and validated together; writer was left unassigned. An older CL-04 closeout describes an earlier unfinished state. | The current README is the later source record. I have not independently inspected the live Drive contents in this task, so its present head/access cannot be asserted from that record alone. |
| Every investigator needs a live Owner checkout | The normal documented main-ledger route does; the existing alternative does not. `bank branch BASE NEW_WD --branch NAME` creates a writable isolated branch from a non-handoff main checkpoint. | Arrange an authenticated protected capsule before the session; a permitted coordinator can branch and draw without a per-draw Owner action. Reconciliation remains necessary. |
| Restore can take `--branch` | **Documentation bug.** The CLI accepts the flag globally but its `restore` action passes `None` for the branch argument. Only the `branch` action passes the supplied branch name. | Replace the instructions with `bank branch`; in the next Lab version make the misleading `restore --branch` combination an explicit error or correctly supported alias. The recommended choice is a clear error directing users to `bank branch`. |
| A stale trusted head is refused | **Documentation overstatement.** `load_snapshot`/chain verification accept an authenticated ancestor head. A wrong unrelated head is refused; an older ancestor is not. | Check an exact session checkpoint separately, and never infer global currency or mutual exclusion from successful `--trust` validation. |
| A branch name/participant ID establishes independent assessment | Branching preserves lineage and exposes collisions on reconciliation. It does not authenticate people or isolate their knowledge. `restore` extracts the whole frozen bank into the holder's working directory. | Coordinators and branch holders have bank access; blinded readers receive packets only. Describe actual separation and prior exposure, not merely role names. |
| Draws are unconditional in current written practice | Existing Phase A guidance explicitly makes them conditional; the user's latest intended practice is stronger. | Amend the practice prospectively and assess A11 against its actual instructions. Do not claim that earlier text already imposed the stronger rule. |

Source files: `ledger/README.md`; `COMMISSIONS/CL-03/VISIBILITY.md`; `CascadeLab/docs/PORTABLE_LEDGER.md`; `CascadeLab/cascadelab/bank/workflow.py`; `CascadeLab/cascadelab/bank/portable.py`; `CascadeLab/cascadelab/cli.py`; `CascadeLab/cascadelab/__init__.py`; `scripts/env.sh`; `scripts/session-check.sh`; `GUIDANCE/SOURCE_AND_EVIDENCE.md`; `VERSIONS.json`.

The current `session-check.sh` merely tells the investigator to restore the snapshot they were given. It does not test archive availability, verify a checkpoint, identify a session branch, or say who will reconcile it. `verify-lab` verifies public Lab sources; a green result is not a case-bank readiness result. The real archive is not a present entry in the adopted `CascadeLab/MANIFEST.sha256`.

### Verification performed for this proposal

A disposable synthetic-only command probe initialized a synthetic ledger, exported a non-handoff checkpoint, validated it, ran `bank restore ... --branch requested-but-ignored`, and separately ran `bank branch ... --branch b3-a11-coordinator-synthetic-probe`. The first restored a **read-only reference copy**; the second reported **branch b3-a11-coordinator-synthetic-probe (not a head until reconciled)**. No cases were selected or opened, and no operative repository files changed. This confirms the CLI bug and the availability of the proposed existing-command branch route.

## 2. Concrete asset arrangement

### Chosen asset arrangement

The frozen Gen 9 case bank is a **canonical protected CascadeLab asset**, registered by identity in the public environment and supplied through protected environment provisioning. Its bytes and ledger are not part of the public Git distribution. A filesystem path makes an asset findable; it does not confer access.

Use the existing restricted store as the protected distribution and ledger backing. The following is the proposed organized remote layout; it has not been created or verified live by this audit:

- `Cascade Protected Ledger Store (restricted)/case-bank/551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d/Cascade_Gen9_Case_Bank_Companion.zip`
- `Cascade Protected Ledger Store (restricted)/ledger/checkpoints/<HEAD>.snapshot.json`
- `Cascade Protected Ledger Store (restricted)/sessions/<SESSION_ID>/` for issued capsule metadata, protected return receipts and returned branch snapshots/artifacts.
- Keep the existing root `CURRENT_HEAD.txt` as the externally authenticated canonical-head/writer record. It must identify the applicable snapshot and authorized canonical steward.

Use this fixed local layout, outside every Git checkout:

- Frozen archive: `${CASCADE_HOME}/CascadeLab/INPUTS/Cascade_Gen9_Case_Bank_Companion.zip`.
- Immutable checkpoint/capsule: `${CASCADE_HOME}/assets/case-bank/capsules/<SESSION_ID>/BASE.snapshot.json`, `BASE_HEAD.txt`, and protected `SESSION.json`.
- Writable branch: `${CASCADE_HOME}/bank-sessions/<UNIQUE_BRANCH>/`.
- Protected command receipts and return: `${CASCADE_HOME}/bank-sessions/<UNIQUE_BRANCH>.receipts/` and `<UNIQUE_BRANCH>.return/`.

`CASCADE_HOME` already defaults to `$HOME/.cascade`. The public `CascadeLab/INPUTS/GEN9_ASSET.json` declares this protected Lab asset, and the repaired default resolver materializes/locates it in the private Lab inputs path above. Do not copy protected bytes into the public Git checkout, a public release asset, or a CI artifact. This changes the old repository-relative default so it points to the real protected Lab location. Do not depend on `.gitignore` for protection: arbitrary snapshot/collection filenames are not all covered, and ignore rules are not an access boundary. Provision with private directory permissions and read-only immutable inputs. The session helper must resolve paths and refuse inputs/outputs beneath a Git worktree. A private per-environment volume may back the above location; its authorization and delivery mechanism must actually exist before readiness is reported.

The archive pin is:

```text
551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d
```

The frozen collection, original sampler, and original sampler tests remain pinned to the existing `CascadeLab/cascadelab/__init__.py` values. Do not alter those originals to make a session work.

### Stewardship and one-time provisioning

Upon approval, delegate routine canonical-ledger stewardship to the managing role. The Owner continues to decide who may access protected material and whether repository/store visibility changes. The steward may issue authenticated non-handoff checkpoints, reconcile branch returns, retain immutable snapshots, and update `CURRENT_HEAD.txt` within that delegated remit. This is a standing arrangement, not an Owner ceremony for every draw or working day.

Before first use, the steward must establish the actual authoritative lineage and writer. An accessible existing writable main ledger can hand off once with the existing `bank export ... --handoff`/`bank restore` protocol. An already valid handed-off snapshot may be restored once by its assigned writer. A read-only reference snapshot does not itself grant writable-main authority. If all that survives is a reference snapshot and the current writer is unavailable, record the recovery issue and resolve it explicitly; do not `bank init` a replacement lineage, edit authority events, or pretend a branch is main. Session branch work can still start from the authenticated reference checkpoint; canonical reconciliation waits for a valid main steward.

The steward/environment prepares a session capsule **before substantive work begins**, with:

1. Access to the exact frozen archive at the canonical local asset path.
2. A non-handoff main snapshot, its externally authenticated exact head, and the source checkpoint identity.
3. A named coordinator and permitted role access; a protected return destination and named reconciler.
4. The unresolved-history state, known exposure/reservation exclusions, and the evidence determining which material is safe to select without disturbing D3. An absent safe-eligibility basis is a real blocker, not permission to ignore reservations.
5. A receipt that states whether the checkpoint is current when issued and what concurrent branches may exist. It must not promise currency after other branches start drawing.

The current source does not establish that every Claude/ChatGPT environment already has authenticated Drive access or a protected mount. Approval of this policy cannot create that capability. Use a supported authenticated connector or environment-managed restricted mount to stage the capsule, once per authorized environment/session as appropriate. Do not place credentials in repository files, chat, logs, command-line arguments, or environment variables. A local path such as `CASCADE_BANK_CAPSULE` is configuration, not a credential.

### Default role arrangement

Use **one coordinator branch per session** for lead and critic draws. The lead and critic independently state their claims, potential failure criteria and neutral questions before selection. They may request separate batches without each needing the whole bank. When separate batches are requested, the coordinator reserves their distinct families before opening them, which uses the sampler's existing within-ledger exclusions. Packet-only readers receive original records and neutral questions, without claims, proposed encodings, family metadata or expected answers. Freeze each original-record reading before its corresponding formalization/comparison.

A role genuinely requiring autonomous bank access may receive its own unique branch. Such branches can overlap because neither sees the other's new reservations. Reconciliation preserves all exposure and reports collisions; it cannot retrospectively make them independent. Sub-branches reconcile into their parent first, then the session branch into canonical main.

Separate IDs or model instances are not a security boundary. Shared filesystem access and shared conversation history must be disclosed where they compromise blindness. Give a blinded reader only the packet in a context without access to the full bank/candidate analysis; if actual access isolation is unavailable, record the weaker procedural separation accurately. The branch coordinator, who can access the entire extracted collection, must never be described as a blinded packet-only reader.

## 3. Exact bootstrap using the commands already delivered

This is an executable existing-command route after protected staging. It is **not run as part of this policy proposal**. It reads a preissued non-handoff main checkpoint, checks its exact head against the separately authenticated `BASE_HEAD.txt`, then creates a unique writable session branch. `BASE_HEAD.txt` must come through the trusted provisioning channel: computing it from the supplied snapshot alone would not authenticate that snapshot.

Run from the repository root in Bash. The only deployment input is a protected capsule path:

```bash
set -euo pipefail
umask 077
. scripts/env.sh
: "${CASCADE_BANK_CAPSULE:?Set this to the protected preissued capsule directory}"

bank_sha=551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d
bank_zip="$CASCADE_HOME/CascadeLab/INPUTS/Cascade_Gen9_Case_Bank_Companion.zip"
bank_base="$CASCADE_BANK_CAPSULE/BASE.snapshot.json"
bank_anchor="$CASCADE_BANK_CAPSULE/BASE_HEAD.txt"
bank_branch="b3-a11-coordinator-$(python3 -I -B -c 'import uuid; print(uuid.uuid4().hex[:20])')"
bank_wd="$CASCADE_HOME/bank-sessions/$bank_branch"
bank_receipts="$CASCADE_HOME/bank-sessions/$bank_branch.receipts"

bank_head="$(python3 -I -B - "$CASCADE_REPO" "$bank_zip" "$bank_base" "$bank_anchor" "$bank_sha" "$bank_wd" "$bank_receipts" <<'PY'
import hashlib, json, pathlib, re, sys
repo, archive, base, anchor = (pathlib.Path(s).resolve() for s in sys.argv[1:5])
expected = sys.argv[5]
for value in [archive, base, anchor, *(pathlib.Path(s).resolve() for s in sys.argv[6:])]:
    if value == repo or repo in value.parents:
        raise SystemExit("Protected bank paths must be outside the repository")
head = anchor.read_text().strip()
if not re.fullmatch(r"[0-9a-f]{64}", head):
    raise SystemExit("BASE_HEAD.txt must contain the authenticated 64-character head only")
snapshot = json.loads(base.read_text())
if snapshot.get("schema") != "CASCADELAB-BANK-SNAPSHOT-1":
    raise SystemExit("Wrong snapshot schema")
if snapshot.get("kind") != "real" or snapshot.get("branch") != "main":
    raise SystemExit("Expected a real main-line checkpoint")
if snapshot.get("head") != head:
    raise SystemExit("Snapshot is not the exact externally anchored session checkpoint")
events = snapshot.get("ledger", {}).get("events", [])
if not events or events[-1].get("event") == "handoff":
    raise SystemExit("Expected a non-handoff checkpoint; do not duplicate main authority")
h = hashlib.sha256()
with archive.open("rb") as stream:
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(chunk)
if h.hexdigest() != expected:
    raise SystemExit("Frozen bank archive digest mismatch")
print(head)
PY
)"

mkdir -p "$CASCADE_HOME/bank-sessions" "$bank_receipts"
chmod 700 "$CASCADE_HOME/bank-sessions" "$bank_receipts"
python3 -I -B CascadeLab/bin/cascadelab bank validate-snapshot "$bank_base" \
  --archive "$bank_zip" --trust "$bank_head" > "$bank_receipts/base-validation.json" 2> "$bank_receipts/base-validation.err"
python3 -I -B CascadeLab/bin/cascadelab bank branch "$bank_base" "$bank_wd" \
  --archive "$bank_zip" --trust "$bank_head" --branch "$bank_branch" > "$bank_receipts/branch.json" 2> "$bank_receipts/branch.err"
python3 -I -B CascadeLab/bin/cascadelab bank status "$bank_wd" \
  --trust "$bank_head" > "$bank_receipts/status.json" 2> "$bank_receipts/status.err"
printf '%s\n' "Protected session branch ready; inspect its protected receipt before drawing."
```

This block deliberately uses `bank branch`, not the currently ignored `restore --branch` flag. It does not claim that valid files alone establish safe eligibility or the reader arrangements in `SESSION.json`; the coordinator must check those preissued conditions. A production helper should additionally reject inputs beneath **any** detected Git worktree and verify inherited permissions; the compact example only checks the current repository.

### Return and reconciliation, also using existing commands

At return, in the same protected session environment:

```bash
bank_return="$CASCADE_HOME/bank-sessions/$bank_branch.return"
mkdir -p "$bank_return"
chmod 700 "$bank_return"
python3 -I -B CascadeLab/bin/cascadelab bank export "$bank_wd" \
  "$bank_return/RETURN.snapshot.json" --protected-out "$bank_return/artifacts" \
  > "$bank_return/export-receipt.json" 2> "$bank_return/export.err"
python3 -I -B CascadeLab/bin/cascadelab bank validate-snapshot "$bank_return/RETURN.snapshot.json" \
  --archive "$bank_zip" --trust "$bank_head" \
  > "$bank_return/validation.json" 2> "$bank_return/validation.err"
```

Upload/deliver that directory only to the preissued protected return destination through the authorized mechanism. The snapshot, export/status output, original readings, comparison records, and `PROTECTED_MANIFEST.json` are protected. Export includes existing protected files and explicitly marks missing ones; the coordinator must account for any `present: false` entry, distinguishing inherited historical artifacts absent from the capsule from new session artifacts that should have been returned. Never fill a missing artifact with invented bytes.

The delegated canonical steward validates the returned snapshot against its declared authenticated base, then runs:

```bash
python3 -I -B CascadeLab/bin/cascadelab bank reconcile "$canonical_wd" \
  "$returned_snapshot" --trust "$authenticated_base_head" > "$protected_reconcile_receipt"
```

Here the three path variables and base head are set from the protected steward checkout/return manifest. `$canonical_wd` must already be the valid writable canonical ledger; this is not an instruction to restore a reference copy as main. Review the reconciliation output before recording any independence conclusion. Preserve both sides of collisions and every failed/opened exposure. Export the resulting canonical checkpoint without `--handoff` for the next session, retain the immutable snapshot, and update the external pointer under the standing steward authorization. Use the head from that exact export receipt; do not accidentally pair an export with a later head after another mutation. A branch is marked reconciled only when its protected receipt records that result.

Public commission returns give a safe summary of completed/blocked assessment and an opaque protected-receipt reference. They must not contain snapshots, branch event/exposure records, case/family assignments, or reproductions of protected originals. The earlier advice to put a ledger head/status in a public return should be replaced with a protected receipt location and only separately approved non-sensitive public metadata.

## 4. Proposed replacement practice text

### For the Phase A draw requirement in `GUIDANCE/PHASE_A.md` and `GUIDANCE/SOURCE_AND_EVIDENCE.md`

> Every substantive Phase A commission must preregister and perform original-record assessment of at least one consequential inquiry claim and one consequential organization claim. The claims must matter to the investigation's interpretation or applicability; a convenient example chosen after reading the cases does not satisfy this requirement. Each registration fixes the candidate bytes/digest, scope, potential counterexample or failure criterion, participant role, neutral questions, eligibility rule, batch identity and seed before selection or opening. These are obligations to test the work, not a requirement to obtain a favorable result.
>
> Use a seed generated once by a system random source, record it in the preregistration, and let the pinned original sampler select from the preregistered eligible population. The current sampler is deterministic given seed, population and rule; randomness comes from the unrepeated seed. Do not search seeds, handpick convenient records, reroll after viewing the allocation, or discard an awkward result. Retain failed, inapplicable and non-informative draws and explain their consequences. A justified additional batch is a new registered attempt that preserves the previous attempt and states why it is needed.
>
> A coordinated batch of 4–5 distinct eligible families spanning domains is the normal plan for the preregistered inquiry and organization claims; those claims may use the same batch with their shared evidence stated explicitly. Use one frozen preregistration document for a shared batch, containing the two separately stated claims and failure criteria, one candidate manifest digest, rule and seed. The current CLI refuses a second registration of an existing batch ID. Separate batches are appropriate when the questions or independent criticism require them. The lead and substantive critic may preregister their own additional challenges; the coordinator reserves distinct batches before opening when separate selections are claimed. Use the existing `evaluation` route with exclusions for this practice. Its label remains exploratory while historical uncertainty persists, and the Lab never certifies fresh or unseen cases. Do not use `--allow-exploratory-discovery` to bypass exclusions merely to satisfy a draw requirement.
>
> A reader first records what the original record warrants in response to neutral questions. Freeze that reading before the formalization and claim comparison. State the actual role/context separation and prior exposure; declared participant IDs alone do not establish blindness or independence.
>
> The commission must supply a protected session capsule/branch route and a named reconciler before the assessment is due. If authorized access, a valid checkpoint, safe eligibility, or the required reader separation is unavailable, record the exact blocker, the evidence and attempted remedy, and what comparison remains unperformed. A blocker does not satisfy the assessment obligation or excuse silent omission; it also does not halt unrelated reading, theory comparison, mathematics or Lean development. Resolve the infrastructure issue through the designated manager without waiting for an Owner checkout for each draw.
>
> Keep the real-bank unresolved-history qualifications. D1/D2 recorder draws are already opened/refuted and are not holdouts; exact D3 registration/reservation evidence remains missing; the maintained Mac history after the 2026-11-18 freeze remains unresolved. Never call a new challenge D3 or open potentially reserved D3 material. Safe eligibility must be supported by actual evidence; the word exploratory does not authorize a reserved-case exposure. Use source-bound `history-evidence` and a different participant's `review-retirement` when the missing records become available. Do not invent or silently retire history.

A concrete seed generation example for the protected coordinator workflow is `python3 -I -B -c 'import secrets; print(secrets.token_hex(16))'`. Generate it once per registration, store it, and do not regenerate it because the resulting cases are inconvenient. No claim of uniform random sampling over all possible allocations is justified: the frozen sampler uses seeded hash ordering and a feasibility-aware distinct-family allocation. The appropriate description is a seeded randomized draw under the preregistered allocation rule.

### For `ledger/README.md` session-start section

> Sessions normally work on unique branches from an authenticated non-handoff checkpoint preissued by the delegated ledger steward. The protected asset and capsule are staged before work begins. Use `bank branch BASE.snapshot.json NEW_WD --archive FROZEN.zip --trust BASE_HEAD --branch UNIQUE_NAME`; do not use `bank restore ... --branch NAME` with Lab 1.0.0. No live Owner checkout is needed for a session branch. Canonical writer authority remains with the steward, who reconciles every branch return and preserves all exposure, including collisions and failed attempts. A session checkpoint is an exact historical base, not a guarantee that no concurrent session has changed the canonical history.
>
> The Owner controls access grants and visibility. The delegated steward handles ordinary capsule issue, branch reconciliation and canonical-head maintenance under standing authorization. An authenticated lineage and available protected provisioning mechanism are prerequisites. Their absence is reported specifically, not repaired by creating a fresh real ledger or by publishing the bank.
>
> `--trust HEAD` checks an authenticated point in the ledger's ancestry. To require the exact preissued checkpoint, compare the capsule's external `BASE_HEAD.txt` with the snapshot head before calling the Lab. Keep the external anchor separately authenticated; a self-reported hash cannot authenticate a whole-file rehash.

## 5. Concrete implementation file map

Keep immediate operational repair outside the adopted Lab 1.0.0 source so it can use existing commands without silently changing a manifested baseline. Combine changes to the Lab itself with the explicit next-version work needed for N-r2 instruments.

| File | Proposed implementation |
| --- | --- |
| `CascadeLab/INPUTS/GEN9_ASSET.json` (new, next explicit Lab version) | Public metadata-only contract: asset ID, exact archive/collection/sampler/tests hashes, storage class `protected`, canonical private Lab-inputs path, capsule schema/version and protected-store logical name. No download credentials, protected object access links, ledger heads, assignments or exposure state. |
| `scripts/env.sh` | Add the canonical nonsecret bank asset root/path defaults, preserving existing `CASCADE_HOME`. Document `CASCADE_BANK_CAPSULE` as a preissued local path. No credential environment variables. |
| `scripts/bank-session.py` (new) | Commands `check`, `start`, `return`; read the asset contract, verify canonical archive and checkpoint/anchor, refuse paths inside Git worktrees, produce a unique valid branch name and call existing `bank branch` with explicit `--archive`/`--trust`. Capture detailed output/errors privately. Never fetch public bank bytes, initialize a new real ledger, take main authority, silently change trust or permissions, or claim fresh independence. `check` reports sanitized readiness/blockers, including whether eligibility evidence is supplied, without opening original records. |
| `scripts/session-check.sh` | Invoke the helper's read-only `check`; report separate fields for Lab source validity, protected asset presence/identity, capsule trust/lineage, and branch readiness. Provide exact next action for missing staging. No detailed ledger/status dump in public logs. |
| `scripts/tests/test_bank_session.py` (new) | Synthetic command/integration tests of branch bootstrap and private-output handling; see acceptance tests below. No real cases in fixtures or CI. |
| `ledger/README.md` | Adopt the canonical asset/capsule layout and standing stewardship route; correct `restore --branch` and ancestor-trust language; place receipts in protected returns; retain history warnings and honest verification status. |
| `GUIDANCE/PHASE_A.md` and `GUIDANCE/SOURCE_AND_EVIDENCE.md` | Insert the substantive draw requirement, genuine blocker receipt, preregistered seed/no-reroll policy, independent reader practice and actual infrastructure obligations. |
| `VERSIONS.json` | Link the metadata-only asset contract and wrapper capability. Keep the frozen input pins unchanged. Do not claim the bank is included in public distribution. |
| `CascadeLab/cascadelab/bank/workflow.py` (next explicit Lab version) | Add a single asset resolver for `extract_original`/`sampler_tools`: explicit `--archive` wins; otherwise resolve canonical protected asset path. Fail with a clear provisioning instruction when absent. Retain narrative-free sampler fallback for synthetic tests. Do not silently fetch or fall back to a different real bank. |
| `CascadeLab/cascadelab/cli.py` (next explicit Lab version) | Reject `restore --branch` with a message directing users to `bank branch`; keep separate commands clear. Optional `bank asset-status` may expose only sanitized readiness. |
| `CascadeLab/docs/PORTABLE_LEDGER.md` (next explicit Lab version) | Correct branch instruction and trust semantics; explain delegated capsule flow and protected receipts, with current public-repo visibility. |
| `CascadeLab/INPUTS/bank_sampler/README.md` and `CascadeLab/docs/BOOK_III_INTEGRATION.md` (next explicit Lab version) | Correct historical private-repository descriptions without altering original sampler/tests. |
| `CascadeLab/tests/run_tests.py` (next explicit Lab version) | Add resolver precedence/missing/wrong-hash tests and explicit rejection of misleading `restore --branch`. Reuse existing portable-branch/restore/reconcile tests. |
| `CascadeLab/cascadelab/__init__.py`, `CascadeLab/MANIFEST.sha256`, and version/adoption records | Identify and manifest the next Lab release explicitly. Preserve 1.0.0 and its original evidence. Sampler/real-population pins do not change as part of environment repair. |

### Necessary acceptance checks

1. A public clone passes public-source verification but truthfully reports `protected asset not staged`; no synthetic fallback can report real-bank readiness.
2. A valid preissued **synthetic** test capsule yields a unique writable branch using the existing CLI, preserves the original lineage/base, and never modifies its read-only base. A real-mode helper refuses synthetic capsules outside its dedicated test mode.
3. An unrelated anchor, a mismatched exact base head, a wrong archive digest, a `handoff` capsule presented as a reference, or a path inside a Git checkout is refused before drawing. These are distinct checks; trusted ancestry alone is insufficient for exact checkpoint matching.
4. `restore --branch` is either explicitly refused in the next Lab version or implemented with tests; it must never silently produce the wrong authority. The compatibility helper uses `bank branch` today.
5. Separate lead/critic reservations on one synthetic session branch exclude known overlap before opening. Isolated synthetic branches with overlapping draws reconcile with preserved exposures and explicit conflict/independence qualification.
6. A failed or inapplicable synthetic comparison remains recorded; a repeated selected batch cannot redraw. Policy review checks that a new registration has not merely hidden an unwanted earlier result.
7. Return export and reconciliation preserve records; missing protected artifacts are surfaced. The public `check`/CI output contains no narratives, selection IDs, exposure records or snapshot contents.
8. Existing synthetic portable-ledger tests remain sufficient for core chain, duplicate-authority, collision, record-order and history-retirement guarantees; do not spend time rebuilding unrelated Lean for a ledger wrapper change.

## 6. Implementation and authorization boundary

Approval would authorize the described policy/documentation and environment implementation, with a standing manager role and a protected provisioning arrangement. A11 remains unreissued until Will approves its concrete revised commission. Implementation must demonstrate actual staged access and a valid branch before declaring the draw obstacle fixed. This proposal does not claim protected-store access has been changed or that later case comparisons have occurred.

The usable repair is modest: make an existing bank capability available predictably, correct two misleading instructions, give each authorized session a branch automatically from a preissued checkpoint, and require the substantive work to confront the cases it actually draws. It preserves the work's independent mathematical scope, the protected corpus, and the history that limits claims of independence.

## Appendix: exact synthetic no-draw probe receipt

Run from the repository root: `python3 -I -B COMMISSIONS/B3-A11/repair-proposal/evidence/bank_cli_probe.py`. The [complete executable probe](evidence/bank_cli_probe.py) uses only synthetic data; the [recorded result](evidence/bank_cli_probe.json) captures the audited checkout. It initializes only a synthetic ledger in a disposable temporary directory and makes no selections or openings. The temporary ledger is removed afterward.

```json
{
  "scope": "Synthetic ledger only. No selections or openings. Temporary ledgers deleted.",
  "source": "c9270eb5f3c9a7c6632814ccd73c17913af4bc87",
  "archive_identity_pin": "551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d",
  "validate_ok": true,
  "restore_with_branch_flag_authority": "read-only reference copy",
  "bank_branch_authority": "branch b3-a11-coordinator-synthetic-probe (not a head until reconciled)",
  "bank_branch_status_ok": true,
  "commands_after_synthetic_init": [
    "bank export MAIN BASE.json",
    "bank validate-snapshot BASE.json --trust BASE_HEAD",
    "bank restore BASE.json RESTORE --trust BASE_HEAD --branch requested-but-ignored",
    "bank branch BASE.json BRANCH --trust BASE_HEAD --branch b3-a11-coordinator-synthetic-probe",
    "bank status BRANCH --trust BASE_HEAD"
  ]
}
```

Pin verification: the complete archive digest is read from the unchanged `CascadeLab/cascadelab/__init__.py`, whose SHA-256 is `488852b914ec4bef08d53ad80a3652c9196dd64916ae46603da52af7c41b643a`; its current manifest entry matches. The archive itself is withheld and has no current `CascadeLab/MANIFEST.sha256` entry. This audit verifies the identity declaration, not unavailable real archive bytes.
