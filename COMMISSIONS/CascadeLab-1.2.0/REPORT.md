# CascadeLab 1.2.0: sealed claims and the reference shelf (report)

**Commission:** Will (Owner), 3 December 2026, from `BANK_REQUESTS.md` items 2 and 3.
**Status:** candidate. Owner adoption is pending, and nothing is deployed.
**Base:** `deploy/combined` at `81b4e5f`, which is `infra/cascade-research` plus `fix/tool-errors`. Neither is in `main` yet.

## Decisions Will made on the conflict (3 December 2026)

| Question | Will's answer | What 1.2.0 does |
|---|---|---|
| Which events get the new scoped rule? | **All single-case opens** | Every 1.2.0 `bank_open` excludes the family only from evaluation draws by that participant under that commission. Outside uses (`bank_note`) and authoring (`bank_add`) stay global. |
| What happens to openings already recorded under 1.1.0? | **Keep them global** | They stay global. A 1.1.0 opening is recognized because it has no `exclusion` field, so no migration is needed. |
| What does "holdout" mean for `bank_find` eligibility? | **Families in pending evaluation draws** | `bank_find` doesn't search a family with any case in a draw that isn't closed yet. An evaluation draw still being read is a holdout; any other unclosed draw is a reservation. It also skips families the ledger records as reserved. |
| How should `bank_find` treat D3? | Unless D3 is an active process that an agent is working on now, ignore it: let everything through and leave the designation behind | `bank_find` doesn't treat D3 specially. The D3 item stays in the code's unresolved-history list, so draw labels are unchanged. Removing it would change a 1.1.0 instrument, which the commission rules out. |

## Decisions I made where the commission left room (please review)

1. **A search result counts as looking.** Each `bank_find` line shows part of a case, so every family a search returns gets the same scoped exclusion as an opening: only that participant, only that commission. Results are capped at 25 (default 10) so that a search can't use up a participant's pool. If you'd rather a search not exclude anything, that is a one-line change in `workflow._positioned_state`.
2. **One unsealing ends every tied draw's blindness.** Once a seal is unsealed for any draw, the claim is out. So:
   - `bank_unseal` is refused until every draw tied to that seal has registered answers. A tied draw whose every selection attempt failed doesn't block it.
   - Once the seal has been unsealed, no new draw can be tied to it, and no already-tied draw can be selected or opened for the first time.
   - This is what makes the invariant hold for every tied draw, not only the one named in the call.
3. **The claim digest is salted:** `sha256(nonce + "\n" + claim)`. The ledger is displayed by `inspect_sampling_provenance`, and a plain digest of a short claim could be recovered by guessing. The nonce is written to the ledger at unsealing, so anyone can then check the digest.
4. **A seal belongs to its commission.** A draw can only be tied to a seal made under the same commission.
5. **Answers may be registered for any opened draw, sealed or not.** Unsealing applies only to sealed draws.
6. **`bank_unseal` and `bank_amend` have no replay cache.** Every unsealing is recorded, and each amend call appends one note. `bank_answers` replays identical answers and refuses different ones. `bank_seal` is idempotent by request id, and its request record stores only the claim's digest, never the text.

## What was built

- **CascadeLab:**
  - `bank/sealed.py` (new);
  - `bank/shelf.py` (new);
  - `workflow.py`: state from reconciled branch events, scoped exclusions in `select` and `rule_template`, and the spent-seal guards;
  - `living.py`: `open_case` now requires a commission, `draw` accepts `seal_id`, and `exposure_by_kind` reports `reference`, `evaluation` and `global` exposure;
  - `portable.py`: claims, answers, amendments and shelf views are protected artifacts;
  - the everyday CLI commands, the registry, `CHANGES.md`, `VERSION` and the manifest.
- **Bank service:** `/seal`, `/answers`, `/unseal`, `/amend` and `/find`. `/open` now requires `commission`, `/draw` accepts `seal_id`, and `/provenance` shows `sealed_order`. Every refusal names the field and the rule it broke, for example `commission: required, 1-80 characters, …`.
- **Gateway:** the MCP tools `bank_find`, `bank_seal`, `bank_answers`, `bank_unseal` and `bank_amend`, each with its argument rules in its description and a matching REST operation. `bank_open` now requires `commission`, and `bank_draw` accepts `seal_id`. All of them go through `bank_call`, so the `bank` permission is unchanged.
- **Also fixed:** in 1.1.0, a branch's single-case openings were not carried into exclusions after reconciliation. They are now, so the set of exclusions can only grow.

## Test results

- `bin/cascadelab selftest --lean`: **120 tests, all passed, 1 skipped.** Lean 4.35.0 at commit `eb6cafb7…` and N were built fresh in this session through CascadeRuntime, with Mathlib from its cache.
  - The skip is `test_real_bank_initial_state_unresolved_and_exploratory`. The bank companion and the prior-draw metadata are withheld from this copy, so the test was not performed.
- **New tests:**
  - `SealedClaims` (6): the claim never appears in the ledger or the reply; unsealing before the answers is refused; answers are immutable while amendments append; every tied draw must answer, and a spent seal refuses new draws; the order survives export, restore and snapshot validation; the order survives reconciliation, and a branch that answered only after main unsealed is reported as `VIOLATED`.
  - `ReferenceShelf` (8): Will's rule across participant and commission; outside use and authoring stay global; commission is required; holdouts are hidden and nothing about them leaks; descriptions come from the case alone; searches are recorded and count as looking; exposure by kind; scoped exclusions survive restore and reconciliation.
  - `LedgerCompat110` (1).
- **Changed test:** `LivingBank.test_open_records_exact_view_and_excludes_family` now opens under a commission and checks the scoped exclusion. The behavior it tested changed on purpose.
- **`CascadeServer/tests/test_bank_service_1_2.py`:** 5 tests, all passed. The service runs in-process on a synthetic bank; refusals name their fields; the sealed flow and the provenance order are checked; and the gateway's tool and REST tables are read statically.
- **Gateway round trip on a synthetic bank:** I installed the gateway's pinned requirements and called the MCP tools through the real Unix-socket client against the service on a temporary socket.
  - The flow was seal, then a sealed draw, then an unseal that was refused, then answers, unseal, amend, find, open, provenance and exposure.
  - The tool schemas list the required arguments correctly.
  - A token without the `bank` scope is refused.
- **Not run:** `CascadeServer/tests/e2e.sh`, because it targets the live server.

## Ledger compatibility evidence

- **No schema change.** The ledger is still `CASCADELAB-BANK-LEDGER-2`; 1.2.0 adds event kinds only, so no migration was needed.
- **Fixture:** `CascadeLab/tests/fixtures/bank_1_1_0/` was written by the 1.1.0 code, with the script that made it.
  - It exercises authoring, an opening with no commission, an opening with a commission, an outside use and an evaluation draw.
  - It was exported as a handoff snapshot with its protected artifacts. Its head is `4c7aa3f3…` (in `expected.json`).
- **`LedgerCompat110` checks under 1.2.0:**
  - The chain verifies, and `state()` gives exactly the 7 families 1.1.0 excluded, with no scoped exclusions.
  - `validate-snapshot` passes, and `restore` gives a writable main whose first events are identical to the 1.1.0 events.
  - The 1.1.0 head still anchors a trusted check (`verify_chain(trust=head)`).
  - A 1.2.0 draw by a new participant under a new commission still excludes all 7 families.
  - A re-export of the restored copy validates.

## What adoption and deployment will involve

1. Will adopts or declines the candidate, together with the decisions above.
2. **On adoption:** in this order,
   1. record it (for example in an `ADOPTION.md` beside this report);
   2. relabel the `CHANGES.md` entry and `VERSIONS.json`;
   3. regenerate `MANIFEST.sha256`;
   4. merge the PR into `deploy/combined`, and later into `main`, once `infra/cascade-research` and `fix/tool-errors` are there too.
3. **Deploy** from a branch that keeps both of those branches: `CascadeServer/deploy/60-services.sh`, run through `apply.sh`.
   - It copies the gateway, the bank service and the bank's copy of the Lab, then restarts `cascade-bank`, since its code changed.
   - The live ledger needs no migration: it is at seq 9 or later and was written by 1.1.0, so its openings stay global.
4. **After deploying,** check with read-only `bank_status` and `bank_exposure` only. Expect the same head and event count, and the same exclusions. `bank_exposure` will add the `with_*_exposure` counts to its summary.
5. **Things users will notice:**
   - `bank_open` without `commission` is now refused.
   - A retry of a 1.1.0 open request that had no commission is refused too.
   - The new tools appear once the gateway restarts.
6. **Known limits:**
   - Reconciliation doesn't carry protected files, so a claim sealed in an isolated branch can only be unsealed in that branch.
   - An abandoned branch that tied draws to a main seal and was reconciled without answers blocks that seal. Reconciling the branch again with its answers unblocks it.
   - An interrupted opening that is later recovered from the journal stays global, the conservative reading.
