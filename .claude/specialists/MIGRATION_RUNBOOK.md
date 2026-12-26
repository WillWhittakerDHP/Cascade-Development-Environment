# Migration runbook

For [`cascade-migration-assistant`](../agents/cascade-migration-assistant.md), and for anyone doing its work by hand. Each routine below starts from a trigger and ends at a checked branch, a deploy, or a list of decisions for the Owner. None of them adopts anything.

## The ground

- **Two pointers, both the Owner's.** `VERSIONS.json` → `cascade.active_release` names the release in use, and that release's `ordinary_build` names its build. A build's `status` only records how its build went (`candidate`, `verified`, `incompatible`) and never selects it. `scripts/cascade_versions.py --check` enforces this: an adopted release must name a listed, verified build, and an unadopted release must name none. Changing either pointer is an adoption.
- **A release's mathematics never changes.** A *build* is one toolchain and Mathlib for a release, and it never edits a `.lean` file (`foundation_build.py` proves the tree unchanged). Once a port needs a `.lean` change, it is a new release, normally a patch on a `candidate/` branch.
- **Cascade's versioning** ([Cascade README](https://github.com/WillWhittakerDHP/Cascade#releases)):

| Change | Version |
| --- | --- |
| New toolchain, no `.lean` change | Build `X.Y.Z+lean<ver>` under the existing release |
| Compatible correction, including toolchain proof repairs with every statement unchanged | Patch `X.Y.(Z+1)` |
| Compatible extension or new capability | Minor |
| Consequential incompatible change | Major |
| Work available but not adopted | Prerelease `-rc.N` on `candidate/<version>-rc.N` |

  A withdrawn candidate's number is never reused. If a change sits between two rows, choose the name by these rules and name the rule in the commit message.
- **Adoption** is a tag on Cascade plus the change to `active_release` (or to the ordinary build). Both are the Owner's.
- **The corpus travels with the foundation.** The maintained research corpus is built against the foundation, so every Lean or Mathlib change ports it too. Check the full comparison before calling a port a build-only change. Show reviews whose statement, definition closure or glosses changed as outrun.
- **One comparison engine.** Every comparison in this runbook comes from it: between two revisions, two builds, or the last edition and a candidate. It gives each declaration a class (M0 identical, M1 verified migration, M2 checked restatement or strengthening, M3 changed or removed) or an unresolved status with its reason, and the composed migration map σ. Never assemble a comparison by hand where the engine gives it. A changed digest is not a demonstrated change of meaning, and an unresolved item is neither preservation nor loss.
- **Until the edition arrangements are activated**, every routine below keeps the existing Owner authority boundary: a change to adopted mathematics goes through a candidate. After activation, such a change is an ordinary change to the current mathematics, and an edition is a tag of `main` (Routine 9).

- **Deploys** go through `ops_deploy` and cover commits landed on `main` only, one at a time, followed by e2e. Read `ops_deploy_log` first, because other agents deploy too.

## Release rule 1: when a check passes

A release, toolchain or migration check passes only when every applicable required test passes.

- **A skip is valid only on documented grounds that don't depend on the test's outcome.** The test must be inapplicable, and that has to be established independently of how the test turned out. (CascadeLab writes such grounds as `INAPPLICABLE: …`.)
- **Not a skip:** a failure, a timeout, running out of resources, or being unable to run a required test. These are failures, including "environmental" ones.
- **Exceptions:** any exception needs an explicit Owner ruling, recorded with the release. Such a ruling authorizes going ahead despite the failure. It doesn't turn the failure into a pass.

Receipts and release records keep four outcomes distinct:

| Outcome | Meaning |
|---|---|
| Pass | The test established its expected result |
| Skip | The test was legitimately inapplicable, on grounds recorded independently of its outcome |
| Fail | The expected result wasn't established, including timeouts, running out of resources or failing to run |
| Owner exception | Adoption authorized despite an outstanding failure; the failure stays recorded as a failure |

This applies wherever this runbook says a check "must pass": Routine 1 step 5 (toolchain readiness, including the CascadeLab self-test) and every check in Routine 3. Report each check's outcome in these four words; never summarize a failure as "environmental" without an Owner ruling.

For `ops_deploy` and `ops_e2e`, pass a non-empty list of strings for a selection. Omission or `null` selects the full default run. If no work is needed, make no call. Never pass `[]`. The repaired gateway refuses it, but an older gateway can run everything. Use `then_e2e` separately from deploy step numbers.

Steps, and what triggers each:

| Step | Covers | Run after a change to |
|---|---|---|
| 40 | toolchains | `VERSIONS.json` `toolchains` |
| 45 | Lean Beam (for toolchains without a bundled one) | toolchains, `45-beam.sh` |
| 46 | Loogle binary | Pinned source, toolchain or staging script changes. Install the toolchain first (40). Check for deferral while research jobs run. |
| 47 | Loogle index | Only on an authorized `index_build_for` matching the current Mathlib shelf key. Verify the matching binary (46), shelf (52), memory and admission preflight. A pin change alone does not request a build. |
| 50 | foundation builds | `VERSIONS.json` `cascade.builds`, `foundation_build.py`, `sources/` |
| 52 | Mathlib shelf | a build naming a new Mathlib revision |
| 55 | declaration index | any new verified build |
| 60 | gateway, bank, sandbox and commands | Gateway, bank, sandbox, Lab, service config or installed commands (`cascade-job`, `cascade-admin`, `cascade-ops`, `cascade-native-check`). Check `60-services.sh` for affected files. |
| 65 | research service | `CascadeServer/research` |
| 66 | library | `CascadeServer/library` |
| 67 | lessons | `Lessons/`, `CascadeServer/lessons`; also after an adoption, since lessons are checked against the active release |
| 70 | backups | `sbin/cascade-backup`, backup units, schedule, layout or `70-backups.sh` |
| 73 | corpus refresh | `73-corpus-refresh.sh`, `sbin/cascade-corpus-refresh`, its units |

Check the full landed diff from the last verified revision of each affected component and read the step scripts. Table order is not execution order. Run 65 before 60 when the gateway depends on a new memory endpoint.

## Routine 1: Lean or Mathlib publishes a release

1. **Find the pair.** Lean tag and commit; Mathlib's matching tag (`v4.N.0`) and commit. Read Lean's release notes for compiler, elaborator and `noncomputable` changes, and for the checking tools (`lake check`, `--json`).
2. **Trial a build (no `.lean` change).** Prepare a registry change on `migrate/lean<ver>`: add the `toolchains` entry (elan selector, Lean commit, release-tarball digest, bundled tools) and a build `<release>+lean<ver>` with status `candidate`. List it *after* the ordinary build, never before. Once it is on `main`, deploy steps 40 45 50 52. Step 50 builds it and publishes `incompatible` with failed modules, or `verified-build`.
3. **If it compiles unchanged:** report it, keep it `candidate`, and propose to the Owner that it become the ordinary build. Then go to **Toolchain readiness** below before anyone adopts it.
4. **If it fails:** record the failed modules in the registry (`incompatible`, with evidence) and in a `CascadeServer/MIGRATION_<ver>.md` giving each failed module, its first error and the repair. Then do Routine 2 for a patch candidate. Remember that modules importing a failed one were never attempted, so the list is a lower bound.
5. **Toolchain readiness** (before adoption, whatever the outcome):
   - **Admission audit.** It is Lean code. Check a known `sorry` module and a known clean module under the new toolchain. Both must give the right answer.
   - **Beam.** For 4.36+, compare the bundled `lean-beam-mcp`'s version and tool list with the one in use.
   - **CascadeLab sweep.** In a workspace on the new build, run `lab selftest --lean --receipt`, publish the receipt (it lands in `CascadeLab/receipts/<build>/`; keep it in the same change), then run `lab freshness --brief`. Under release rule 1 every instrument must Pass, or Skip on recorded `INAPPLICABLE:` grounds. A Fail is a failure even when it looks environmental; it needs an Owner ruling to proceed, and stays recorded as a failure. Budget: the full sweep took about 3 minutes and stayed inside the 6 GiB job limit on 1.0.1 (5 Dec 2026). **Protected-bank test** (Owner ruling): shared copies, which don't hold the bank companion, record `CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory` as Skip (`PROTECTED INPUT ABSENT`); the question applies everywhere, so the sweep also needs a passing receipt from where the companion lives: on the research server, `ssh cascade-lab cascade-admin lab-protected-receipt` runs `bank-portable` and `bank-roles` as `cascade-bank` against the server's companion and REAL ledger and prints the receipt. Commit it under `CascadeLab/receipts/<build>/` alongside the shared-copy receipt. Without it `freshness` keeps both instruments `unchecked`, and their `trust` sentences say the test is unverified. **`nchecks`** (Owner ruling) is required in CI's release tier, where the scratch tree is built, and not on the research server: **release adoption requires a passing CI-release-tier receipt for `nchecks`** (dispatch `cascade-release-verify.yml` on the new build (its kernel gate is `lake check --from-export` over the whole export; the per-module `leanchecker` replay is advisory, by the Owner's ruling) and commit the receipt it prints between the `CASCADELAB RECEIPT` markers). In the server sweep its entry is Skip, grounds "required only in CI's release tier": a job holds the foundation's Lean alone, so no check runs there.
   - **Pins outside `VERSIONS.json`.** Find every one with `grep -rIn "<old ver>\|<old lean commit>"`, ignoring `sources/` (never rewritten). Known places: `CascadeRuntime/RUNTIME_LOCK.json`, `CascadeRuntime/locks/*.json`, `VERSIONS.json` `runtime`, `CascadeServer/deploy/45-beam.sh`, `CascadeServer/sbin/cascade-job`, tests that name a version, and in Cascade `NATIVE/LEAN` and `NATIVE/BENCH`. Change all of them together, or list the ones that must stay and say why.
   - **CI.** The routine-integration workflow on the new pins.
6. **Per-kernel native check (adoption evidence).** Push `verify/paranoid/<Cascade ref>` (for example `verify/paranoid/candidate/1.0.1-rc.2`), or dispatch `cascade-paranoid-check.yml`. It builds that ref from Cascade's source on a hosted runner, **exports it once**, and runs every kernel the toolchain bundles **alone, on that same export, in its own job and memory cap** (`scripts/native_check.py`, Lake's own commands): `lake check --from-export` (Lean's kernel and the axiom audit), **con-leche and con-ron** (the formally verified kernels), Lean paranoid, lean4lean. Its check run, titled with each kernel's verdict (e.g. `lean ✓ con-leche ✓ con-ron ✓ paranoid ✓ lean4lean ✓ nanoda skipped (needs >33 GiB)`), and its `RESULT.json` (export digest, verdict line, time and max RSS per kernel) are the evidence. Quote each kernel's verdict line; a kernel with no verdict line (OOM, timeout, missing) is not "accepted". **nanoda is skipped by default** (it needs more than ~33 GiB): report it as skipped, which means one fewer independent check, not a failure. For a build already registered and verified on the server, `ops_native_check(build)` runs the same check there (one worker for the verified kernels; hours). Don't run `lake check --paranoid` itself anywhere: it runs nanoda before con-leche and con-ron, so their verdicts are lost when nanoda dies.

## Routine 2: a Cascade candidate (port, repair or carry-forward)

**A consolidation candidate.** A consolidation that changes the foundation (a duplicate definition removed, a name retired, results restated against the surviving construction) is a release candidate. It is never a build and never mixed into a toolchain port. The research lead supplies the change, made in a probe, with [what `migrate` reported](EXISTING_MATHEMATICS.md#what-a-migration-reports). Carry exactly that change onto the candidate branch. The comparison against the release (`assess`) must show exactly it: every declaration removed, renamed or restated appears there, no alias or forwarding wrapper remains, and a difference the change does not account for goes to `cascade-critic`. A removed or renamed name breaks callers outside the foundation, so list the corpus and workspace Lean that uses it and bring the version to the Owner. The candidate adopts nothing: each change to what Cascade says is listed for the Owner with the comparison’s evidence.

1. **Branch.** `release_workspace_create(workspace="<short>", branch="candidate/<version>-rc.<n>", base=<tag or branch>)`. Use `port/<name>` for exploratory work that is not yet a candidate. Use the base the task names. A repair of an adopted release starts from its tag (`v1.0.1`), not from `main` if `main` has moved.
2. **Toolchain edit.** Set `NATIVE/LEAN/lean-toolchain` and the lakefile's Mathlib `rev`. The manifest must pin exactly the server shelf's revisions; if the shelf lacks them, do Routine 1 step 2 first.
3. **Build.** `release_check` (incremental after the first run). Take failures in import order, because a fix low down can clear failures above it.
4. **Repair to the agent's standards.** That means genuine, minimal, all at once, with no aliases. Use `beam` for goals, and `search_theorems` / `find_related_mathlib_results` for renamed or moved Mathlib lemmas. If a failure can only be fixed by changing a statement, a definition or computability, stop on that item. Write it up as a decision, with the smallest alternative, and carry on with the rest.
5. **Evidence**, kept in the branch's `RELEASE_NOTES` (once the branch is pushed, add the per-kernel native check from Routine 1 step 6 for its ref, quoting each kernel's verdict line and the export digest):
   - the final `RELEASE_CHECK.json` (head, Lean tree digest, toolchain, Mathlib revision, failed modules: none, Audit lines, axioms);
   - **axioms before and after**, for every declaration that has them;
   - **the engine's comparison** of every declaration against the base: classes, σ, axioms, computability, attributes and coverage. List M2, M3 and unresolved items. Route only eligible unresolved requirements under Routine 8. Preserve any independently required release review.
   - **the proposed number**, calculated from the comparison against the last edition: patch, minor or major by the table above. While anything is unresolved, give the lower bound and no number;
   - **native checks** where Cascade has them (`NATIVE/LEAN/tests`, benchmarks), and any computability change shown with what evaluates differently;
   - the new `NATIVE_MANIFEST.sha256` digest.
6. **Publish.** `release_publish` with a message naming the version and what changed (it needs the `release` permission; without it, stop and ask the Owner, as for any missing permission). Update the Cascade README's release table row in the same branch, and give the lead the compare link and the full commit. Cascade's `main` moves to that commit when the release is adopted. Don't move it.
7. **Runtime bundle.** CI and deliberate portable verification use a CascadeRuntime bundle pinned by a lock. A release on a new toolchain needs its own bundle before adoption. Build it with the publishing job, not by hand:
   - Push a branch `release/foundation/<ID>` holding `sources/<ID>/` (the exact native source: a reproducible zip of `NATIVE/` plus `NATIVE_MANIFEST.sha256`, with `SHA256SUMS` and `PRODUCER.txt`) and a staged lock `CascadeRuntime/locks/<ID>.json` (source digests, Lean, Mathlib and package pins; no artifacts). That push runs `.github/workflows/foundation-publish.yml`, which runs `scripts/publish-foundation.py`. It provisions everything from official sources on a hosted runner, compiles the foundation fresh, runs `lake check`, packs and smoke-tests every artifact, pins their digests into the lock, and publishes the immutable release `cascade-<ID>-foundation-1` with `FOUNDATION_RECEIPT.json`. 1.0.1 is the worked example (about 30 minutes).
   - **Then test the bundle as a fresh session would, before registering it:** in a clean container, as root, run `scripts/fetch-runtime.sh --foundation <ID> --minimal` and `CascadeLab/bin/cascadelab --foundation <ID> up --bundle <dir> --minimal`, then `cascade-runtime smoke`. Expect `ready: true` and the new Lean accepted. (The out-of-closure Mathlib import fails in `--minimal`, as documented.) This test is what caught the ownership bug that CascadeRuntime 1.1.1 fixed: a bundle packed on a runner recorded uid 1001, and git refused the package checkouts after a root extraction. Don't skip it because the release job passed.
8. **Register.** A registry change in this repository adds the foundation (archive, the pinned lock copied from the release, build key, release tag, bundle and receipt digests), the release as `candidate` or `prerelease` (not adopted, no `ordinary_build`) and its builds. `scripts/foundation.py check --all` and `scripts/cascade_versions.py --check` must pass. Leave `active_release` alone.

## Routine 3: the Owner adopts a release or build

Only with a ruling quoted from the Owner. Then:

0. **Nothing to bring across.** New workspaces start from `main`, so they carry the current CascadeLab, runtime and registry. Check by creating a workspace on the new build (default base) and running `lab status` (it must accept the new Lean) before the pointer moves.
1. **Moving the pointer.** One branch, `adopt/<version>`, holding the `active_release` line and the release's `ordinary_build` (or only `ordinary_build`, for a build adoption), the release's `status: adopted`, the previous release's `status: superseded` with `superseded_by: <version>`, a `cascade.transition` block (`from`, `to`, `opened`, `deployer`, `commission`, and `open`: each kind of thing still on the old release, e.g. the corpus, pinned workspaces, generated documentation, lessons). `deployer` names the one session or connection that deploys while the move is open; no one else deploys until the block is deleted, unless the Owner changes the field. `commission` is the one engineering commission (`CE-nn`) opened for the move. Every sweep write that needs a commission goes under it, and it is stopped when the block is deleted. Quote the Owner's ruling in the commit message. Run `scripts/foundation.py check --all` and `scripts/cascade_versions.py` and paste both outputs. Under the quoted ruling, move Cascade's `main` to the release's commit, tag it, and land the pointer with `scripts/land.py`: the ruling authorizes all three (ENGINEERING.md §5).
2. **Deploy** the landed commit with steps 50 52 55 60 67 (and 40/45 if the toolchain is new), then e2e. Confirm with `get_active_foundation` and `lab_status` that the server reports the new release and build as ordinary. **e2e `deps` fixtures:** its known-answer fixtures (`CascadeServer/tests/deps_check.py`) name declarations of the adopted releases. Before this e2e, confirm each fixture's declarations still exist with the same meaning in the new release (`search_theorems`, `inspect_definition`), and rename or replace them if they don't. Step 55 builds the new build's reference index, and `deps` compares it with the probe on every verified build.
3. **Follow-through.** Prepare each item and report it. Don't adjudicate any of them:
   - **Corpus port.** Do this first, so specialists rarely meet stale files. Build the corpus on the new ordinary build in a workspace named `sweep-<version>-<n>` and compare it with the old build's using the engine. Workspaces receive the composed σ as a synchronization plan, which their investigators apply. If every module compiles and no digest changed, the port is a build change and nothing further is owed. Otherwise sort each module into one of four groups:
     - **compiles unchanged** — nothing to do;
     - **mechanical port** — renamed or moved lemmas (ported to the name `compare.py` finds the same declaration under), elaboration or tactic changes, or `noncomputable` where the release itself made that change. Port these to the repair standards: genuine, minimal, all at once, no aliases, statement digests unchanged, shown by comparison;
     - **meaning question** — the new release changed a definition or statement the module uses, so a digest changes and the result may now mean something else. Don't port these. List each with the declarations involved and the reviews now outrun, for the lead or the Owner to treat as research;
     - **failed before** — already failing on the old build. Don't fix these; list them.

     Make the mechanical ports as a revision of the affected corpus modules under the move's engineering commission (`cascade.transition.commission`). The lead of that commission lands it.
   - **Workspaces.** Existing research workspaces stay pinned to their old build: `workspace_list` marks them `current_build: false`, and their tool results carry `build_currency`. Follow **Routine 3a**. Leave `eng-*` and `e2e-*` workspaces to the engineer (ENGINEERING.md §5).
   - **Stale files reported by specialists**, via a lead, between sweeps: handle them the same way, one module set at a time, and report back to that lead's commission.
   - **Reviews.** Reviews keyed to digests the port left unchanged stand as they were. List the declarations whose digests changed, with the reviews now shown as outrun, for the research.
   - **Generated documentation.** Regenerate the views and the release's documentation from the new release and the ported corpus, each pinned to its inputs (corpus revision, foundation build, generator version). Two runs must agree. Never hand-edit a generated file. Prose already shipped inside a release (1.0.1's `BOOK/`) stays as released.
   - **Instrument contracts (the "meaning question" category for instruments).** In a workspace on the old build, `lab --foundation <old source> contract-review snapshot`; in one on the new build, `lab contract-review snapshot`; publish both under `CascadeLab/contracts/snapshots/`, then `lab contract-review compare OLD NEW --write`. Each instrument flagged `review needed` cites a module, declaration or declaration-type that changed. Don't port or edit it. List each one with its changed items for a judgment (`contract-review clear … --judgment meaning-unchanged|contract-updated`), recorded by whoever reviews it. A passing self-test never clears a flag. `lab freshness` then shows execution and contract state side by side. **Limits:** the script detects changes and guarantees nothing. typeHash covers types, not bodies. Body changes are seen only through module bytes: flagged for cited modules, advisory for modules reached through references. Mathlib changes and anything an instrument relies on without citing are invisible to it.
   - **Lessons.** Tell the Owner the lesson now teaches an older version. Running `cascade-teacher` is the Owner's call.
   - **Closing the transition.** As each kind of follow-through is finished, remove its line from `cascade.transition.open`; delete the whole block when the list is empty, and with it the superseded release: its registry entries, archive, runtime lock, contract snapshot, contract review and receipts. `--check` refuses an empty list, a transition that doesn't lead to the active release, and a previous release left `adopted` with no transition open. The block never selects anything: `active_release` does.
   - **Docs.** Run `python3 -I scripts/cascade_versions.py --sync-docs`: it rewrites every live-doc pointer (`LIVE_DOCS` in that script: README, `GUIDANCE/ENVIRONMENT.md`, `CascadeServer/README.md`) from the registry, and `--check` (CI) fails while any disagrees. `--pointers` lists every place the release is stated. Then update the Cascade README table by hand, and open an `owner-action` issue for anything left to the Owner.

## Routine 3a: workspaces after an adoption

After an adoption, list workspaces with `current_build: false` (`workspace_list`). Leave `eng-*` and `e2e-*` to the engineer.

1. **An active commission's workspace** gets a synchronization plan (`workspace_sync(main="plan")`), which its lead applies.
2. **For a finished commission**, Lean that states or proves something the corpus lacks is integrated through an ordinary revision. Compare with [`existing`](EXISTING_MATHEMATICS.md) and `migrate(action="assess")`. Port mechanical breakage to the repair standards, and give a question of meaning to the lead of the move or the Owner. Restricted material (sealed claims, holdout packets, bank data, held library texts) is never copied or published.
3. **A receipt that needs an old build** names its commit and digest, and engineering replays it.
4. **Verify.** `workspace_list` shows each one retired or on the current build. Report the workspace, its commission, the action and the check. Then propose removing the workspaces line from `cascade.transition.open`.

## Routine 4: deploying an environment change

1. `ops_deploy_log` and `ops_health`: what is live, whether a deploy or e2e is running, and whether the last one failed.
2. Select the steps using the table above. Reconcile the deploy log with served state, since a partial failure can leave the checkout and running services at different revisions. If no steps are needed or the selection is uncertain, stop before calling deploy. Omit steps only for an explicitly intended full deployment.
3. `ops_deploy(commit, steps)`, then `ops_status` until it is done. e2e follows by default. Report the e2e counts. Quote a failure exactly to the lead whose change caused it. Fix-forward is a new change, and you don't roll back yourself.
4. If a call is refused for a missing permission, ask once with `ops_access_request`, give the lead its link for the Owner, and stop. If the Cascade Ops tools are missing altogether, say so and stop.

## Routine 5: the backup drill

Monthly by timer, once at the start of an engineering commission, and once when a store is frozen for a cutover (Owner, 23 Dec 2026), with `ops_backup_drill` (then `ops_status`). Run it at no other time, except as part of an actual recovery or host move ([RECOVERY](../../CascadeServer/RECOVERY.md)); `backup_drill_test.sh` checks a change to `cascade-backup`. A failing check goes in the report with its detail. Stale archives or a broken off-server copy are engineering to fix. The Owner is not asked to test his key or run any drill (decision of 19 Dec 2026): do not make one a precondition of anything.

## Routine 6: watching upstream

`scripts/toolchain_watch.py` compares the newest stable Lean release that has a matching Mathlib tag with the toolchains in `VERSIONS.json`. The `toolchain-watch` workflow runs it every week and opens one issue, titled `[toolchain] …`, for each new pair. That issue is the event. A run that could not read a source fails; it never counts as nothing new. A release candidate (`-rc`), and a Lean release Mathlib has not tagged yet, are mentioned and are not events.

The weekly scheduled task looks for an open `[toolchain]` issue and does not search upstream again. When there is one with no `migrate/` branch, it carries out Routine 1 steps 1–2 up to the checked branch, names the branch in the issue and reports. It deploys nothing until the change is on `main`; adding a candidate build is ordinary engineering, not an adoption. Close the issue when the pair is registered or passed over, saying which. Any engineering session can take an open one. The trial build and the engine's comparison run mechanically at the external boundary. Every class should be M0, and Mathlib's deprecations are mapped to renames. Questions that remain reach the next engineering session (Routine 8).

## Routine 7: reconciling

Run this when anything looks off, and before and after every migration:

- `lab_status` `registry_status` against `server_status` for every build. Any disagreement goes in the report.
- The deployed commit against `main` head: commits not yet deployed, and which steps they need.
- Cascade branches and tags against the README table and `VERSIONS.json` releases.
- `foundation.py check --all`.

Report what disagrees, with the smallest change that would bring the pieces back into agreement. Make the change only if it is ordinary engineering. If it touches anything listed as the Owner's, it goes to the Owner.

## Routine 8: a residual question packet

An investigator's session, or an engineering session, dispatches you when the engine finds a question of your kind that it can't settle (`residual_questions`): why something no longer compiles or executes, whether it can be carried into the next edition, or a required operational repair. A change in computability alone is a finding. Questions about names and successors, equivalence, preservation or dependent reasoning belong with the Lexicographer, Formalizer, Critic or Architect. Refer any that reach you. You arrive with a packet: the comparison, the declarations involved, the consumers the dispatcher can read, the question's kind and your bounded assignment. Work under the dispatcher's commission with your own issued participant ID, and only in its workspace. Being dispatched confers no engineering authority. Name deploys, registry changes and publishing as warranted actions; don't perform them.

1. **Diagnose** the operational obstruction. Cite the engine’s class, context, direction and coverage. Test a proposed mapping with the comparison engine over the full source population under σ. A pure relocation requires complete M0/M1 verification. Standalone `migrate.py verify` cannot certify it. An M2 claim needs its recovery proved in Lean at the pinned digests. Refer mathematical judgments and leave unverified joins unresolved.
2. **Propose the migration** where it is mechanical once classified: a σ for the dispatcher's workspace, run through `migrate` and verified. Don't apply it to `main` yourself. Your revision goes through the same integration check as anyone's.
3. **Refer** what needs mathematical judgment, such as whether a restatement preserves what consumers use, or whether a reuse was intended: to the investigator, `cascade-critic` or Phase C, with the evidence.
4. **Answer whoever dispatched you** (see your definition's Answer), keeping apart whether you could run, what you established, and what action is warranted under whose authority. Record only the question key, the label and the disposition.

A recorded question is not raised again while its evidence is unchanged.

## Routine 9: preparing an edition (after activation)

When Phase C recommends preparing an edition and Will authorizes it, the edition machinery invokes you. Phase C judges the verified candidate.

1. Branch the candidate from `main` at the selected revision, with the edition manifest. Lake builds its roots alone to check closure, including any exceptional exclusion Phase C recommended.
2. Run discovery and consolidation across the whole candidate. Refer mathematical judgments to investigators. Use only established relationships for changes based on genealogy. Verify migrations, callers and coverage on the final tree. Build and check it under Routine 2 steps 3–8, including the release check, kernels, runtime bundle and registration.
3. Produce the comparison against the last edition, the migration package (σ as the comparison computes it, with the classes) and the calculated number. Resolve required comparisons and consolidations before numbering. An examined conjecture may remain open.
4. Bring the candidate, its evidence and the number to Phase C and Will. Will adopts. Routine 3 follows adoption.

