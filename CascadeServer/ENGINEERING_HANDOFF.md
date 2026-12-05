# Engineering handoff (lead engineer)

Read this first if you're the next lead engineer. Updated **5 December 2026, ~15:45 UTC** (fifth session, second day, top section); **~01:45 UTC** (fifth session); **4 December, ~21:45 UTC** (1.0.1 adoption, top section); **~16:50 UTC** (fourth session: "Next engineer" and its own section); before that **~13:20 UTC** (third session's section and Toolchains); the "Now" section **~06:55 UTC** (it said "evening"); the rest **~06:30 UTC**, by the session that took over on 4 December (05:37 UTC); before that by the session that took over on 3 December. Working notes for the Owner are in [NOTES_DESIGN_PRESSURE.md](NOTES_DESIGN_PRESSURE.md). The approved design in flight is [DESIGN_COMMISSIONS.md](DESIGN_COMMISSIONS.md). **It is only on PR #79's branch `design/commissions-handoffs` until the Owner merges #79** (still open at 05:40 UTC, 4 Dec).

## Next engineer: start here (updated 5 December, ~15:45 UTC; fifth session, second day)
- **Live:** `ee0c4aa`, deployed with steps 60 (op `deploy-20261205T152558Z-2fd323`, e2e **47/47**). Step 50 ran at `0a8ec0d` (op `deploy-20261205T145017Z-aefd21`).
- **e2e and revoked tokens:** e2e keeps its token in `/root/.cascade-e2e-token`. When the Owner revoked `t9cb170cd` this morning, a run reported 25/22 because every authenticated check got 401. #180 makes e2e replace a stored token that no longer authenticates. Every run since: 47/47.
- **Every open PR is closed.** The Owner said to accept all merge requests. Merged: #124, #36, #83 and #81 (CLAUDE.md conflicts resolved, keeping both the research-memory paragraph and the visibility section), #98 (after #171). #6 and #7 were accepted through #172: their unique material (`RESEARCH/register-recovery`, `RESEARCH/gen9-coverage`) is on main unchanged and elaborates on 1.0.1. They were then closed rather than merged, because merging them would have overwritten the register reconciled through #21.
- **New today:**
  - **`lean_verify(workspace, files, paranoid)`** (#179; design in `proposals/lean-verify/`): `lean_check` plus a replay of each compiled research module through `leanchecker` (and `leanchecker-paranoid`), with a receipt at `RECEIPTS/verify/<path>.json`. Live negative control: a planted `False` theorem (`addDeclCore`, check off) elaborates and passes the axiom audit, and the replay rejects it.
  - **`ops_connect_code`** (#174): approve a connection without SSH; never owner codes.
  - **`lake check`** (#175, #181, #182): allowed in the `lake` tool, with no options. The job sandbox now has every mount point Lake's sandbox uses (`/root`, `/run/user`, `/var`) and a system gitconfig (Lake's sandbox clears `GIT_CONFIG_*`).
  - **Step 50** (#176, #177): every verified build carries `lake_check` in `identity.json`. Both are accepted: 1.0.0+4.35 in 465 s, 1.0.1+4.36 in 458 s, axioms propext, Quot.sound, Classical.choice. Registry and server build statuses are compared, and a contradiction stops the deploy.
  - **Registry** (#173, #177): release status `superseded` (1.0.0, `superseded_by` 1.0.1); `cascade.transition` records the open 1.0.0 → 1.0.1 move with four open items; build status `candidate`; full toolchain pins (lean4.35.0 tarball `7289597a…`).
  - **Live-doc pointers** (#170): `cascade_versions.py --check` holds the README, ENVIRONMENT and server README to the registry.
  - **research-lean:** `RESEARCH/` (#165) and `COMMISSIONS/LIB-*` (#171) Lean are current research.
  - **Critic gets Beam** (#178).
- **`lake check` in a workspace job works** (workspace `eng-101-check`, build 1.0.1): accepted in 442 s, axioms propext, Quot.sound, Classical.choice. But it **peaked at 5,990 MiB of the 6 GiB job limit** (notes R-1). A bigger project would be killed: raise `CASCADE_JOB_MEM`, or keep `lake check` for builds (step 50) and use `lean_verify` for research.
- **Measured:**
  - **Release check:** `release_check` on `candidate/server-trial` (a Cascade 1.0.1 checkout, never published): ok, 3,852 jobs, 411 s, **peak 5.02 GiB** of the 6 GiB job limit. Release workspaces are usable for proof repairs, with about 1 GiB of headroom.
  - **Server native check:** `ops_native_check` on 1.0.1: every kernel accepts, nanoda skipped; con-ron peaked at 6,984 MiB on one worker, just under its 7G cap.
- **Workspaces retired:** rr-test, rr-source-test, rs-decl-test, eng-native-check, sweep-101, sweep-100-base, eng-sar-101, eng-release-trial (files kept under `.retired`).
- **Still the Owner's:** the decisions under "Waiting on the Owner" below, and the transition's open items (records at 1.0.0, pinned workspaces, BRG-0001/0002, the lesson). This session's token `t412cd2e0` is still live until he revokes it.

## Earlier start-here (5 December, ~01:45 UTC; fifth session)
- **Live:** `d9c04eb` (#163, #164), steps 60 67, op `deploy-20261205T010103Z-d37ca6` by `lead-engineer-5`; e2e **47/47** (01:06 UTC) on a **fresh e2e pair on `1.0.1+lean4.36.0`** (`e2e-a/b-1796432527`, commission CE-99; the 1.0.0 pair was retired by #163). **This is the end-to-end proof of 1.0.1.**
- **Backup drill** (op `backup-20261205T005344Z-39c3e7`, 00:53 UTC): every check ok (recovery recipients, offsite, bank restored into a scratch copy and validated against head `d3710eff…`, research, library, lessons, lab; archives 0 h old). Not provable by the drill: that the Owner's recovery key decrypts. `ops_health` shows the drill line.
- **`ops` for engineering sessions:** a claude.ai reconnect replaces the account's grant and drops `ops` unless approved with a `--ops` code (notes S-9, #164: `how_to_refresh` now says so). This session used a static token issued by the Owner for it (`t412cd2e0`, `ops` only, kept out of the transcript) over REST: **revoke it when the session ends.**
- **`research/book-iii` sync (#162) is blocked:** its research CI refused `RESEARCH/SecondAssemblyRecovery/*.lean` (no automatic foundation; committed straight to main). They elaborate on 1.0.1 (workspace `eng-sar-101`). **#165** makes `RESEARCH/**.lean` current research; after it merges, bring main into #162 again and let its CI run.
- **Per-kernel native check (#167):** export once, each bundled kernel in its own job and cgroup, con-leche and con-ron first, nanoda skipped by default (>33 GiB). Runs on `v1.0.0` and `candidate/1.0.1-rc.2` in progress; results go on #167 and into notes V-7. Server operation (`ops_native_check`) next.
- **Tokens (S-8, corrected):** 5 live, not 34 (`token list` showed expired OAuth tokens as active; #164 marks them). Three never expire: `t9cb170cd` (exposed in `ps`), `tefd86aac` (pasted in chat), `t502efb4e` (cloud env), plus this session's `t412cd2e0`.
- **The `v1.0.1` tag still doesn't exist on Cascade** (checked 01:00 UTC); the registry and `inspect_definition` links name it.

## Earlier start-here (4 December, ~21:45 UTC)
**1.0.1 is adopted (21:25 UTC).** Owner, 13:58 EST: "Adopt 1.0.1: `active_release` → `1.0.1`, ordinary build `1.0.1+lean4.36.0`." #150 merged (`36911fd`), deployed with step 60 (op `deploy-20261204T212231Z-7a41f0`); e2e **47/47** (21:34 UTC). Before it:
- #149 brought `main` into `research/book-iii`. In `.claude/*` main's versions were taken; `COMMISSIONS/README.md` keeps book-iii's A12–A16 rows plus a LIB-P01 row that flags the A15 number clash **for the Owner**.
- #151: main had lost `inverted_control` from `scripts/research-lean.py` (dropped by `1d2f259`; the server's `elab.py` still called it). Restored.
- #158: **behaviour change in 1.0.1.** Lean 4.36's JSON parser rejects duplicate object keys, where 4.35 kept the last. N under 1.0.1 refuses such input files, and the Lab reports them `file_rejected`. Lab tests are now version-aware; MATH_RETURN O-4 records it.
- **Other deployers now use `ops`** (`oauth:Claude`, `oauth:ChatGPT`, from 19:46). Check `cascade-ops status` for a running op before deploying. Deploys need the **full** commit SHA: a mistyped short SHA fails with exit 128 (one did, 21:19).
- Still open: the `v1.0.1` tag on Cascade `d5e0bc5` (the Owner's); the sweep after adoption (workspaces pinned to 1.0.0, `checked_against`, lessons via the teacher); revoking `t9cb170cd`.

## Earlier start-here (4 December, ~16:50 UTC)
**State:** `66f6675` deployed 16:45 UTC (steps 52 60 65, by `lead-engineer-4`): #133 (ops through the gateway), #135 (retrieval fix, another agent's), #136 (release workspaces). e2e through `cascade-ops` (op `e2e-20261204T164646Z-af80c2`): **37 passed, 3 failed**, all three in the new `release` step: the release tools' REST entries took `ws`, not `workspace` (MCP unaffected). Fix **#137**: merge, deploy step 60, e2e (expect 40/40). **Deploy with `ops_deploy` from now on** (it runs e2e after) once your connection has `ops`; SSH only for break-glass.

**1.0.1 readiness (4 Dec, 18:40 UTC).** Live: `02e507b` (deploy op `deploy-20261204T182807Z-c89145`; its e2e result wasn't read: the Mac's bridge dropped. Read it with `ops_status` or `cascade-ops status`). Earlier today: `4e653ca` (1.0.1 registered, built and indexed on the server: `1.0.1+lean4.36.0-1657eb89…` verified-build) with e2e 40/40.
- Done: admission audit and Beam on 4.36 (T-4, V-9); CascadeLab 1.2.2 (#140); runtime bundle `cascade-1.0.1-foundation-1` + registration + CascadeRuntime 1.1.1 (#146); #142 (T-1, explicit `ordinary_build`), #141 (migration assistant), #145 (build currency) merged; Cascade PR #2 merged (`d5e0bc5`).
- **Proved in a real workspace on build 1.0.1** (`eng-101-check`, base `main`): `lean_check` admits a clean module and refuses a `sorry` one; `lab --foundation 1.0.1 status` expects and accepts Lean 4.36.0; Beam (4.36 bundled) `lean_sync` + `lean_goals` work.
- **Gap before the move: `research/book-iii`** (the default base of every research workspace, and the branch whose CI checks Book III research) is 187 commits behind `main`: it carries CascadeLab 1.1.0 (4.35-only) and the old registry. After `active_release` → 1.0.1, `lab` in a default workspace would refuse Lean 4.36, and research CI on that branch would keep checking against 1.0.0. Syncing `main` into it conflicts only in the specialists' agent files and return contract (add/add, 1-2 lines each) and `COMMISSIONS/README.md`: the Owner's to resolve (judgment content).
- **The move itself (Owner):** tag `v1.0.1` on Cascade `d5e0bc5`; sync `research/book-iii`; then one PR setting `active_release` = `1.0.1`, release 1.0.1 `status` and `ordinary_build` = `1.0.1+lean4.36.0` (#142's rule); deploy step 60; e2e. Open: #144 (paranoid on a hosted runner; its 1.0.1 run was still going).

**Owner actions waiting (item 0):** (1) give the operating connection `ops`: `cascade-admin connect-code --ops` (then approve the connection with it) or `cascade-admin token create NAME ops` for a cloud environment; (2) `cascade-admin release key`, add the printed key to Cascade as a deploy key with write access, and a ruleset on Cascade protecting `main` and `v*` tags; until then `release_publish` commits but can't push; (3) revoke `t9cb170cd` (exposed in `ps`, notes S-7; e2e makes a fresh one).

**0. Take the Owner's Mac out of the loop** — **a and b built and live (16:45 UTC); c inventoried (notes M-1).** Original text below.
**0 (as written).** Take the Owner's Mac out of the loop (Owner, 4 Dec: "this should all be clouded and consolidated": server and GitHub).** First priority. **The Owner approved a, b and c (4 Dec, 13:55 UTC).** Build a and b; propose designs only where they change how research tools behave.
- **Why the Mac is still needed (verified 13:45 UTC):** it is the only admin route (SSH through Desktop Commander). Cloud sessions have no `ssh` and can't reach Mathlib's cache (`lakecache.blob.core.windows.net`, `mathlib4.lean-cache.cloud`: refused); GitHub release downloads work. The server's workspaces only do research on top of a verified foundation: nobody can edit Cascade's own sources or build an unverified toolchain there, so release work (e.g. the 4.36 proof repairs) has had nowhere to run except the Mac.
- **a. Operations through the gateway.** An `ops` scope (not grantable over OAuth; tokens issued by `cascade-admin`) with tools that wrap what exists: `deploy(commit, steps)` → `apply.sh` (its merged-only rule, lock and log unchanged), `e2e`, `health`, `deploy_log`, `research_reconcile`. Cloud agents use the connector they already have. SSH from the Mac stays as break-glass and for recovery only.
- **b. Release-candidate workspaces.** A workspace holding a Cascade checkout at a branch, on any registered toolchain including a candidate (T-2), Mathlib from the server's own cache, `lake build` and the audits in the sandbox, results pushed to a Cascade branch. This is where proof-repair and migration threads work.
- **c. One source of truth.** Agents read state from `lab_status` / the gateway and GitHub, never Drive. Drive's `CURRENT_HEAD.txt` is stale (records `addf3aa7…`, 3 Dec; the live bank head was `d3710eff…`, 25 events, at 12:51): **done 13:57 UTC:** renamed `SUPERSEDED_CURRENT_HEAD_2026-12-03.txt`, locked, with a description pointing to the server (nothing deleted); the server's encrypted backups (private repo `Cascade-Case-Bank`, `HEAD.txt`) already carry each head. Still to do: inventory the rest of that Drive folder (e.g. `WRITER_RECORD_2026-12-03_research-server.txt`) and the prompts, skills and docs that send agents to the Mac or Drive; propose corrections to skills and specialists to the Owner.

**1. Lean-native checking (`lake check`, `--paranoid`, `lake comparator`): complement, don't replace.** Already in the 4.35.0 toolchain the server runs (notes V-1 to V-5).
- a. Measure on the server: `lake check` and `--paranoid` on Cascade 1.0.0 (time, peak memory; 11 GiB RAM). Nothing has run there yet.
- b. Sandbox: `lake check` starts its own `bwrap`; inside our job sandbox (caps dropped, `no_new_privs`) it probably can't. Test; the likely design is `leanexport` in the workspace job, then `lake check --from-export` in a separate no-network job.
- c. A gateway tool (verify: standard / paranoid / comparator) that leaves a receipt (source revision, build_id, checkers, axioms, outcome, time) that research and library records can cite. Whether it needs a commission is the Owner's call.
- d. Deploy: step 50 runs a standard `lake check` on each new build and records it in `identity.json`; `--paranoid` as adoption evidence.
- e. Keep: `#audit_compiler_substitutions` (`lake check` passes a lying `implemented_by`, V-3), route checks, and the fast `sorry` audit for everyday checks. `lake check` replaces nothing until a–d are measured.
- f. Comparator: the mechanism is engineering; which statements form a challenge is research or the Owner's.
- g. 4.37 adds `--json` (#16019) and axioms-before-kernels (#15762): parse text until then.

**2. Lean Beam.** The server runs Beam v0.2.0 built for 4.35 (step 45) behind the `beam` tool; e2e passes Beam. 4.36+ bundle `lean-beam-mcp`, used automatically for those builds. Open: compare the bundled Beam's version and tool list with ours before any 4.36 build; which specialists get `beam` (formalizer has it, critic doesn't): a proposal to the Owner, not an edit.

**3. Toolchain registry (before any new build is registered):** T-1 (a build marked verified can become the ordinary build by list order: make the ordinary build explicit), T-2 (a `candidate` status; reconcile registry vs server status), T-3 (CascadeLab and runtime accept only 4.35.0), T-4 (build-time control for the admission audit), T-5.

**4. 4.36 migration.** Proof repairs are a separate thread (prompt given to the Owner 4 Dec): candidate `1.0.1-rc.2`, evidence, PR. Engineering's part afterwards: lift T-3 pins, register the build as a candidate, build and verify on the server, paranoid evidence for adoption. Owner decisions: the `ctorIdx` audit policy (`proposals/ctoridx-audit/`, V-6) and `Question.field` noncomputable.

**5. Operations.** E-1: e2e isn't covered by the deploy lock (another agent's deploy broke a run). The Lessons agent appended to `/etc/cascade/server.env` by hand (backup `.bak-lessons`): check that `config/server.env.example` documents those keys. #129 is that agent's.

**6. Owner's queue:** #124 review; token `tefd86aac` stays until he confirms the cloud environment uses `t502efb4e`; BRG-0001 reassessment; the 10 `argued` grades from the migration; then the register transition (reconciliation is otherwise clean, 267/277 with #130).

## Fourth session, 4 December (13:35–16:50 UTC): read this first
- **Parallel session:** another `lead-engineer` session deployed `4cff006` (13:38) and `e53e24c` (13:52), ran e2e 35/1 then 36/36, and wrote #131/#132 (notes P-10). This session deploys as `lead-engineer-4`.
- **Item 0a, #133 (live):** `ops` permission (only from `cascade-admin`: token, or `connect-code --ops`; never on the approval page; admin includes it). Tools `ops_deploy` (apply.sh's rules; no `--unmerged`/`--rollback`/steps 00-10; then e2e), `ops_e2e`, `ops_status`, `ops_health`, `ops_deploy_log`, `ops_reconcile`, through root helper `/usr/local/sbin/cascade-ops` (own systemd units; records in `/var/log/cascade/ops/`). E-1 fixed: e2e holds the deploy lock. S-7 fixed: e2e tokens via header files (verified live: no token in `ps`).
- **Item 0b, #136 (live):** `release_workspace_create` / `release_check` / `release_publish`. Cascade checkout on `candidate/*` or `port/*`; NATIVE/LEAN mounted as `/lab/foundation`, so `file_*`, `lake`, `beam`, `lean_snippet` work. Mathlib shelf (step 52, hard links): `lean4.35.0--56a00585…` and `lean4.36.0--fc4f59e5…` built 16:45. Owner's answers: deploy key + ruleset; informal. **Not yet exercised beyond e2e's light step:** run a full `release_check` on a `candidate/server-trial` branch from `main` (expect ~7 min, measure memory against the 6G job limit) before telling threads to move.
- **Threads to move (when 0b is proven and the key is installed):** the 4.36 proof-repair thread (`candidate/1.0.1-rc.2` already exists on Cascade, pushed from the Mac). Its note: "Work on the server: `release_workspace_create(workspace="rc2-repairs", branch="candidate/1.0.1-rc.2")`, edit with `file_write`, build with `release_check` (or `lake build`), inspect with `beam`, push with `release_publish`; no Mac, no Drive." Draft, for the Owner to send.
- **Item 0c (notes M-1):** specialists and phase skills have no Mac/Drive steps. `ledger/README.md` and `Lessons/README.md` corrected in the docs PR. Open for the Owner: mark the two Drive snapshots and the writer record superseded; an `ops_connect_code` tool so approvals don't need SSH.
- **Item 1 (measured, notes V-7):** standard `lake check` on 1.0.0: exit 0, kernel accepts, axioms = Audit's three, 543 s, 1.76 GiB largest process. `--paranoid` (unit `native-check-paranoid-20261204T154320Z`, started 15:43): paranoid kernel and lean4lean accept 234,468 declarations; nanoda onward still running at 16:42; peak anon ~9 GiB, so paranoid is an ops-level job, not a research one. Nested bwrap works inside job sandboxes (V-4 refuted). Results: `sudo bash ~/native-check/measure.sh status` on the server; harness in `proposals/native-check/`. Engineering workspace `eng-native-check` holds the bwrap probe.
- **Not done:** items 1b's full in-sandbox `lake check`, 1c design (verify tool + receipt), 2 (Beam), 3 (registry).

## Third session, 4 December (07:00–13:20 UTC)
- **Deployed:** `e3af23a` (main head: #117–#126), steps `65 66 60 67`, `ok` 12:52:57 UTC (lead-engineer). Live before: `e2618b5`.
- **A second deployer ran during e2e:** "Claude (Lessons)" appended LESSONS settings to `/etc/cascade/server.env` (backup `server.env.bak-lessons`) and ran `apply.sh e3af23a 67 70` at 12:55:05 (`ok` 12:55:41). Step 67 restarted the gateway and cancelled e2e's jobs: 4 Lean/sandbox tests failed with connection refused. The deploy lock doesn't cover e2e. Told the Owner. It also opened #129 (`lessons/word-links`).
- **e2e, clean rerun (13:00–13:08):** 35 passed, 1 failed: "record without a commission refused" is stale since #117 (recording is informal). Fix: **#128** (probes a review instead; and e2e now exits non-zero on failure, it always exited 0).
- **Reconcile (13:05):** `cascade-admin research reconcile` said 197/277 faithful. The 80 were: 58 bodies differing only in link targets (relative → permalink at `698ba9569117`), 47 `relates` links stored once on the other record, 10 grades. **#130** fixes the first two (checked, not waived); run read-only from its commit: **267/277**, 0 bodies differing, 0 relations missing. The 10 left are `argued` grades on records whose originals mention no Lean: the Owner's review. 291 in the earlier case-text scan = 278 records + 11 views + `FORMAT.md` + README [S, not checked against the scan's code].
- **Health 12:51:** all six services and the backup timer active; 251 GB free; memory 278 records valid, pushed.
- **Cascade repository (not in the earlier handoff):** `1.0.1-rc.1`, the 4.36.0 port, was merged (`325db8f`) and then reverted by the Owner (`744acf8`, "repairs to be redone as genuine proofs"). `MIGRATION_4.36.md`'s "no compatibility candidate has been prepared" is out of date on that point.
- **"4.60.0" was a slip:** the subject is Lean's checking commands and the 4.36 audit flag (notes V-1 to V-6). There is no 4.60 upstream.
- **`ctorIdx` lookalike control (Owner's idea):** the reverted exemption passes 5 of 6 planted lookalikes; a regenerate-and-compare check rejects all and passes genuine pairs. Proposal and runnable controls: `CascadeServer/proposals/ctoridx-audit/` (V-6). For `Audit.lean`, which is the Owner's.
- Open PRs: #127 (this handoff), #128, #130 (mine); #129 (Lessons agent). #124 waits on the Owner.
- **Toolchain survey (this session's subject):** see "Toolchains" below and notes T-1 to T-6.
- Workspaces: 13 listed, 10 active, every one pinned to `1.0.0+lean4.35.0-9c03b66968fedf4a`; all `commission: null` (made before binding).
- Doc fix: the header's "#79 still open" is stale; #79 is merged and live (06:22 deploy).

- **Correction (Owner, 07:05 UTC):** the subject is Lean's checking commands (`lake check`, `--paranoid`, `lake comparator`), and the 4.36 audit flag; not a release called 4.60. Findings in notes V-1 to V-5.

## Toolchains: how the server handles them today
- **Registry.** `VERSIONS.json`: `toolchains` (elan selector + Lean commit), `cascade.builds` (release, toolchain, `mathlib_rev`, adaptation, a hand-set `status`), and each release's ordered `builds` list. `scripts/cascade_versions.py` `ordinary_build()` takes the **first listed build whose registry status is `verified`**; no fallback.
- **Registering a build:** add the toolchain and the build to `VERSIONS.json` and list it under the release (PR, merge). Deploy then: step 40 installs every registered toolchain and refuses a commit mismatch; 45 builds Lean Beam v0.2.0 for toolchains without a bundled `lean-beam-mcp` (4.36+ bundle it); 50 runs `foundation_build.py` for every registered build not present (extract the pinned archive, verify the manifest, change only `lean-toolchain`, the lakefile Mathlib `rev` and the Lake-regenerated manifest, prove no `.lean` changed, `cache get`, `lake build`); it publishes `STORE/<build_id>` with `identity.json` `status` `verified-build` or `incompatible` (exit 2, still published as evidence); 55 indexes declarations of verified builds only.
- **Checking:** the server's verdict is `identity.json`; the registry's is `VERSIONS.json` `status`. `lab_status` shows both (`registry_status`, `server_status`). Step 50 fails the deploy only if the active release's ordinary build is absent or unverified; `workspace_create` refuses a build that isn't `verified-build` here.
- **Workspaces** pin `release`, `build_id` and `toolchain` at creation (`core.create_ws`, `cascade-job ws-create`) and keep them. `cascade-job` puts that toolchain's `bin` first on `PATH` in the sandbox; the `beam` profile uses the toolchain's bundled Beam if present, else the shared v0.2.0 build.
- **Checks and the admission audit** (`sandbox/elab.py` → `scripts/research-lean.py` `admission_audit`) run on the workspace's toolchain. The audit is itself a Lean metaprogram (`env.constants`, `getModuleIdxFor?`, `header.moduleNames`, `collectAxioms`), so a new toolchain must be checked for the audit as well as for Cascade.
- **CascadeLibrary:** `library_rebuild` runs in the named workspace. `mode=lakefile` (`elab.py lakebuild`) requires the companion's `cascade` requirement to be the release's tag commit, and serves Mathlib and the other packages from the workspace foundation's checkouts, offline (`MATHLIB_NO_CACHE_ON_UPDATE=1`, #120).
- **Pinned to 4.35.0 outside `VERSIONS.json`:** `CascadeLab/cascadelab/__init__.py` `LEAN_VERSION` (and `env.py` refuses any other Lean), `CascadeRuntime` locks (`RUNTIME_LOCK.json`, `locks/N-r2.json`), `VERSIONS.json` `runtime`, `ci/lean-smoke`, and the Cascade repository's `NATIVE/LEAN` and `NATIVE/BENCH` `lean-toolchain` and lakefile Mathlib `rev`.

## Live state
- **Deployed:** `main` via `apply.sh`. `apply.sh --log` shows every deploy: who, commit, steps and result.
  - The guard refuses concurrent deploys, unmerged commits and deploys that would drop the live commit.
  - Three agents deploy (lead engineer, CascadeLibrary, sometimes the register migration). All go through the guard.
- **Run e2e after every deploy:** `sudo bash /opt/cascade/src/CascadeServer/tests/e2e.sh`. The `bank` step skips itself on the real bank.
  - 1.1.1 broke Lean checks for about 10 minutes because e2e wasn't run after step 60 (#82 fixed it).
- **CascadeLab 1.2.0 adopted and live** (sealed claims, reference shelf; `COMMISSIONS/CascadeLab-1.2.0/ADOPTION.md`); post-deploy: same head, 11 events, 81 excluded families.
- **Bank:** real Gen 9, ledger head `91a222a4…`, 19 events, 84 excluded families (05:37 UTC, 4 Dec). Events 11–18 are LIB-P01's sealed examination (`lib-p01-banker1-draw1`, 3 genuine families, closed), research work by PR #98's commission, not a test. Earlier: head `88396552…`, 11 events. Test batch `b3a01-bankertest-002` closed (`withdrawn`). Never draw genuine families for testing: use `CascadeServer/tests/bank_close_test.py` (synthetic, in-process).
- **Research memory:** private repository `WillWhittakerDHP/Cascade-Research-Memory`, branch `research-memory`. Its key is only there; `Cascade` has no deploy keys. Both `Cascade` and this repository are public **on purpose** (Owner's decision; see CLAUDE.md): don't flag it.
- **CascadeLab 1.1.1:** every tool resolves its foundation from `VERSIONS.json` `cascade.active_release` (`scripts/foundation.py`; `cascade_versions.py` for builds). There is no `adopted` key.
- **Case text is not protected** (Owner, 4 December 2026): the gateway no longer checks publishes, memory writes or library registrations for case text, and the bank's `/contains_protected` is gone. `workspace_publish` still refuses the bank's own data files by their byte markers (snapshots, reader packets, the companion archive).

## Now (4 December, ~evening UTC): read this first
- **Merged but not deployed:** #117 (informal writes; claim types), #118 (capabilities in `lab_status`), #119 (progressive retrieval), #122/#123 (migration reconciler, `cascade-admin research reconcile`), #125 (README split into README + OPERATIONS.md, docs only). #120/#121 (CascadeLibrary) may already be deployed by that agent: check `apply.sh --log`.
- **Blocked:** the Owner's Mac (the only route to the server) is offline. The last attempt, `apply.sh 0bc5ad4 65 66 60`, timed out on the bridge; `lab_status` has no `capabilities` field, so it didn't take. **When the Mac returns:** `apply.sh --log`; then `apply.sh <main head> 65 66 60` (add 67 if `Lessons/` changed since the last deploy); then e2e; then `cascade-admin research reconcile` and report its fidelity to the Owner (and why the case-text scan counted 291 records against 278 migrated: probably views and commission files, verify).
- **Open for the Owner:** #124 (specialist depth; archivist SYNTHESIZE and EXPAND), a proposal, not to be merged by engineers. #98 (LIB-P01, now B3-A15) is research, not ours.
- **BRG-0001 shows unassessed** after the CE-01 lakefile build event (#110's live failure, fixed by #120/#121). It needs reassessing by a library commission.
- **Tokens:** `te6c0d66b` and `ta8e7bca3` revoked; `t9cb170cd` is e2e's standing token; `tefd86aac` stays until the Owner confirms the cloud env uses `t502efb4e`.
- **Still to do:** register transition (#81 on `research/book-iii`, #83 on main) after reconciliation; live retrieval demonstrations (state, bearer attribution, local/global); backup restore test (O-4); clarify what `migrated` means (transcription checked vs Owner review).

## Earlier: in flight on the morning of 4 December (all merged since as #104, #105, #107, #108)
- **Step 3 of #79, commission binding:** branch `server/commission-binding`, PR to the Owner. Every bank, research, library and workspace write needs an open commission and an issued participant; a stopped commission refuses its lead only. Not deployed until merged. **After it deploys, no research write works until a commission is opened in the lab:** at 05:40 UTC the only registered commissions were the closed compaction tests B9-A98 and B9-A99. LIB-P01 (free-text commission) can't write under that name. Deploy order: `apply.sh <commit> 65 60` (memory first, so the gateway's check finds `/commission/check`). e2e then opens its own engineering commission **CE-99** once (engineering commissions are `CE-nn`, the Owner's choice), with a temporary memory token.
- **Role rules:** branch `server/role-rules` (stacked on #104). Specialists can't settle; a librarian can't assess; a reviewer can't be anyone who wrote the formalization (commission + participant); `mark_reviewed` only from an **Owner connection** (`connect-code --owner`, `token create … --owner`). After deploy the Owner needs a new connection approved with an `--owner` code to mark records reviewed over MCP.
- **Resolution gate (reshaped 4 Dec after the Owner's CascadeResearch brief §7):** branch `server/resolution-gate`. Ordinary settlements aren't gated but keep their grounds (`resolution`: scope, ledger-verified evidence, independent reviews, `examined`), shown in search and views. `conclusion=true` is held to the firm rule (scope, a qualifying draw under the settling line, a `research_review` from another commission at the current revision). A revision withdraws a conclusion and marks an ordinary settlement `revised_since`.
- **Request-ID rule:** branch `server/request-id-docs` (stacked on the gate). Request ids are 6-64 of `[A-Za-z0-9._-]`, **starting with a letter** (Owner, 4 Dec; previously a letter or digit). `core.REQUEST_ID_RULE` is appended to every tool that takes one; the bank, memory and library enforce the same pattern.

## Waiting on the Owner
- #79 (design): approved, for the Owner to merge. One open question: does `participant_id` survive as an optional role label inside a commission, or do the per-participant rules become per commission?
- **Participant ids (Owner, 4 Dec):** kept; the lead issues them with `participant_issue` (role + creation order in the commission, e.g. `critic-2`); the phase comes from the commission number's letter (A/B → phase skill).
- #86 (commission records and tools, #79 step 1) merged and **live** (deployed steps 60, 65).
- **#90 (hooks) merged, deployed and tested in a real cloud session** (evidence in #90's comments): the stop holds with the notice ignored; a background specialist filed 9 s after the stop; the transcript is on the server. Follow-ups #94 (B3-A-14 accepted), #95 (start note on the first prompt) and #99 (return metadata; ToolSearch allowed) are live.
- **Hooks only run in a Claude Code session on `main` (or a branch of it).** A session that came up on the stale branch `cl03/deployment` had no agents and no hooks. The lab variables are read at session start.
- Token `tefd86aac` (pasted in chat) is still active. The Owner revokes it once the cloud environment uses `t502efb4e`.
- #53 and #54 are superseded by #76 and can be closed.

## Next work (in order)
1. Compaction commission, per #79: records and tools (#86, live), hooks (#90, live, tested), then (lead **and** specialists stop), **step 3**: every mutating bank, research, library and workspace call requires an open commission and an issued participant. This changes tool signatures (`bank_add`, `bank_flag`, `bank_retire` and the `research_*` writes gain `commission`/`participant_id`), so the specialists' `tools:` and RETURN_CONTRACT must change in the same PR; propose the brief changes to the Owner, don't edit judgment content. Then connection binding and audit, then the resolution gate (settle needs scope, a linked closed draw, and a review from another commission after the last revision). Each step is a PR; **don't merge your own PRs for this commission.**
2. Engineering to-dos (the Owner's list, 3 December):
   - library role rules and research restrictions (these wait on commission identity);
   - the request-ID rule documented on every tool;
   - 1.2.0 items.
3. **Specialist tools only exist under the name `cascade-lab`.** The agents in `.claude/agents/` allow `mcp__cascade-lab__*` only.
   - Sessions using the claude.ai connector (registered as `Cascade_Lab`), or without `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN`, give them no server tools.
   - Check the cloud environment's variables, or add the connector's names to the agents' `tools:` lines.
   - **Resolved (2026-12-04):** one name everywhere, `Cascade_Lab`. The agents allow `mcp__Cascade_Lab__*`, and `.mcp.json` registers the server as `Cascade_Lab`, so the connector and token sessions give the same tool names.

## Access
- Admin: SSH from the Owner's Mac (`ssh cascade-lab`, as `cascadeadmin` with sudo), through Desktop Commander on the linked Mac. **Today's only route; to be replaced (item 0 of "Next engineer").**
- GitHub: the Mac's `gh` is the Owner's account. Agents' merges appear under his name, so check a PR's branch and title before merging (#67 was merged in error).

## Second session, 4 December (from 05:37 UTC): read this first
- **Live:** `a8f7e4f` (#102). CascadeLibrary deployed it, step 66, at 05:43 UTC. Before that, `4103206` (#99). This session deployed nothing. Services were healthy at 05:37 UTC. `main` is at `d4c646d`: #103 (library delivery) and #106 (lessons) are merged but not deployed.
- **Bank:** head `91a222a4…`, 19 events, 84 excluded families. Events 11–18 are LIB-P01's sealed examination `lib-p01-banker1-draw1` (3 genuine families, closed): research work, not a test.
- **#79 (the design) isn't merged.** `DESIGN_COMMISSIONS.md` is only on `design/commissions-handoffs`.
- **Four PRs for the Owner, stacked:** none merged, none deployed. Each branch's own `ENGINEERING_HANDOFF.md` describes its step in "In flight".
  1. **#104** `server/commission-binding` (#79 step 3). Every bank, research, library and workspace write needs an open commission and an issued participant. A stopped commission refuses its lead only. Deploy `65 60`. Afterwards nothing can be written until a commission is opened (see notes P-2).
  2. **#105** `server/role-rules`:
     - specialists don't settle;
     - librarians don't assess;
     - no one reviews a formalization they wrote (commission + participant);
     - `mark_reviewed` needs an **Owner connection** (`connect-code --owner`, `token create … --owner`).

     Deploy `65 66 60`.
  3. **#107** `server/resolution-gate` (#79 §3, **reshaped** by the Owner's choice at 06:05 UTC, after the CascadeResearch brief §7). Ordinary settlements aren't gated; they keep their grounds (scope, ledger-verified evidence, independent reviews, `examined`), and search and views show them. Only `conclusion=true` is gated: scope, a qualifying draw, and a `research_review` from another commission at the current revision. A revision withdraws a conclusion and marks an ordinary settlement `revised_since`. Deploy `65 60`.
  4. **#108** `server/request-id-docs`. The request-ID rule is on every tool. Deploy `60 65 66`.
- All four are rebased onto `d4c646d` (after #101–#103 and #106), and every suite passes on them, including the lessons and library tests.
- **#111** `library/assessment-claim-identity` (on `main`, not stacked): a bridge assessment names the `claim_revision` it examined (claim fields plus Lean path, revision and main theorems). Edits leave the bridge awaiting assessment; late verdicts keep the version read; legacy verdicts carry forward only if no edit followed (BRG-0001 and -0002 do). It conflicts lightly with #105 in `assessment()`. Deploy `66 60`, then check BRG-0001/2 on the server.
- **Next (Owner's choice):** the CascadeResearch brief (migration reconciliation, the register transition, dossier retrieval, `research_expand`, a synthesis specialist, a memory restore test), after this stack is merged and deployed.
- **Merging:** the Owner merges, in order, retargeting each PR to `main` after its parent merges. Then one deploy per merged step, `apply.sh` from `main`, and `sudo bash /opt/cascade/src/CascadeServer/tests/e2e.sh` after each. e2e opens its engineering commission `B0-A99` the first time.
- **Tests (no server needed):**
  - `python3 CascadeServer/research/{binding,resolution,commissions}_test.py` and `selftest.py`;
  - with the gateway's requirements installed: `CascadeServer/tests/{commission_binding,request_id_docs,protected_text,bank_close}_test.py`, `test_bank_service_1_2.py`, `library_service_test.py CascadeServer/library/cascade_library_service.py`.

  All pass on #108.
- **Owner's answers (06:11 UTC):**
  - engineering commissions are `CE-nn` (e2e uses CE-99);
  - harmless links (supports, answers, relates, refines) don't revise a settled record; only a change to the claim or to its `depends_on` does;
  - request ids start with a letter.

  All three are in the stack. Phase-skill edits were proposed to Will as skill updates (the skills live in his account, not in this repository).
- **Still waiting on Will:**
  - merge #79 and the stack;
  - save the proposed phase-skill updates;
  - whether obligations are gated (moot for ordinary settlements now: only `conclusion=true` is gated).

## Deployed, 4 December 06:22 UTC (second session)
- **Live:** `e2618b5` (`7b26ee6` with steps 65 66 60 67, then e2e fix #114 with step 65).
  - It carries #79 (design), #104 (binding), #105 (role rules), #107 (settlements and conclusions), #108 (request ids), #110 (library_rebuild lakefile mode, CascadeLibrary), #111 (bridge assessments) and the Lessons service.
  - Lessons are built but **not served**: `CASCADE_LESSONS_HOSTNAME` is unset.
- **e2e:** 33/34 on the first run. The failure was its own research probe, which had no commission; fixed in #114, and `auth commission research` then passed 15/15. The bank step skips itself on the real bank.
- **Commissions now in the lab:** CE-99 (e2e) and CE-01 (lead engineer's post-deploy checks), besides the closed B9 tests. **No research commission is open yet**, so leads must `commission_open` first. LIB-P01 is B3-A15 (#101) and still needs opening.
- **Tokens:** the e2e token `te6c0d66b` was revoked (its secret appeared in a process listing); e2e makes a new one on its next run. The check token `ta8e7bca3` was revoked after use. `tefd86aac` (pasted in chat earlier) is still the Owner's to revoke.
- **#110 lakefile mode fails live:** `error: mathlib: failed to fetch cache` in the sandbox (job `lib-p01-ff33037d3872`); reported on #110 for the CascadeLibrary session. That failed build event makes **BRG-0001 show unassessed**: append-only, so it needs a fresh assessment, or a rule change that a failed build of unchanged pins doesn't unseat a verdict. BRG-0001 and BRG-0002 otherwise carried their verdicts forward under #111, verified live.
- **Clients:** connections opened before 06:22 UTC show the old tool signatures until they reconnect. The Owner needs a `connect-code --owner` connection for `mark_reviewed`.
- **Next:** the CascadeResearch brief (reconciliation, register transition, dossier retrieval, `research_expand`, synthesis specialist, memory restore test).

## Informal work and claim types (4 December, after the Owner's infrastructure review)
- **Informal writes** (Owner's choice, #11 of the review): recording ideas, library sources/cards/questions, bank reference reading, and workspace create/write/sync need no commission. They are stamped with the connection (commit trailer `Cascade-Research-Via: informal`, optional `context`). Commissions stay required for draws, seals, answers, unsealing, closing, `bank_retire`, reviews, conclusions, library formalizations/bridges/reviews/assessments, rebuild/export and `workspace_publish`. Reference reading outside a commission is history only and excludes nothing (CascadeLab 1.2.1, the Owner's later rule; it supersedes the 'global exposure' option chosen earlier the same night). The classes are `research.INFORMAL_OPS` (memory, authoritative) and `app.COMMISSION_OPTIONAL/REQUIRED` (tool descriptions).
- **Conclusions take a `claim_type`** (Owner's choice, #12): formal = graded formal with Lean, plus an independent review; interpretive = draws plus review; both = all of it.

