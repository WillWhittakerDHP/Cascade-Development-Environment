# Engineering

For work on Cascade infrastructure, tools and releases. Research starts at [CLAUDE.md](CLAUDE.md).

## 1. Session start

1. Read the brief and the relevant predecessor handoff, including late returns, in `commission_status`. Run `scripts/eng-state.sh` for the registry, gateway, operations and open work. With a predecessor use `--commission CE-nn` to find its workspaces. Fill any missing information through Cascade Lab, Cascade Ops and GitHub. Never infer absence from an inaccessible service.
2. Verify the implementation you have. Compare the actual client’s tool names **and parameters** with `lab_status(my_tools=[...])`. A JSON array of signatures such as `["workspace_list(commission, name_prefix, current_build, limit, offset, full)"]` also works with `--client-tools FILE`. Supply the complete list for a full comparison. Check the principal and scopes separately. A CLI token can differ from an MCP connection. Check the tools and definitions available to the dispatched specialist.
3. Identify the exact checkout, relevant open PRs and verified remote commits. Inspect the selected workspace with `workspace_status` or `--workspace NAME` where deployed. Compare its branch, base, current commit, uncommitted changes, build and revision with the intended inputs. The upstream shown is cached. Verify publication against the remote. If status is unavailable, consult creation and publication receipts and inspect the files before acting.
4. Check running operations before planning deployment or e2e. Check §5 for authority. Raise any decision once with the evidence and recommendation.

## 2. How to work here

**The Owner's time belongs to the mathematics.** Do not create, restore or require recurring tasks, drills, keys or checks that need the Owner's personal participation. Backups, their verification and recovery rehearsal are automatic. Ask the Owner only for a decision that is genuinely his, and alert him only when something fails that engineering cannot fix. The Owner key drill was removed on 19 Dec 2026 ([decision](CascadeServer/proposals/mathematical-memory/DECISIONS.md#backup-and-recovery-owner-decision-19-december-2026)); do not reinstate it.

**Clients are disposable.** Use the [server workspace](GUIDANCE/ENVIRONMENT.md) for mathematical computation, including corpus engineering. A clean client needs no local Lean setup. Use Git for source acquisition, software editing and integration. Keep private material in durable private storage. Preserve the pinned inputs or a tested way to reproduce them. A fresh pull can change the population.

**The lead owns integration.** Delegate substantial independent work early. Give workers bounded assignments, fresh contexts, separate ownership and shared acceptance criteria. Ask for durable outputs and concise returns pointing to them. Keep tightly coupled work together. Verify the combined result. If delegation is unavailable, say so and continue.

**Optimize the total cost of a reliable result.** Include execution, verification, retries and coordination. Use deterministic computation for mechanically decidable work. Where the environment permits, choose each worker’s model and reasoning effort by the consequences of an undetected error and how reliably and cheaply it can be caught. Use economical workers where checks catch the errors that matter. Reserve greater capability and effort for consequential judgment, difficult engineering, mathematical fidelity and exceptions. Escalate doubtful results when appropriate. Batch related work to spread startup costs and reuse common inputs.

The lead chooses the approach, scale, models and reasoning effort. No worker quotas, model reports or per-worker cost accounting are required. Note material environmental limitations and continue. Reuse checks and keep testing and expense proportionate.

**Checkpoint each checkout.** Commit scoped software changes early and at natural boundaries. Verify the exact branch and full SHA on the remote before relying on them. Each specialist does this for its own checkout and returns the reference and unfinished work. Keep provisional mathematics in its workspace, including any broken uses. A restart must be possible without a transcript. Follow the stop rule at compaction (§7).

**Work within authority.** Recheck state before irreversible operations. Prefer reversible changes and preserve unique evidence. Stop the affected operation at a missing permission, failed tool or undecided boundary, record the gap and continue independent work. The public repositories and authority to quote case text are deliberate. Keep protected inputs, private evidence and keys out of them. Authorized renames migrate all users together.

## 3. Map

| Thing | Where | Notes |
| --- | --- | --- |
| Research server | Contabo VPS, `api.cascadelab.dev` | Use `ops_health` for resources and active limits. |
| Recovery, off-site copy, host moves | [CascadeServer/RECOVERY.md](CascadeServer/RECOVERY.md) | live state from `ops_backup_drill` → `ops_status`: checks, storage `inventory`, `manifest` digests |
| Architecture, services, deploy steps, toolchains | [CascadeServer/OPERATIONS.md](CascadeServer/OPERATIONS.md) | gateway (`cascade-gw`) + bank, research, library, lessons services over Unix sockets; workspace jobs in bwrap + systemd limits |
| Server tools and permissions | [Server guide](CascadeServer/README.md) · `lab_status` | Deployed names, scopes, parameter comparison and index coverage. |
| Laboratory instruments | [Generated directory](CascadeLab/CAPABILITIES.md) | Use `lab` in the workspace. Check freshness for the selected build. |
| Structural comparison | `search_theorems`, `compare_unfolded`, `trace_dependencies`, `sweep_candidates(state="all")` | Inspect the actual statement, hypotheses, callers and failed units. Reading the default sweep can mark candidates presented. |
| Maintained subjects | [Memory guide](CascadeMemory/README.md) · `CascadeMemory/memory.py` | Run through `python_script` in the workspace. Recover a revision with `revision status`. |
| Population and consolidation | `CascadeMemory/recovery/objects.py` and `CascadeMemory/consolidation/` (start at its `README.md`) | `existing.py` answers read-only from the committed `index/` (what is equal or proved equivalent to a declaration or a new file, families, residuals, coverage); `index.py` builds and checks that index; `migrate.py` changes sources. Tree root and data directory are settings, not constants. Liveness can retain several versions; check the actual pins and exclusions, and `index/META.json` for what the index was built from and what it leaves out. |
| Versions, builds, release transitions | [VERSIONS.json](VERSIONS.json), `scripts/cascade_versions.py` | `ordinary_build` is explicit per release; `cascade.transition` lists a release move's open items until they're done |
| Adopted mathematics | repo `WillWhittakerDHP/Cascade` (tags `v1.0.0`, `v1.0.1`) | separate from this environment repo |
| Research memory | private repo `Cascade-Research-Memory`, branch `research-memory`; served by `cascade-research` | tools `research_*` |
| Case bank | `cascade-bank` service; encrypted backups in private `Cascade-Case-Bank` | tools `bank_*` |
| Library | `cascade-library` service, server only | tools `library_*` |
| Lessons | `cascade-lessons`, [Lessons/](Lessons/README.md) | open site at the root domain (lessons, `/slides/`, `/books/`); invitations only name readers |
| Card atlas | page: `Atlas/app/index.html` on branch **`atlas`** (its [README](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/atlas/Atlas/README.md)); serving: `gateway/cascade_gateway/atlas.py`; editions: research service | every memory card on one map at `https://<lessons host>/atlas/`, open to anyone. Edit the page on its branch (push; no deploy), or from a Lab workspace with `base="atlas"` + `atlas_accept` |
| Agents and hooks | `.claude/agents/`, `.claude/hooks/cascade_stop.py`, `.claude/settings.json` | hooks run only in Claude Code sessions on `main` or a branch of it |
| Migrations and releases | [.claude/specialists/MIGRATION_RUNBOOK.md](.claude/specialists/MIGRATION_RUNBOOK.md) | the `cascade-migration-assistant` agent owns release-adjacent work |
| Design notes | [CascadeServer/NOTES_DESIGN_PRESSURE.md](CascadeServer/NOTES_DESIGN_PRESSURE.md), [CascadeServer/DESIGN_COMMISSIONS.md](CascadeServer/DESIGN_COMMISSIONS.md), `CascadeServer/proposals/` | notes are cited by id (S-9, V-7, R-1…) |
| Environment and runtime | [GUIDANCE/ENVIRONMENT.md](GUIDANCE/ENVIRONMENT.md), [CascadeRuntime/START_HERE.md](CascadeRuntime/START_HERE.md) | |

**Systems of record:** the server and GitHub. Not the Owner's Mac, not Google Drive.

## 4. Access

- **Normal route:** the Cascade Lab MCP connector for research tools, and the **Cascade Ops** connector (`https://api.cascadelab.dev/ops/mcp`) for `ops`. Deploys go through `ops_deploy`, never SSH.
- **`ops` comes from the Cascade Ops connector, approved per action.** It lists `ops_deploy`, `ops_e2e`, `ops_status`, `ops_health`, `ops_deploy_log`, `ops_reconcile`, `ops_backup_drill` and `ops_native_check`, and its grant is `ops` only. The Owner has set its tool permissions in claude.ai: status, health, deploy log and e2e run freely; `ops_deploy`, `ops_native_check`, `ops_reconcile` and `ops_backup_drill` each wait for his Allow, which he can give from his phone. So there's no token to request or revoke: turn the connector on in your session and work. If an approval goes unanswered, the action doesn't happen; say what you were waiting on and carry on with the rest. Never ask him to switch those tools to Always allow.
- **No Cascade Ops tools in your session?** It's switched off for that chat, or the session started before it was added. Ask the Owner to switch it on, then start a new session. Research sessions keep it off.
- **Other routes,** for ChatGPT, command-line sessions or break-glass only: `cascade-admin token create NAME ops` (a static token: keep it out of the transcript, open an `owner-action` issue to revoke it when done), or a `connect-code --ops` code (`ops_connect_code(ops=true)` on a Cascade Lab connection that has `ops`). `scripts/eng-state.sh` reads such a token from `$CASCADE_LAB_TOKEN`, the file named by `$CASCADE_LAB_TOKEN_FILE`, or a file with "token" in its name in `~/cascade-eng/`; without one it reports what it can and tells you to use `lab_status` and `ops_status` over MCP.
- **Trap:** claude.ai holds one grant per connector per account, shared by every chat. Reconnecting Cascade Lab with an ordinary code drops any `ops` it had; that's why `ops` lives on its own connector. To refresh a stale tool list, **start a new session; don't reconnect.**
- **SSH from the Owner's Mac** (`ssh cascade-lab`, as `cascadeadmin`) is break-glass only: unmerged or rollback deploys, steps 00/10, token revocation when the gateway is down.
- Release and proof-repair builds run on the server in release workspaces (`release_workspace_create`, `release_check`, `release_publish`). Publishing (`release_publish`, which pushes `candidate/*` and `port/*` to Cascade) needs the `release` permission, which only a server-made code adds (`cascade-admin connect-code --release`, or `ops_connect_code(release=true)`); only the Owner's and the migration assistant's connection hold it (Owner, 6 Dec 2026).

## 5. Standing approvals

**Go ahead without asking**
- Read anything: server state, logs, repositories, records, workspaces.
- Create, use and retire `eng-*` workspaces; run `lean_check`, `lean_verify`, `lake`, `beam`, `lab` in them.
- Branch, commit and open PRs on this repository for engineering work.
- Open, comment on and close `engineering` and `owner-action` issues (§8).
- Run `ops_e2e`, `ops_health`, `ops_status`, `ops_backup_drill`, and read-only `ops_reconcile`.
- Deploy a commit that is **merged to `main`** with `ops_deploy` (full SHA; e2e follows), after checking no other operation is running.
- Merge your own engineering PR once CI passes, if it changes only server or infrastructure code and no research-tool behaviour.
- Retire workspaces that are finished infrastructure tests (`e2e-*`, `eng-*`, regression probes) and pinned to a superseded build; files are kept under `.retired`.

**Ask first**
- Anything that changes how research tools behave for investigators (signatures, gates, defaults, what is refused). Propose it; don't merge it.
- Merging anything that isn't an engineering PR you wrote: design, judgment or research content (e.g. `COMMISSIONS/README.md`, specialist definitions, phase guidance, `Audit.lean`).
- Adopting a release, moving `active_release` or `ordinary_build`, tagging Cascade.
- Unmerged or rollback deploys; anything that needs SSH.
- Issuing, revoking or widening tokens or connection grants.
- Touching the real case bank beyond reading. Never draw genuine families to test; use the synthetic path.
- Retiring a workspace someone else made for research, or one tied to a commission.
- Anything that changes the server plan or spending (RAM, CPU, provider).

**Never**, whatever this file says: type passwords, keys or tokens into anything on the Owner's behalf; weaken the sandbox, audit logging or backup sealing; flag the repositories' public visibility.

## 6. What "done" means

Follow each PR through integration within §5. Verify CI, merge when authorized and check the exact result on the target branch. Where Will decides, give the PR, recommendation and consequence of waiting. Apply approval already given within its scope. Keep unfinished work visible under §8.

- For repository changes, check what a fresh session actually reads and can recover.
- For a service change, deploy only authorized merged code. Confirm `ops_deploy`, `ops_status` and e2e, including coverage of changed behavior. Check the backup drill for services holding data.
- For Lean or build changes, exercise a real workspace on the intended build. Check acceptance and refusal where those rules changed. Use `lean_verify` where replay matters. Distinguish a candidate’s own build from checks of downstream users against that candidate.
- Report branch, merge, deployment, verified behavior and adoption separately. Close completed issues and check the commission register under the applicable authority.

## 7. Known traps

**Different revisions.** The gateway reports its step 60 commit. Check `ops_deploy_log` for other steps. Retrieval reads the subject index from the checkout installed by any deploy. On a listed card `maintained.index_commit` identifies it. A workspace carries its own files, including its own version of `memory.py`. A session retains the tools and specialist definitions loaded at launch. Start a fresh session on the intended branch when these change.

**Continuation.** Use full commit SHAs. A research checkout can start from a deploy-refreshed mirror or resume an existing branch. An explicit pin protects the base. Sync only fast-forwards to the workspace’s own branch. Compare the result with the intended SHA. Confirm a successful push before relying on publication. Preserve unpublished changes and refer superseded builds to the Migration Assistant. Keep the working edition, revision, experimental citation and release probe distinct.

**Long jobs.** Batch related files with `lean_check` and use `connected` for importers in that workspace. Save the check ID for polling. Retention is limited. A Python job can end on disconnect, and only its output tail is returned. Write incremental outputs in the workspace and verify completion before reuse. Keep private inputs outside publishable trees. Sandbox jobs can replace file contents without changing ownership or mode. Use content-only copies.

**Compaction.** The lead hook attempts a filtered, non-forced WIP push and files its result. It can skip sensitive, large, ignored or nested files and fail to publish. A recognized engineering specialist worktree gets a checkpoint report, never automatic publication. A lost client may skip both hooks. Check exact remote SHAs and unsaved paths in the returns. After a failed lead save the allowed retry is `python3 -I .claude/hooks/cascade_stop.py wip-save`. Recover a verified WIP in a fresh checkout with `git fetch origin <target>` then `git switch -c <new-branch> <commit>`. Compare with the recorded base, finish and review, then squash WIP history before integration.

**Operations.** One deployment or e2e at a time. Steps 60 and 67 restart the gateway and interrupt jobs. Step 65 also restarts working editions. Respect the named deployer and commission during a release transition. Consult [operations](CascadeServer/OPERATIONS.md) for service details. Use `lean_verify` for research and `lake check` for releases. Native checks belong to Ops.

**Lean inspection.** Follow theorem and opaque bodies explicitly and expand generated auxiliaries. `ConstantInfo.value?` omits those bodies by default. The read-only build store depends on normalized Lake hashes (deploy steps 50 and 52).

## 8. How engineering needs stay live

Use the commission record for handoffs and returns. Keep operational state in the services that own it.

| What | Where it lives | Why it stays fresh |
| --- | --- | --- |
| What's deployed, healthy, running | the server: `lab_status`, `ops_status`, `ops_health`, `ops_deploy_log` | it *is* the state |
| What's in flight | open PRs, with a description saying what, why and how to verify | closes when merged |
| Work that needs doing | GitHub issues labelled **`engineering`** | closes when done |
| Anything waiting on the Owner (a decision, a token to revoke, an SSH-only step) | GitHub issues labelled **`owner-action`**, one per item, with explicit numbered steps when he has to act himself | closes when handled; he can clear them in one pass |
| An open release move | `cascade.transition` in `VERSIONS.json` | the block is deleted when its list is empty |
| Why something was built a certain way | the PR description and commit message; design proposals under `CascadeServer/proposals/` | attached to the change itself |
| What stays true (architecture, rules, traps) | this file and `OPERATIONS.md` | changes only when the system does |

`scripts/eng-state.sh` reads all the live rows in one pass. When you end a session: anything unfinished or waiting becomes an issue, and anything you learned that stays true goes into this file or `OPERATIONS.md`.

## 9. Starting a session (for the Owner to paste)

For a registered CE task use the [commission launch template](GUIDANCE/CHATGPT.md#commissioning-engineering). Start with `Commission: CE-nn`, give only the directions to the brief and end long launches with `/autocompact 1M` alone on the final line. Keep task-specific instructions in the commission. Keep the save and stop protections and checkpoint subagent work independently of the lead checkout.

For an unregistered engineering task use the following prompt.

```
You're doing engineering on Cascade's infrastructure this session.
Read ENGINEERING.md in Cascade-Development-Environment and follow §1.
Task: <task>.
```
