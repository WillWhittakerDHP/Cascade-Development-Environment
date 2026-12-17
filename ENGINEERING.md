# Engineering: start here

For any session doing engineering on Cascade's infrastructure: the research server, gateway, services, CI, deploys, releases. Research sessions start at [CLAUDE.md](CLAUDE.md) and the phase skills instead.

This file holds what stays true. It never holds current state; current state is read live (§1, §8). If you find yourself writing "as of today" in here, it belongs somewhere else.

---

## 1. Session start

1. Run `scripts/eng-state.sh`. It reads the deployed commit, builds, scopes, recent operations, open PRs, open `owner-action` and `engineering` issues, and any open release transition, live from the server, GitHub and `VERSIONS.json`. Where a source isn't reachable from your session it says so; get that piece over MCP instead (`lab_status`, `ops_status`, `ops_deploy_log`).
2. Check your scopes in that output (or `lab_status`). Without the Cascade Ops tools you cannot deploy or see operations; see §4.
3. Check for a running operation before you plan anything that deploys or runs e2e. Other agents (ChatGPT, library and lessons sessions) deploy too.
4. Then do the task you were given. If it crosses into an Owner decision (§5), ask once, with a recommendation.

## 2. How to work here

**The engineering lead owns integration.** Check relevant open PRs against the current base before building on another commission’s work. Identify what has actually landed and what is running. Read a predecessor’s handoff and recover its work on a current branch before extending it.

**Delegate substantial independent work early.** When a commission has separable engineering tasks, dispatch subagents. Give each a concrete outcome, the context it needs and clear ownership of edits. Choose the split and tools as the work develops. Keep the shared decisions, coordination and final verification with the lead. Collect the actual changes and evidence, integrate them and exercise the combined result. Where work is small or tightly coupled, keep it together. If delegation is unavailable, say so and keep useful work moving. Avoid duplicate investigations and unnecessary review rounds.

**Make useful work recoverable.** Commit and push a first coherent change early to the session branch. Checkpoint further work at natural boundaries, including contributions in other checkouts. Verify each push reached the intended remote. The automatic compaction save covers only the lead’s project checkout and can skip files. If interrupted, follow the stop rule.

- **Read state before acting, and re-read it before anything irreversible.** What you saw an hour ago may have been changed by another deployer.
- **Prefer the reversible move.** Retire, don't delete; revert, don't rewrite history; propose a design change rather than ship it.
- **Prove it on the real thing.** "Tests pass" is not "done": deploy, run e2e, and exercise the change in a real workspace on the ordinary build (§6).
- **Say "blocked" and stop, rather than improvising around a missing permission, a failing tool or an unclear decision.** Name what's missing and who can supply it.
- **Settled Owner decisions stay settled.** The repositories are public on purpose; case text is not protected; don't reopen these or route around them. If you think one is wrong, say so once, in an issue.
- **Renames and reorganizations happen at once, everywhere.** No aliases, no "update the rest later": deferred cleanup goes stale.

## 3. Map

| Thing | Where | Notes |
| --- | --- | --- |
| Research server | Contabo VPS, `api.cascadelab.dev` | upgraded Dec 2026: 12 vCPU, 47 GiB RAM, ~580 GB disk (`ops_health` reads it live, with the job and slice limits in force; the limits were sized for the first 11 GiB host) |
| Recovery, the Owner's copy and key drill, host moves | [CascadeServer/RECOVERY.md](CascadeServer/RECOVERY.md) | live state from `ops_backup_drill` → `ops_status`: checks, storage `inventory`, `manifest` digests |
| Architecture, services, deploy steps, toolchains | [CascadeServer/OPERATIONS.md](CascadeServer/OPERATIONS.md) | gateway (`cascade-gw`) + bank, research, library, lessons services over Unix sockets; workspace jobs in bwrap + systemd limits |
| Researcher-facing server guide | [CascadeServer/README.md](CascadeServer/README.md) | |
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
- Cloud sessions cannot reach Mathlib's cache hosts; GitHub release downloads work. Release and proof-repair builds run on the server in release workspaces (`release_workspace_create`, `release_check`, `release_publish`). Publishing (`release_publish`, which pushes `candidate/*` and `port/*` to Cascade) needs the `release` permission, which only a server-made code adds (`cascade-admin connect-code --release`, or `ops_connect_code(release=true)`); only the Owner's and the migration assistant's connection hold it (Owner, 6 Dec 2026).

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

Follow each PR through integration. When §5 permits and checks pass, take it out of draft, merge it and verify the resulting revision on `main`. If an Owner decision is needed, bring it to Will directly with the PR, recommendation, consequence of waiting and precise decision needed. Record it under §8. Continue independent work while waiting. Apply an approval already given within its scope.

Report what reached the branch, what merged, what is live and what was verified. Distinguish a pending decision from completed work. Apply the deployment and service checks below where relevant. For repository-only changes, verify the resulting files on `main` and how the next session picks them up. Keep unfinished work visible. Close completed engineering issues and check the commission register separately under the applicable authority.

1. Merged to `main` (or the PR is open and handed to the Owner, where §5 says ask).
2. Deployed with `ops_deploy`, and the operation is `ok` in `ops_status`.
3. e2e passed after the deploy, and any test you added runs in it.
4. If it touched a service that holds data: `ops_backup_drill` still passes.
5. If it touched Lean or builds: proved in a real workspace on the ordinary build (`lean_check` admits a clean module and refuses a `sorry` one; `lean_verify` where the replay matters).
6. Anything left for the Owner, or left undone, is an open issue (§8). Nothing is left only in a chat transcript.

Unit suites run without a server: `python3 CascadeServer/research/*_test.py`, `CascadeServer/tests/*_test.py` (with the gateway's requirements installed), `library_service_test.py`.

## 7. Known traps

- **One deployer at a time.** A deploy is refused while another deploy or e2e runs, and vice versa.
- **A release move has one named deployer and one commission.** While `cascade.transition` is open, only its `deployer` deploys; anyone else stops and asks that session or the Owner (#191, after three connections deployed during the 1.0.1 move). Sweep writes that need a commission go under its `commission`, a `CE-nn` opened for the move and stopped when the block is deleted (#190). `scripts/cascade_versions.py --check` requires both fields.
- **Full commit SHAs only.** A short SHA fails with exit 128. `workspace_create(base=…)` likewise takes a branch name or a full SHA; a short one fails with “couldn't find remote ref”.
- **`server_commit` is the gateway's commit, not the last deploy.** `lab_status.server_commit` (and `scripts/eng-state.sh`'s "undeployed" list) read the gateway's `COMMIT`, which only step 60 writes. A deploy of other steps (e.g. 70 alone) leaves it behind; `ops_deploy_log` and `/etc/cascade/DEPLOYED_COMMIT` say what was deployed (#422: #429 was live while `server_commit` said otherwise).
- **The card index goes live with any deploy; its reader only with step 60.** `research_get` and `research_on` build their `maintained` field (#444) from `CascadeMemory/subjects/cards.json` in the checkout `apply.sh` makes before its steps run. A merged change to a subject's dispositions shows in retrieval after the next deploy of *any* step, and not before; `gateway/cascade_gateway/maintained.py` changes only with step 60. `maintained.index_commit` on a listed card says which commit is being read.
- **Run e2e after every deploy.** A skipped e2e once left Lean checks broken for ten minutes. It takes 16 to 20 minutes and holds the deploy lock; read its result from `ops_status` and keep other work moving meanwhile.
- **Step 20 alone used to stop Caddy** (it disabled the distro Caddy unconditionally; step 60 re-enabled it). Fixed on 5 Dec 2026 (#202); if HTTPS is down after a base-only deploy on an older commit, `sudo systemctl enable --now caddy` restores it.
- **Working editions run the research service's code.** Step 65 restarts them with the production service (since CE-23); a deploy of an older commit's step 65 leaves them on the old code until step 71 runs.
- **Steps 60 and 67 restart the gateway**, which drops connections and kills running jobs. Don't deploy them during someone's long check.
- **Job memory.** Research jobs are capped at 6 GiB (`CASCADE_JOB_MEM`) and release-workspace jobs at 8 GiB (`CASCADE_RELEASE_JOB_MEM`), all inside the 8 GiB research slice (#185). `release_check` peaked at ~5.1 GiB on 1.0.1, and it grows with every Book. `lake check` runs only in release workspaces (it peaked at ~5.9 GiB in a research job); research uses `lean_verify`. `--paranoid` and native checks are ops jobs, never research jobs.
- **`ConstantInfo.value?` omits theorem proofs and opaque values** by default (`allowOpaque := false`). Any Lean probe that reads dependencies matches the constructor instead (`.thmInfo t => t.value`, as `Audit.lean` and the gateway probe do), and expands Lean's generated auxiliaries (`_f`, `match_n`, `_proof_n`, `_unary`), where many proof references actually live. The e2e step `deps` guards this.
- **Lake rewrites any `.hash` file it can't read, and the store is read-only.** Lake 4.36 accepts only 16 hex digits; Mathlib's cache unpack writes about 1 file in 16 without its leading zero. Lake then tries to rewrite it, fails with `permission denied (error code: 13)`, and Beam's `setup-file` fails (seen for `import Mathlib`, 10 Dec 2026). `deploy/lake_hashes.py` zero-pads them: `foundation_build.py` before sealing, steps 50/52 on published trees, e2e `beam` guards it. Any other file Lake writes into `.lake/packages` will fail the same way.
- **Lean 4.36 rejects duplicate JSON object keys** (4.35 kept the last); the Lab reports such input as `file_rejected`.
- **A workspace's files belong to another user than the job that runs in it.** A sandboxed job (`python_script`, `lake`) can rewrite a file's content and create files, and cannot change an existing file's mode: `shutil.copy` writes and then fails on the `chmod`, leaving the work half done (CE-33: the first `memory.py revision enact` in the Lab). A tool meant to run in a workspace copies content only (`shutil.copyfile`) and is tried there, not only on a local tree. `python_script` returns the last 60,000 characters of output, so a long JSON report arrives without its head.
- **`workspace_sync` only fast-forwards a workspace to its own `lab/*` branch.** To move work to a newer base, make a new workspace, or change the files in place.
- **Workspaces pin their build at creation.** Don't extend a workspace whose `current_build` is false, or port its files; report them for the migration assistant.
- **Token listings:** OAuth tokens expire hourly and show as `EXPIRED`. Only `live` ones count.
- **Merges through the Mac's `gh` appear under the Owner's name.** Check a PR's branch and title before merging.
- **Hooks and agents load only on `main`-based branches.** A session on a stale branch gets no stop hook and no specialists.
- **A running session keeps the tool list it connected with.** After a gateway deploy that adds or changes tools, a session that connected before it still lists the old tools, and reconnecting the connector does not refresh it. Start a fresh session to use the new tools (CE-08 lost its lead session to this).
- **A session keeps the agent definitions of the branch it started on.** Editing `.claude/agents/*.md` changes nothing for the specialists that session dispatches: their tool lists and instructions were read at its start (CE-33: a Formalizer dispatched from a session started on `main` had no `python_script`, though the checkout by then carried it). To try edited definitions before they merge, start a session on a branch that carries them; `create_session` with `source_revision` does this, and a prompt with no `Commission:` line leaves the commission hooks out of it.
- **Compaction stops a CE lead; its unfinished repository work is saved first** (CE-29, #439). `PreCompact` commits the project checkout's uncommitted edits, new files and deletions as one `WIP-SAVE <CE-nn>` commit (trailers `Cascade-WIP`, `Cascade-WIP-Base`) on top of HEAD, pushes it (never forced, never merged) to the session's branch, or to `claude/wip-<CE-nn>-<session>` if that branch is a default branch or has moved on, and files a `wip-save-…` return naming branch, commit, files and anything skipped. It uses a temporary index: the session's HEAD, index and tree are untouched. Not saved: what `.gitignore` excludes, new files with credential or build-product names (`.env`, `*token*`, `*.pem`, `.lake/`, `__pycache__/`…), files that look like they hold a key, files over 1 MB, checkouts inside the one being saved (agents' worktrees under `.claude/worktrees/`, a nested clone: left untouched, never recorded as a gitlink, named in the return, a worktree with its branch, commit and uncommitted count), an agent's worktree even when the session's working directory is in it, other checkouts (e.g. a sibling `Cascade`), anything outside a repository. Work an agent has not returned to the lead is therefore not in the save. A failed save is shouted in the stop notice; the stopped lead may then run exactly `python3 -I .claude/hooks/cascade_stop.py wip-save` (no other shell). **A successor** finds the return in `commission_status` and recovers the exact state on the original base: `git fetch origin <target> && git checkout -B <your-branch> <commit> && git reset --mixed <base>` (`base` is in the return and the `Cascade-WIP-Base` trailer; a second stop in one session chains a second save on the first), or `git diff <base> <commit> | git apply --3way` onto a newer base. A `WIP-SAVE` commit is unreviewed: finish its work before merging, and squash-merge so it never stands alone on `main`.
- **One server name everywhere:** `Cascade_Lab` (tools `mcp__Cascade_Lab__*`).

## 8. How engineering needs stay live

There is no handoff file, and none should be created. A hand-kept status document goes stale the hour after it's written. Each kind of information has a home that keeps itself current or closes when it's done:

| What | Where it lives | Why it stays fresh |
| --- | --- | --- |
| What's deployed, healthy, running | the server: `lab_status`, `ops_status`, `ops_health`, `ops_deploy_log` | it *is* the state |
| What's in flight | open PRs, with a description saying what, why and how to verify | closes when merged |
| Work that needs doing | GitHub issues labelled **`engineering`** | closes when done |
| Anything waiting on the Owner (a decision, a token to revoke, an SSH-only step) | GitHub issues labelled **`owner-action`**, one per item, with explicit numbered steps when he has to act himself | closes when handled; he can clear them in one pass |
| An open release move | `cascade.transition` in `VERSIONS.json` | the block is deleted when its list is empty |
| Why something was built a certain way | the PR description and commit message; design proposals under `CascadeServer/proposals/` | attached to the change itself |
| What stays true (architecture, rules, traps) | this file and `OPERATIONS.md` | changes only when the system does |

`scripts/eng-state.sh` reads all the live rows in one pass. When you end a session: anything unfinished or waiting becomes an issue, and anything you learned that stays true goes into this file or `OPERATIONS.md`. Deliver write-ups to the Owner as plain Markdown files.

## 9. Starting a session (for the Owner to paste)

For a registered CE task use the [commission launch template](GUIDANCE/CHATGPT.md#commissioning-engineering). Keep `Commission: CE-nn` first in the first user message. For long work include the `/autocompact 1M` reminder in the launch prompt and verify the effective window early. Will runs the slash command separately in a supported client if needed. Text in a brief or pasted paragraph cannot set it. Keep the save and stop protections and checkpoint subagent work independently of the lead checkout.

For an unregistered engineering task use the following prompt.

```
You're doing engineering on Cascade's infrastructure this session.
Read ENGINEERING.md in Cascade-Development-Environment and follow §1.
Task: <task>.
```
