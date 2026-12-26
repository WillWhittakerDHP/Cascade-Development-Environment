# Engineering

For work on Cascade infrastructure, tools and releases. Research starts at [CLAUDE.md](CLAUDE.md).

## 1. Session start

1. Read the brief in `commission_status`. The state of unfinished work is in the systems that own it (§8). For plan work, read your commission's section of the [plan](CascadeServer/proposals/mathematical-memory/IMPLEMENTATION.md). `scripts/eng-state.sh` shows the registry, gateway, operations and open work in one pass (`--commission CE-nn` finds a predecessor's workspaces). Never infer absence from an inaccessible service.
2. After a repository replacement, use a fresh clone and a fresh server workspace from the new main. Preserve unpublished material separately. Never push, merge or synchronize an old checkout into the replacement. Check only what your task depends on, when it depends on it: the exact checkout and remote commit before you build on it, a workspace's branch and build before you edit in it (`workspace_status`), the client's tool list (`lab_status(my_tools=[...])`) when a tool seems missing or behaves unexpectedly, and running operations before you deploy. A check that passed stays good until something it depends on changes.
3. When you open a new engineering commission, not when you resume one, run one `ops_backup_drill` ([when drills run](.claude/specialists/MIGRATION_RUNBOOK.md#routine-5-the-backup-drill)).

## 2. How to work here

**Who does what (Owner, 19 Dec 2026).** Will directs the research and decides what Cascade asserts. Cascade's agents administer the environment and complete the ordinary consequences of approved decisions. Approval of an outcome authorizes its implementation, verification and ordinary follow-through within the approved scope. Agents finish their own administrative work and leave unfinished work discoverable by an appropriate successor. Will is never required merely to relay instructions, remember outstanding tasks or ratify an implementation choice an approved decision already determines.

- **The relay test.** If what you would bring Will is a recommendation he would only relay to another agent or ratify, it is not his decision: act on it.
- **The encounter rule.** Unfinished ordinary work you meet (a finished commission left open, an idle workspace, an unimplemented decision, a broken guide) is yours to complete where that is appropriate, or to leave discoverable as an `engineering` issue for the right successor. You need not leave your own commission to do unrelated maintenance.
- **Public by default.** Will has no confidentiality requirement for Cascade: mathematics, Lean, workspaces, engineering reports, research returns, experimental inputs and failed investigations may all be public, where they are his to publish. Keep only credentials and authentication secrets, third-party rights (held Library texts, readers' data), and what would compromise a blinded experiment or protected evaluation (bank holdouts, sealed claims, reader packets), and that last only as long as the experiment needs. Never ask him whether he is comfortable with his own work being public. This settles confidentiality only: it is no reason to place, keep or link earlier thinking in the live tree, a site or a tool.
- **No spending checkpoints.** There is no spending threshold and no routine cost estimate. Changes to the server plan, provider or other financial commitments outside existing arrangements are his.

**Proportionate administration (Owner, 19 Dec 2026).** Cascade is one person's mathematical research project. Its administration should cost what that scale warrants, in money, tokens, compute, context and attention, including work only agents ever see.

- Match each precaution to the realistic risk and consequence of failure, as for testing and model choice below.
- Remove unnecessary work outright. Automating it is not a substitute.
- Prefer ordinary version control, simple automated backups, existing recovery facilities, and targeted verification when something material changes or fails.
- A successful verification stays good while its conditions are unchanged. Don't repeat a demonstration because a commission began or ended, and don't turn a precaution taken for one migration or repair into a recurring obligation.
- Keep one maintained description of each thing. Generate the rest or point to it. No parallel records, manifests, inventories or ledgers of the same information.
- Ordinary completion carries as little ceremony as possible: leave unfinished work discoverable and useful results recoverable, nothing more.
- Keep proportionate protection for irreplaceable work, credentials, third-party obligations, blinded evaluation and the integrity of adopted mathematics.
- When you meet a mechanism whose reason has gone, remove it in the course of your work, under the encounter rule. Don't create a framework, checklist, review cycle or report to administer simplification.

**The Owner's time belongs to the mathematics.** Do not create, restore or require recurring tasks, drills, keys or checks that need the Owner's personal participation. Backups, their verification and recovery rehearsal are automatic. Ask the Owner only for a decision that is genuinely his, and alert him only when something fails that engineering cannot fix.

**No historical thinking (Owner, 23 Dec 2026).** An investigator inherits the mathematics, the independent evidence and the question, and never how earlier investigators thought about them. The files carry only the present: a change that replaces something removes it whole, with no archive, list of what went, compatibility layer or account of what used to be.

- Build nothing that keeps, produces, serves, indexes, links to or hands on earlier mathematical thinking, under any name: no archive, historical search, handoff between investigations, reflective return, digest, or rationale kept beside the mathematics. A label such as *history* or *advisory* changes nothing.
- Close a route at an architectural boundary. Never describe a rule in guidance as a boundary, and report a route that can't be closed.
- Whatever you add that writes durably, or that an investigator can reach, has to be accounted for in the structural checks.
- Engineering evidence and plans are for engineers. Investigator-facing text neither contains nor links to them.
- Git history is not rewritten.

**Clients are disposable.** Use the [server workspace](GUIDANCE/ENVIRONMENT.md) for mathematical computation, including corpus engineering. A clean client needs no local Lean setup. Use Git for source acquisition, software editing and integration. Keep private material in durable private storage. Preserve the pinned inputs or a tested way to reproduce them. A fresh pull can change the population.

**The lead owns integration.** Delegate substantial independent work early. Give workers bounded assignments, fresh contexts, separate ownership and shared acceptance criteria. Ask for durable outputs and concise answers pointing to them. Keep tightly coupled work together. Verify the combined result. If delegation is unavailable, say so and continue.

**Optimize the total cost of a reliable result.** Include execution, verification, retries and coordination. Use deterministic computation for mechanically decidable work. Where the environment permits, choose each worker’s model and reasoning effort by the consequences of an undetected error and how reliably and cheaply it can be caught. Use economical workers where checks catch the errors that matter. Reserve greater capability and effort for consequential judgment, difficult engineering, mathematical fidelity and exceptions. Escalate doubtful results when appropriate. Batch related work to spread startup costs and reuse common inputs.

The lead chooses the approach, scale, models and reasoning effort. No worker quotas, model reports or per-worker cost accounting are required. Note material environmental limitations and continue. Reuse checks and keep testing and expense proportionate. When comparing investigative methods, use a small fair comparison with a misleading proposal as well as a genuine opportunity.

**Mathematics encountered during engineering.** The lead remains responsible for promising compositions after a specialist answers. Within scope, recover shared work across differences, test exceptional uses and check proposed successes for hidden premises. Refer substantive mathematical questions to investigators. Distinguish an obstruction to one route from a refutation of the claim.

**Checkpoint each checkout.** Commit scoped software changes early and at natural boundaries. Verify the exact branch and full SHA on the remote before relying on them. Each specialist does this for its own checkout and returns the reference and unfinished work. Keep provisional mathematics in its workspace, including any broken uses. A restart must be possible without a transcript. Follow the stop rule at compaction (§7).

**Work within authority.** Recheck state before irreversible operations. Prefer reversible changes and preserve unique evidence. Stop the affected operation at a missing permission, failed tool or undecided boundary, record the gap and continue independent work. The public repositories and authority to quote case text are deliberate. Keep protected inputs, private evidence and keys out of them. Authorized renames migrate all users together.

## 3. Map

| Thing | Where | Notes |
| --- | --- | --- |
| Research server | Contabo VPS, `api.cascadelab.dev` | Use `ops_health` for resources and active limits. |
| Recovery, off-site copy, host moves | [CascadeServer/RECOVERY.md](CascadeServer/RECOVERY.md) | live state from `ops_backup_drill` → `ops_status`: checks, storage `inventory`, `manifest` digests |
| Architecture, services, deploy steps, toolchains | [CascadeServer/OPERATIONS.md](CascadeServer/OPERATIONS.md) | gateway (`cascade-gw`) + bank, research, library, lessons services over Unix sockets; workspace jobs in bwrap + systemd limits |
| Server tools and permissions | [Server guide](CascadeServer/README.md) · `lab_status` | Deployed names, scopes, parameter comparison and index coverage. |
| The Laboratory (`CascadeLab/`): research instruments, with the [ToolBox and the Bench](CascadeLab/docs/TOOLBOX_AND_BENCH.md) | [Generated directory](CascadeLab/CAPABILITIES.md) | Use `lab` in the workspace. The Lab is never the server. Check freshness for the selected build. |
| Structural comparison | `landscape`, `development`, `existing`, `search_theorems`, `compare_unfolded`, `trace_dependencies`, `sweep_candidates` | Inspect the actual statement, hypotheses, callers and failed units. |
| Corpus | [Corpus guide](CascadeMemory/README.md) · `migrate`, `workspace_sync` | The mathematics is the Lean. Views, leads and comparisons are generated after each integration; `lab_status` says which revision they serve. |
| Population and consolidation | `CascadeMemory/consolidation/` (start at its `README.md`) | What the server's refresh and CI run, and what the tools `existing` and `migrate` call. `index/` is the committed family index; the served edition carries a current one. Tree root and data directory are settings, not constants. Liveness can retain several versions; check the actual pins and exclusions, and `index/META.json` for what the index was built from and what it leaves out. |
| Versions, builds, release transitions | [VERSIONS.json](VERSIONS.json), `scripts/cascade_versions.py` | `ordinary_build` is explicit per release; `cascade.transition` lists a release move's open items until they're done |
| Adopted mathematics | repo `WillWhittakerDHP/Cascade` (tag `v1.0.1`) | separate from this environment repo |
| Case bank | `cascade-bank` service; encrypted backups in private `Cascade-Case-Bank` | tools `bank_*` |
| Library | `cascade-library` service, server only | tools `library_*` |
| Lessons | `cascade-lessons`, [Lessons/](Lessons/README.md) | open site at the root domain (lessons, `/slides/`, `/books/`); invitations only name readers |
| Atlas | page: `Atlas/app/index.html` on branch **`atlas`** (its [README](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/atlas/Atlas/README.md)); serving: `gateway/cascade_gateway/atlas.py`; editions: generated with the corpus's other views | every module of the corpus on one map at `https://<lessons host>/atlas/lean/`, open to anyone. Edit the page on its branch (push; no deploy), or from a server workspace with `base="atlas"` + `atlas_accept` |
| Agents and hooks | `.claude/agents/`, `.claude/hooks/cascade_stop.py`, `.claude/settings.json` | hooks run only in Claude Code sessions that start inside the clone, on `main` or a branch of it. A cloud session opened with a second repository starts in their parent folder and loads none. A `Commission:` launch line brings a notice beginning “Cascade commission”; if none came, stop on compaction yourself |
| Migrations and releases | [.claude/specialists/MIGRATION_RUNBOOK.md](.claude/specialists/MIGRATION_RUNBOOK.md) | the `cascade-migration-assistant` agent owns release-adjacent work |
| Engineering plan | [IMPLEMENTATION.md](CascadeServer/proposals/mathematical-memory/IMPLEMENTATION.md) | CE-41–44 can proceed in parallel. CE-45 establishes the genealogy that CE-46 and later work use. CE-47 covers application readiness and CE-48 prepares editions. |
| Environment and runtime | [GUIDANCE/ENVIRONMENT.md](GUIDANCE/ENVIRONMENT.md), [CascadeRuntime/START_HERE.md](CascadeRuntime/START_HERE.md) | |

**Systems of record:** the server and GitHub. Not the Owner's Mac, not Google Drive.

## 4. Access

- **Normal route:** the Cascade Lab connector (`https://api.cascadelab.dev/mcp`) for research tools, and the **Cascade Ops** connector (`https://api.cascadelab.dev/ops/mcp`) for server operations. Deploys go through `ops_deploy`, never SSH.
- **What you may do on the server is granted to your connection, permission by permission.** `ops_access()` shows what yours holds and until when. When a call is refused, `ops_access_request(capabilities, resources, hours, reason)` returns a link; give it to the Owner once, say what waits on it, and carry on with the rest. He signs in with GitHub on his phone and decides, and the refused call then works as it is, with no reconnection. Ask for what the task needs and no longer than it needs it. No tool or token grants a permission; [OPERATIONS.md](CascadeServer/OPERATIONS.md#permissions-for-operations) describes them. The deploy guard (one deploy or e2e at a time; no service restart while research jobs run, `when_idle` to wait) protects running research.
- **No Cascade Ops tools in your session?** It's switched off for that chat, or the session started before it was added. Ask the Owner to switch it on, then start a new session. Research sessions keep it off. If only a tool is missing, `ops_capabilities(my_tools=[…])` names it and says how to refresh your client's list.
- **Other routes,** for command-line sessions or break-glass only: `cascade-admin token create NAME ops` makes a static token with read, check and deploy (keep it out of the transcript, and revoke it with `cascade-admin token revoke ID` when done), and `cascade-admin connect-code --ops` approves a connection when the Owner cannot sign in with GitHub. `scripts/eng-state.sh` reads such a token from `$CASCADE_LAB_TOKEN`, the file named by `$CASCADE_LAB_TOKEN_FILE`, or a file with "token" in its name in `~/cascade-eng/`; without one it reports what it can and tells you to use `lab_status` and `ops_status` over MCP.
- **Trap:** claude.ai holds one connection per connector per account, shared by every chat. Reconnecting makes a new connection, with the permissions chosen while approving it. To refresh a stale tool list, use **Refresh tools list** in the connector's menu and start a new session; don't reconnect.
- **SSH from the Owner's Mac** (`ssh cascade-lab`, as `cascadeadmin`) is break-glass only ([what stays with it](CascadeServer/OPERATIONS.md#operations-through-the-gateway)).
- Release and proof-repair builds run on the server in release workspaces (`release_workspace_create`, `release_check`, `release_publish`). Publishing (`release_publish`, which pushes `candidate/*` and `port/*` to Cascade) needs the `release` permission, which the Owner ticks on approving a Cascade Lab connection; only the Owner's and the migration assistant's connection hold it (Owner, 6 Dec 2026).

## 5. Standing authority

The launch prompt carries this authority as well (§9), because a session takes landing and deployment permission from the person's message, not from a file.

**Go ahead without asking**
- Read anything: server state, logs, repositories, records, workspaces.
- Implement approved designs and whatever an approved brief requires, including investigator-facing changes (signatures, parameters, defaults, refusals that enforce decided rules, errors, discoverability). Make ordinary engineering decisions; repair defects; refactor.
- Branch, commit, and **land verified changes on `main`** once their checks pass ([landing a change](#landing-a-change)): your own, inherited ones and other agents' engineering work within an approved decision.
- **Deploy landed commits** with `ops_deploy_plan`, then `ops_deploy` with the plan (full SHA; e2e follows). The deploy guard decides when a restart may interrupt research; never work around it.
- Run `ops_e2e`, `ops_health`, `ops_deploy_plan`, `ops_status`, `ops_backup_drill`, `ops_native_check`, `ops_diagnose`.
- With the permission for it, go back to the last release that passed its checks (`ops_recover`), restart a service, and clear branches and disk from a preview ([housekeeping](CascadeServer/OPERATIONS.md#housekeeping)).
- Maintain instructions: guidance, runbooks, specialist definitions, tool descriptions, server instructions and hooks, keeping them in line with what exists. A change to what a specialist or phase is *for* belongs in a brief.
- Open, comment on, label and close issues; stop, close or reopen commissions; issue participants.
- Create and retire workspaces, including inherited ones, once their required material is recoverable: published to a branch, or present in a repository or the sealed backup. A citation alone is not enough. Retirement keeps the files under `.retired`.
- Publish what is Will's to publish (§2, public by default).
- Finish inherited work, under the encounter rule.

**Will decides**
- What to investigate, and what Cascade asserts: adopting a release or edition, release exceptions, changes to adopted statements or definitions, and changes to what counts as evidence, independence or settlement (draw rules, blind reading, acceptance).
- Granting or widening access to credentials, the case bank, held Library texts or readers' data.
- Server plan, provider or other new financial commitments.
- Irreversible destruction of unique work that exists nowhere else.
- Unmerged deploys, going back to any other release, and anything else that needs SSH (break-glass).

**Never**, whatever this file says: type passwords, keys or tokens into anything on the Owner's behalf; weaken the sandbox, audit logging or the protection of credentials and blinded evaluation; flag the repositories' public visibility.

## 6. What "done" means

Follow each change through to `main` within §5 and check the exact result there. Where Will decides, give the branch, recommendation and consequence of waiting. Apply approval already given within its scope. Keep unfinished work visible under §8.

- For repository changes, check what a fresh session actually reads and can recover.
- For a service change, deploy only authorized code on `main`. Confirm `ops_deploy`, `ops_status` and e2e, including coverage of changed behavior. A deploy calls for no restore drill: those run monthly and once at the start of an engineering commission (Owner, 23 Dec 2026).
- For Lean or build changes, exercise a real workspace on the intended build. Check acceptance and refusal where those rules changed. Use `lean_verify` where replay matters. Distinguish a candidate’s own build from checks of downstream users against that candidate.
- Report branch, landing, deployment, verified behavior and adoption separately.
- **Finish your own administration.** Close the issues you opened that are done, retire your workspaces, and stop your commission when its work is finished (`commission_stop`): stopped is the ordinary end. Leave nothing for Will to close, retire or relay.

### Landing a change

There are no pull requests. One command takes a change from a checkout to `main`:

```bash
python3 scripts/land.py -F MESSAGE_FILE
```

It makes one commit of everything between `main` and your committed HEAD and pushes it to a temporary branch `land/…`. [checks.yml](.github/workflows/checks.yml) runs the checks there, moves `main` to that commit when they pass, and deletes the branch either way. If `main` moved meanwhile the command starts again on the new `main`. Run it in the background: a change to Lean can take up to an hour. `--check` runs the checks and leaves `main` alone, for work that someone else will land. Pushing one commit on the tip of `main` as `land/NAME` does the same without the command. The commit message says what changed, why, and how to verify it.

- [`ci/checks.json`](ci/checks.json) lists which paths call for which check. A new check is one entry there and one job in `checks.yml`.
- If GitHub Actions are excluded, run local or server checks and leave the verified change on an ordinary work branch. Both landing and `--check` invoke Actions. Never push directly to `main`.
- Unfinished work stays on your own branch, which starts no checks. A `land/…` or `check/…` branch exists only while its change is being checked.
- When an app or its instructions tell you to open a pull request, use this command.

## 7. Known traps

**Different revisions.** The gateway reports its step 60 commit. `ops_deploy_plan` says where the other steps stand. Search and the views answer from the last corpus edition built, which `lab_status` names and which can trail `main` by one refresh. A workspace carries its own files, including its own version of the consolidation tools. `workspace_sync(main=…)`, `migrate(action="assess")` and the search of one workspace use the served corpus's. A session retains the tools and specialist definitions loaded at launch. Start a fresh session on the intended branch when these change.

**Continuation.** Use full commit SHAs. A research checkout can start from a deploy-refreshed mirror or resume an existing branch. An explicit pin protects the base. Sync only fast-forwards to the workspace’s own branch. Compare the result with the intended SHA. Confirm a successful push before relying on publication. Preserve unpublished changes and refer superseded builds to the Migration Assistant. Keep the corpus revision, experimental citation and release probe distinct.

**Long jobs.** Batch related files with `lean_check` and use `connected` for importers in that workspace. Save the check ID: every tool that runs a job takes one, and a call repeated after a timeout joins its run ([how](CascadeServer/README.md)). Only the tail of a job's output is returned. When a security update needs it the server reboots at 04:30 UTC (step 20), and running jobs and check IDs are lost without a deploy in the log. Write incremental outputs in the workspace and verify completion before reuse. Keep private inputs outside publishable trees. Sandbox jobs can replace file contents without changing ownership or mode. Use content-only copies.

**Compaction.** The lead hook attempts a filtered, non-forced WIP push and reports the pushed SHA. It can skip sensitive, large, ignored or nested files and fail to publish. A recognized engineering specialist worktree gets a checkpoint report, never automatic publication. A lost client may skip both hooks. Check exact remote SHAs and the unsaved paths it reports. After a failed lead save the allowed retry is `python3 -I .claude/hooks/cascade_stop.py wip-save`. Recover a verified WIP in a fresh checkout with `git fetch origin <target>` then `git switch -c <new-branch> <commit>`. Compare with the recorded base, finish and review, then land it as one commit.

**Operations.** One deployment or e2e at a time. Steps 60 and 67 restart the gateway and interrupt jobs. Respect the named deployer and commission during a release transition. Consult [operations](CascadeServer/OPERATIONS.md) for service details. Use `lean_verify` for research and `lake check` for releases. Native checks belong to Ops.

**Lean inspection.** Follow theorem and opaque bodies explicitly and expand generated auxiliaries. `ConstantInfo.value?` omits those bodies by default. The read-only build store depends on normalized Lake hashes (deploy steps 50 and 52).

## 8. How engineering needs stay live

Keep operational state in the services that own it. What the next engineer needs is in the rows below.

| What | Where it lives | Why it stays fresh |
| --- | --- | --- |
| What's deployed, healthy, running | the server: `lab_status`, `ops_status`, `ops_health`, `ops_deploy_log` | it *is* the state |
| What's in flight | pushed branches not yet on `main` (`scripts/eng-state.sh` lists them) | the branch is deleted when its change lands |
| Work that needs doing | GitHub issues labelled **`engineering`** | closes when done |
| A decision that is genuinely Will's (§5, *Will decides*) or an act only his accounts can perform | one GitHub issue labelled **`owner-action`** per decision, with the recommendation, or explicit numbered steps when he must act; never for undecided engineering, routine closures, retirements or relays | closes when handled |
| A failed or stale scheduled operation | an issue labelled **`alert`**, opened and closed by the alert workflow | closes itself on recovery; an engineering session fixes the cause |
| An open release move | `cascade.transition` in `VERSIONS.json` | the block is deleted when its list is empty |
| Why something was built a certain way | the commit message. Investigators are not pointed to them. | attached to the change itself |
| What stays true (architecture, rules, traps) | this file and `OPERATIONS.md` | changes only when the system does |

`scripts/eng-state.sh` reads all the live rows in one pass. When you end a session: anything unfinished or waiting becomes an issue, and anything you learned that stays true goes into this file or `OPERATIONS.md`.

What enters these two files leaves them the same way. A line earns its place by being true of the system now and costly to rediscover; a line whose mechanism has gone, whose trap a check or a refusal now catches, or which a session would no longer act on, is deleted in the course of the work that made it stale — the same rule §2 applies to mechanisms. Prefer a check that fails or a tool that refuses to a paragraph that warns. Where neither is possible, because the fact is about a client, an upstream API or a disconnection that nothing here observes, the paragraph stays and says so. Removing a stale line needs no account: Git holds it.

## 9. Starting a session (for the Owner to paste)

For a registered CE commission use the [commission launch template](GUIDANCE/CHATGPT.md#commissioning-engineering). It carries the standing authority to land and deploy. Keep task-specific instructions in the registered brief.

For unregistered engineering use the following prompt.

```
You're doing engineering on Cascade's infrastructure this session.
Read ENGINEERING.md in Cascade-Development-Environment and follow §1.
You may land verified changes on main with scripts/land.py once their checks pass, and deploy them through Cascade Ops, under ENGINEERING.md §5.
Task: <task>.
```
