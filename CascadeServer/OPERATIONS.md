# Cascade research server: operations

For engineers running the server. Researchers don't need this file: [README.md](README.md) is the researcher's guide.

## Architecture

```
Claude Code / ChatGPT / CLI ──HTTPS──▶ Caddy (TLS) ──▶ gateway (cascade-gw, 127.0.0.1:8471)
                                                          │ tokens · workspaces · git · Beam bridge
                                                          ├─ sudo cascade-job ─▶ systemd unit (limits)
                                                          │                       └─ bwrap sandbox as cascade-w-<ws>
                                                          │                          no network · no host paths
                                                          │                          /lab/foundation = overlay(shared build, ws layer)
                                                          │                          /work = checkout · elan read-only
                                                          ├─ Unix socket ──▶ bank service (cascade-bank)
                                                          │                    original sampler · ledger · packets
                                                          ├─ Unix socket ──▶ research memory (cascade-research)
                                                          └─ Unix socket ──▶ library (cascade-library)
                                                                               records · views · git ──SSH──▶ GitHub (private)
```

| Identity | Owns | Can reach |
| --- | --- | --- |
| `cascadeadmin` | administration (SSH key only, sudo) | everything |
| `cascade-lean` | toolchains, Mathlib, compiled builds, indexes | — (read-only to others) |
| `cascade-gw` | tokens (hashed), workspace metadata, git dirs | `sudo cascade-job` only; bank socket |
| `cascade-w-<ws>` | one workspace | only that workspace, inside its sandbox |
| `cascade-bank` | population, ledger, request journal, packets | nothing (no network namespace) |
| `cascade-research` | record repository, request journal, its GitHub key | GitHub over SSH (fetch/push of `research-memory` only); no listener |
| `cascade-library` | library registry, restricted texts, journal | nothing (no network namespace) |

Research computation is treated as arbitrary code. It runs only as its workspace's user, inside bubblewrap: new namespaces, no network, all capabilities dropped, `no_new_privs`, and only the workspace, the shared read-only toolchain and its own copy-on-write foundation mounted. It also runs in a transient systemd unit with memory, CPU, task and wall-clock limits. The gateway never runs workspace content. Its file access refuses symlinks at every path component, and its git uses a private git directory with hooks disabled. The bank listens only on a Unix socket that only the gateway's group can open, and it runs with no network namespace.

## Extension points

Services beside the gateway connect the same way. **CascadeResearch** (the research memory) was the first built this way, **CascadeLibrary** the second, and **CascadeLessons** (lesson readers, named or anonymous, and their feedback) the third. Each service has:

- **Its own service and identity.** A separate system user and process, owning its own data, reachable by the gateway only over a Unix socket whose group only the gateway holds. Research sandboxes cannot reach it. CascadeResearch: `cascade-research`, `/run/cascade-research/research.sock`, group `cascade-researchclient`, data in `/srv/cascade-research`. CascadeLibrary: `cascade-library`, `/run/cascade-library/library.sock`, group `cascade-libraryclient`, data in `/srv/cascade-library`; no network namespace. CascadeLessons: `cascade-lessons`, `/run/cascade-lessons/lessons.sock`, group `cascade-lessonsclient`, data in `/srv/cascade-lessons/state` (SQLite).
- **Its own module in the gateway** (`gateway/cascade_gateway/<service>.py`). Its operations are registered as MCP tools and REST operations in `app.py`, with `readOnlyHint` on read-only tools. CascadeResearch: `research.py`, tools `research_*`. CascadeLibrary: `library.py`, tools `library_*`. CascadeLessons: `lessons.py`, tools `lesson_invite` and `lesson_feedback`, plus the lesson site's reader routes under `/_lesson/`. These routes are the one public surface besides OAuth: they answer only for the lessons hostname and authenticate by invite cookie.
- **Its own permission.** An entry in `SCOPES`/`SCOPE_DESCRIPTIONS` (`core.py`), added to `GRANTABLE` (`oauth.py`) only once the service works. Existing tokens and OAuth connections then need a new grant to use it. CascadeResearch: `memory`. CascadeLibrary: `library`. CascadeLessons: `lessons` (not yet in `GRANTABLE`; admin tokens and the CLI cover it until it has worked in production).
- **Deployment and recovery.** A numbered deploy step and unit, and a section in `cascade-backup` if it holds data that GitHub does not. CascadeResearch: `65-research`, `cascade-research.service`; backup archive `research/` (a git bundle of every branch, so unpushed records survive too, plus the request journal and key). CascadeLibrary: `66-library`, `cascade-library.service`, the `cascade-library` admin CLI; backup archive `library/` (registry and restricted texts, encrypted). CascadeLessons: `67-lessons`, `cascade-lessons.service`, the `cascade-lessons` CLI; backup archive `lessons/` (a consistent copy of the readers' store).

Nothing in the gateway, OAuth or sandbox design changes to admit them.

## Operations (as `cascadeadmin`)

```sh
ssh cascade-lab                                        # admin key; password and root logins are disabled
cascade-admin health                                   # services, disk, memory, builds, bank head
cascade-admin token create NAME research,bank          # shown once; revoke with `token revoke ID`
cascade-admin restart [gateway|bank|research|library|all]
cascade-admin research [status|sync|key]               # research memory; key = public half for GitHub
cascade-library [status|ingest|delivery|withdraw|get]   # library: hold a text, set who may receive it
cascade-lessons [status|invite LABEL|invites|revoke ID|feedback …]   # lesson readers and their feedback
sudo /opt/cascade/src/CascadeServer/deploy/apply.sh COMMIT [STEP…]   # converge to a commit
sudo cascade-backup run | verify | drill               # off-server encrypted backup; bank restore; full restore drill
```

Backups: every archive is age-encrypted and kept on the server in `/var/lib/cascade-backup/repo`, a plain directory holding the last 60 of each kind (`CASCADE_BACKUP_KEEP`). The off-server copy in the private `Cascade-Case-Bank` is a **snapshot, not a history**: each run force-pushes one parentless commit holding the newest 4 archives of each kind (`CASCADE_BACKUP_OFFSITE_KEEP`) and `HEAD.txt`. That keeps every push the same bounded size, inside GitHub's 100 MB file and 2 GiB push limits. Until #238 the backup repository kept every archive ever written; it outgrew those limits on 5 December 2026. An archive over 95 MB is refused before the push, and a failed push makes the run exit non-zero with git's own error in the journal. The drill checks that the remote equals the last snapshot pushed and holds each kind's newest local archive.

Deploy steps (idempotent; `apply.sh` runs 20–70): `00-admin-access`, `10-harden-ssh` (once, explicitly), `20-base` (packages, updates, firewall, swap, AppArmor for bwrap), `30-identities`, `40-toolchains`, `50-foundations`, `55-directory`, `60-services` (restarts the bank only if its code changed), `65-research`, `66-library`, `67-lessons` (the lessons service and the invite-only lesson site at `CASCADE_LESSONS_HOSTNAME`; [Lessons](../Lessons/README.md)), `70-backups`. Host settings live in `/etc/cascade/server.env` ([example](config/server.env.example)): hostname, limits, backup target. Nothing in the repository is provider-specific. **Restore drill.** `cascade-backup drill` (weekly by `cascade-backup-drill.timer`, on demand with `cascade-admin backup drill` or `ops_backup_drill`) decrypts the newest archive of every kind and checks it the way a restore would use it: the bank snapshot validated and restored into a scratch copy (`verify`), the research bundle cloned and its recorded HEAD found there and in the live memory, the library unpacked, the lessons store integrity-checked, and the lab archives read. It also checks that the off-server copy equals the local one, that each kind's newest archive is under `CASCADE_BACKUP_MAXAGE_H` (24) hours old, and that archives are sealed to the Owner's recovery key as well as the server's. It touches no service. The result is `/var/lib/cascade-backup/DRILL.json`, shown by `cascade-admin health`. What it cannot prove is that the Owner's offline key decrypts them; only the Owner can test that. Recovery on a new Ubuntu 24.04 host is: create the admin key login, clone this repository to `/opt/cascade/src`, copy `server.env`, run `apply.sh`, and restore the bank from the latest backup (`cascade-backup verify` shows the procedure working).

## Operations through the gateway

The server and GitHub are the system of record; no one needs the Owner's Mac to run the server. Nine MCP tools (also REST) need the `ops` permission, including `ops_connect_code(minutes=15, ops=false)`, a one-time code to approve a Claude or ChatGPT connection without SSH (never an owner code; `ops=true` for a connection that must keep `ops`). The others: `ops_deploy(commit, steps, then_e2e=true)`, `ops_e2e(steps)`, `ops_status(op)`, `ops_health`, `ops_deploy_log(lines)`, `ops_reconcile(snapshot)`, `ops_backup_drill` and `ops_native_check(build, include_nanoda=false)` (the per-kernel native check of a verified build: `cascade-native-check`, each kernel as `cascade-lean` under `ProtectSystem=strict`, no network, capped at `CASCADE_NATIVE_CHECK_MEMORY_MAX` (7G) + `CASCADE_NATIVE_CHECK_SWAP_MAX` (4G); hours; result in `ops_status`).

- **The Cascade Ops connector** (`https://api.cascadelab.dev/ops/mcp`) is how Claude sessions get `ops`. It lists the eight ops tools and nothing else (not `ops_connect_code`), and its OAuth grant is `ops` only: the approval page offers no permission boxes and accepts only a `connect-code --ops` code (an ordinary code is refused and not spent). The Owner adds it once as its own claude.ai connector and sets its tool permissions there: `ops_status`, `ops_health`, `ops_deploy_log` and `ops_e2e` Always allow; `ops_deploy`, `ops_native_check`, `ops_reconcile` and `ops_backup_drill` Needs approval. Each risky call then waits for his Allow on whichever device he's using, and a run with no one to approve can't deploy. It's a separate connector, so reconnecting Cascade Lab never touches it; research chats leave it switched off.
- **Other routes to `ops`,** for clients without Claude's tool approvals (ChatGPT, command-line sessions) or break-glass: `cascade-admin token create NAME ops` (a static token, held outside any transcript and revoked when done), or `cascade-admin connect-code --ops` used on the Cascade Lab connector, which adds `ops` to that connection. The Cascade Lab approval page never offers `ops`. Admin tokens include it.
- **Keeping `ops` on a Cascade Lab connection.** claude.ai holds one grant per connector per account, shared by every chat. Reconnecting replaces it: approve the reconnect with an ordinary `connect-code` and the account's chats lose `ops`, though the older grant stays valid on the server, unused (4 Dec; notes S-9). This is why `ops` now lives on its own connector. Refreshing a token keeps `ops`. The server can't carry `ops` across a re-approval by itself: every claude.ai user shares one client id, so "same client" doesn't mean "same person".
- **`token list`** marks each token `live`, `live until …`, `EXPIRED …` or `REVOKED …`. OAuth access tokens expire after an hour and are not revoked, so most of the list is `EXPIRED`.
- **What it can do.** Exactly what `apply.sh` and `cascade-admin` already allow, narrowed. Every call goes through `/usr/local/sbin/cascade-ops` (root, by sudo), which validates its arguments: deploys take a commit id and step numbers 20-79, keep `apply.sh`'s rules (merged only, one deployer, never dropping the live commit, every attempt logged as `NAME via gateway`), and can't pass `--unmerged` or `--rollback`. Those, and steps 00/10, stay with SSH.
- **How it runs.** A deploy or e2e runs in its own systemd unit (`cascade-ops-<op>`), so a deploy that restarts the gateway doesn't kill itself. The tool returns an operation id at once; `ops_status` gives state, exit codes, e2e counts and the log's tail. Records and logs: `/var/log/cascade/ops/`. A deploy is followed by e2e unless `then_e2e=false`.
- **e2e and deploys exclude each other.** e2e holds the deploy lock for its whole run (notes E-1): a deploy started meanwhile is refused, and so is an e2e run during a deploy.
- **SSH** (`ssh cascade-lab` from the Owner's Mac) stays for break-glass and recovery: unmerged or rollback deploys, steps 00/10, token revocation if the gateway is down.

## Deploying

One deployer at a time, and only commits merged to `main`. `apply.sh` enforces it:

- A second deploy while one runs is refused, never queued.
- A commit not on `origin/main` needs `--unmerged "REASON"`.
- A commit that does not contain the currently deployed one needs `--rollback "REASON"`, so no deploy silently removes someone else's change (as happened on 3 December).
- Every attempt, refusals included, is appended to `/var/log/cascade/deploy.log`: who (`--by NAME` adds an agent's name to the sudo user), the commit, the previous commit, the steps, any override and the result. Read it with `apply.sh --log`. `/etc/cascade/DEPLOYED_COMMIT` changes only after every step succeeds.

## Toolchains: how the server handles them
- **Registry.** `VERSIONS.json`: `toolchains` (elan selector, Lean commit, full pins), `cascade.builds` (release, toolchain, `mathlib_rev`, adaptation, and a `status` recording what happened when it was built: `verified`, `candidate` (registered, not yet built or not yet reviewed; never selected) or `incompatible`), and per release its `builds` list, its explicit `ordinary_build` (notes T-1: the Owner's choice; it must be listed and `verified`, with no fallback to another build) and a release `status` (`candidate`, `prerelease`, `adopted`, `superseded` with `superseded_by`). `cascade.transition` lists a release move's open items. `scripts/cascade_versions.py` resolves all of it.
- **Registering a build:** add the toolchain and the build to `VERSIONS.json` and list it under the release (PR, merge). Deploy then: step 40 installs every registered toolchain and refuses a commit mismatch; 45 builds Lean Beam v0.2.0 for toolchains without a bundled `lean-beam-mcp` (4.36+ bundle it); 50 runs `foundation_build.py` for every registered build not present (extract the pinned archive, verify the manifest, change only `lean-toolchain`, the lakefile Mathlib `rev` and the Lake-regenerated manifest, prove no `.lean` changed, `cache get`, `lake build`); it publishes `STORE/<build_id>` with `identity.json` `status` `verified-build` or `incompatible` (exit 2, still published as evidence); 52 keeps the Mathlib shelf that release workspaces build from; 55 indexes declarations of verified builds only, and builds each verified build's served reference index (`shared/directory/<build_id>/refs/`: CascadeLab's DeclTrace, private declarations included, assembled by `deploy/ref_index.py`; rebuilt when the build, DeclTrace or the assembler changes; a failure warns and the gateway falls back to its probe).
- **Checking:** the server's verdict is `identity.json`; the registry's is `VERSIONS.json` `status`. `lab_status` shows both (`registry_status`, `server_status`). Step 50 records a standard `lake check` in `identity.json` (`lake_check`) for every verified build (#176), stops the deploy if the registry and the server disagree about any build's status (#177, T-2), and stops it if the active release's ordinary build is absent or did not verify on the host. `workspace_create` refuses a build that isn't `verified-build` here.
- **Workspaces** pin `release`, `build_id` and `toolchain` at creation (`core.create_ws`, `cascade-job ws-create`) and keep them. `cascade-job` puts that toolchain's `bin` first on `PATH` in the sandbox; the `beam` profile uses the toolchain's bundled Beam if present, else the shared v0.2.0 build.
- **Checks and the admission audit** (`sandbox/elab.py` → `scripts/research-lean.py` `admission_audit`) run on the workspace's toolchain. The audit is itself a Lean metaprogram (`env.constants`, `getModuleIdxFor?`, `header.moduleNames`, `collectAxioms`), so a new toolchain must be checked for the audit as well as for Cascade.
- **CascadeLibrary:** `library_rebuild` runs in the named workspace. `mode=lakefile` (`elab.py lakebuild`) requires the companion's `cascade` requirement to be the release's tag commit, and serves Mathlib and the other packages from the workspace foundation's checkouts, offline (`MATHLIB_NO_CACHE_ON_UPDATE=1`, #120).
- **Toolchain stated outside `VERSIONS.json`** (check each when adding a toolchain): `CascadeLab/cascadelab/__init__.py` `LEAN_VERSION` (used only by a standalone Lab; in the repository and on the server the expected Lean follows the foundation through `env.expected_lean()`), the per-foundation runtime locks in `CascadeRuntime/locks/`, `ci/lean-smoke`, and the Cascade repository's `NATIVE/LEAN` and `NATIVE/BENCH` `lean-toolchain` files and lakefile Mathlib `rev`.

## Measured on the first host

Contabo VPS, 6 vCPU, 11 GiB RAM, 8 GiB swap, 300 GB disk. Times are wall-clock.

| Operation | Result |
| --- | --- |
| Build `1.0.0+lean4.35.0` (Mathlib from its official cache, all of Cascade compiled) | 33 s cache + 6.5 min build; verified; `.lean` tree digest `a8e6ac4c…` (318 files) |
| Build `1.0.0+lean4.36.0` | 73 s Lake update + 5.4 min build; **incompatible**: same three modules as the local trial |
| Declaration index (Cascade 1.0.0 + all of Mathlib) | 511,435 declarations (17,664 Cascade) in 2.5 min; 7.1 GB peak RSS; 66 MB on disk |
| Lean Beam v0.2.0 build for Lean 4.35.0 | 1.8 min, once |
| Create a workspace | 3.3 s (checkout; no download or compilation) |
| `lean_check` of B3-A07 `Attribution.lean` with its 11 local imports | 211 s, all 12 admitted (measured while the 4.36.0 build was using every core) |
| Two workspaces, each elaborating a module that imports all of Mathlib, concurrently | 200 s each, mostly the admission audit's pass over ~500k constants; peak memory in use 3.1 GB |
| Beam `lean_sync` + `lean_goals` on a workspace file importing Cascade | works; warm session per workspace (~1 GB) |
| Bank draw (synthetic), retry, concurrent draws, restart replay | seconds; distinct families; chain verifies; durable replay |
| Reboot | gateway, bank and backup timer back within a minute; overlays re-mounted on first use; bank head unchanged |
| Disk | toolchains 9.4 GB; each foundation build ~8 GB; Beam 0.7 GB; a workspace ~54 MB plus its build layer; 38 GB of 290 GB used |
| Idle | gateway 68 MB, bank 17 MB; ~650 MB used in total |

**Capacity.** With 11 GiB of RAM, plan on two or three concurrent Lean elaborations that import all of Mathlib, or about four that import only Cascade, alongside a few warm Beam sessions. The research slice is capped at `CASCADE_RESEARCH_MEM` (8G) and each job at `CASCADE_JOB_MEM` (6G), so a runaway job is killed before it affects the services. Disk is not a constraint at this size. A larger plan would mostly add concurrency; that is the Owner's decision.

**Admission (CE-16).** The gateway runs at most `CASCADE_JOB_SLOTS` (default 4) compute jobs at once: every `run_job` (lean_check, lean_verify, snippets, inspection, Lab, Python, lake, release checks) and every Beam call takes one slot for as long as it computes. Work over the limit waits in a queue; nothing is refused for ordinary saturation. The queue starts research before engineering (`eng-*` workspaces, CE commissions) before test work (`e2e-*`, CE-99); within a class, the workspace with the fewest running jobs goes first, then arrival order; a waiting job rises one class every `CASCADE_JOB_QUEUE_AGE_SECS` (300) so lower classes always finish. Running jobs are never preempted. Timeouts, cancellations, disconnects and dead processes release their slot. `lean_check` returns a check_id at once, waits up to `CASCADE_CHECK_LONG_POLL_SECS` (40) for the result per call, and reports `queued` (with position) or `running` until `complete`. e2e's own jobs (`e2e-*` workspaces) run at CPUWeight 25 and Nice 10 (set in `cascade-job`). The gateway writes its running and queued jobs to `state/gateway/jobs-active.json`; `ops_status` shows it as `gateway_jobs`, and deploy steps 60 and 67 log it before they restart the gateway, which interrupts all of it. Each job's line in `state/jobs/` carries `queue_secs` beside `secs`.
