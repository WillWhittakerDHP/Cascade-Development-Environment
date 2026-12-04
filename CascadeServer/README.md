# Cascade research server

A persistent laboratory for Cascade mathematics. Lean, Mathlib, the compiled Cascade release, CascadeLab and the case bank are already there; an investigation opens a workspace and starts on mathematics. Researchers reach it over authenticated HTTPS, through MCP or the `cascade-lab` CLI. They never get a shell on the host.

[Front door](../README.md) · [Environment guide](../GUIDANCE/ENVIRONMENT.md) · [Release registry](../VERSIONS.json) · [4.36 compatibility result](MIGRATION_4.36.md)

## For researchers

The server is **`https://api.cascadelab.dev/mcp`**, a standard remote MCP endpoint (Streamable HTTP) that any MCP client can use; the root domain `cascadelab.dev` is reserved for documentation or a website. Nothing here depends on one AI provider: the same tools are also plain HTTPS (`/api/v1/<operation>`) and a command-line client.

### Connect

| Client | How |
| --- | --- |
| **Claude Code** (cloud or terminal) | The repository's [`.mcp.json`](../.mcp.json) reads `CASCADE_LAB_URL` (`https://api.cascadelab.dev`) and `CASCADE_LAB_TOKEN` from the environment. In a cloud environment, set both as environment variables and allow `api.cascadelab.dev` in its network settings. Or connect with OAuth: `claude mcp add --transport http Cascade_Lab https://api.cascadelab.dev/mcp`, then `/mcp` to sign in. |
| **Claude** (claude.ai, Desktop, mobile) | Settings → Connectors → Add custom connector → URL `https://api.cascadelab.dev/mcp`. Either OAuth client option works ("Claude's published identity" or "Register automatically"). Approve on the Cascade Lab page that opens. |
| **ChatGPT** | Settings → Apps & Connectors (developer mode where required) → create a connector → URL `https://api.cascadelab.dev/mcp`, authentication **OAuth**. Approve on the Cascade Lab page. Plans limited to read/fetch see the read-only tools, including `search`/`fetch`; plans with full MCP see everything granted. |
| Anything else | OAuth 2.1 (discovery at `/.well-known/oauth-protected-resource/mcp`), or a bearer token from an administrator. |

**Approving a connection.** The approval page asks for a one-time connection code: run `ssh cascade-lab cascade-admin connect-code` on your Mac. The code is valid for 15 minutes and works once. The page also shows which permissions to grant. `cascade-admin connections` lists connected clients; `cascade-admin disconnect CLIENT_ID` ends one immediately. Access tokens last an hour, and refresh tokens 90 days with rotation.

### Permissions

| Scope | Grants |
| --- | --- |
| `inspect` | search and inspect declarations (Cascade and Mathlib), dependencies, version comparisons — read-only |
| `source` | read source and exposition of registered releases and historical versions — read-only |
| `experiment` | CascadeLab instruments and Python experiments in sandboxed workspaces |
| `lean` | workspaces, files, Lean elaboration, Lean Beam, publishing branches |
| `bank` | the living case bank |
| `memory` | the research memory (CascadeResearch): search, read and contribute records |
| `library` | CascadeLibrary: search and read held texts (as each source's delivery setting allows), register sources, extraction cards, formalizations, bridges, reviews and assessments |
| `admin` | administration (server-side only; never granted through OAuth) |

A token can hold any combination; `research` is shorthand for the first four (it does not include `bank`, `memory` or `library`).

### Tools

| Purpose | MCP tools (read-only ones marked ◦) |
| --- | --- |
| The adopted mathematics | ◦`get_active_foundation`, ◦`lab_status` |
| Mathematical inquiry | ◦`search_theorems`, ◦`inspect_definition`, ◦`trace_dependencies`, ◦`compare_versions`, ◦`find_related_mathlib_results`, ◦`source_list`, ◦`source_read`, ◦`search`, ◦`fetch` |
| CascadeRuntime: Lean | `workspace_create`, ◦`workspace_list`, `file_write`, ◦`file_read`, ◦`file_list`, `lean_check` (`connected` builds importers), `lean_snippet`, `evaluate_expression`, `inspect_proof_goals`, `beam` (all Lean Beam operations; ◦`beam_tools`), `lake`, `workspace_publish`, `workspace_sync`, `job_cancel`, `workspace_retire` |
| CascadeLab | `lab` (any instrument), `experiment_with_histories`, `python_script` |
| Case bank | `bank_draw`, `bank_open`, `bank_add`, `bank_note`, `bank_flag`, `bank_retire`, ◦`bank_exposure`, ◦`bank_status`, ◦`retrieve_draw`, ◦`inspect_sampling_provenance`, `bank_close`; with CascadeLab 1.2.0: `bank_find`, `bank_seal`, `bank_answers`, `bank_unseal`, `bank_amend` |
| Research memory | ◦`research_on`, ◦`research_search`, ◦`research_get`, ◦`research_history`, ◦`research_view`, ◦`research_schema`, ◦`research_status`, ◦`research_validate`, `research_record`, `research_relate`, `research_maintain`, `research_review`, `research_settle` |
| CascadeLibrary | ◦`library_status`, ◦`library_search`, ◦`library_read`, ◦`library_query`, ◦`library_guide`, `library_register`, `library_rebuild`, `library_export` |

`inspect_definition` and `trace_dependencies` ask Lean itself, against the compiled build of the chosen release (default: active), in a sandboxed system workspace. Their answers say they are readings of the build, not fresh proof checks. `compare_versions` and `source_read` read the exact pinned archives of every registered identity (N, N-r2 = 1.0.0, …). CascadeLab's enumeration and comparison instruments (`oracle`, `book1-diff`, `ask`, `relational`) remain bound to original N in Lab 1.x; reach them through `lab`.

The ordinary session:

| Step | MCP tool | CLI |
| --- | --- | --- |
| See releases, builds, capacity | `lab_status` | `cascade-lab status` |
| Open or resume a workspace | `workspace_create` / `workspace_list` | `cascade-lab ws create NAME` |
| Read and write Lean | `file_read`, `file_write`, `file_list` | `cat`, `put`, `ls` |
| Elaborate files (+ local imports, admission audit) | `lean_check` (`connected` adds importers) | `cascade-lab check NAME FILE…` |
| Try a fragment | `lean_snippet` | `cascade-lab snippet NAME < f.lean` |
| Goals, hovers, proof probes, symbols | `beam` (`beam_tools` lists Lean Beam's operations) | `cascade-lab beam NAME TOOL JSON` |
| Search Cascade and all of Mathlib | `decl_lookup` | `cascade-lab decl QUERY` |
| CascadeLab instruments, Python experiments, Lake | `lab`, `python_script`, `lake` | `lab`, `py`, `lake` |
| The living case bank | `bank_draw`, `bank_open`, `bank_add`, `bank_note`, `bank_flag`, `bank_retire`, `bank_exposure`, `bank_status` | `cascadelab bank …` (CascadeLab) or `cascade-lab bank …` |
| Publish to GitHub | `workspace_publish`, `workspace_sync` | `publish`, `sync` |

**Is my client current?** MCP clients cache the tool list when a connection is made (ChatGPT freezes it until the connector is refreshed), so a deploy doesn't reach a client by itself. `lab_status(my_tools=[…])`, given the Cascade tool names your client lists, answers `capabilities.current`, names the tools missing from your client and those it lists that the server no longer has, and names the tools your connection's permissions don't cover. Without `my_tools` it reports the deployed commit, the tool count and a digest. The fix it suggests: ChatGPT, Refresh in the connector's settings and start a new chat; Claude, reconnect or start a new session; missing permissions, reconnect and tick them on the approval page.

**Request ids.** One rule everywhere (bank, memory, library, commissions): 6-64 characters of `[A-Za-z0-9._-]`, starting with a letter, e.g. `b3a14-critic-001`. Every tool that takes one says so in its description (`core.REQUEST_ID_RULE`, appended at start-up). An omitted optional `request_id` is generated and returned. Retrying with the same id after an interruption never repeats a write, and reusing an id for a different call is refused.

**Commissions: where they're needed.** Ordinary intellectual work needs no commission: recording an idea (`research_record`, `relate`, `maintain`, ordinary `research_settle`), registering a library source, card or question, opening or searching the bank's reference shelf, and creating and editing workspaces. Leave `commission` and `participant_id` out, optionally say where it came from in `context` ("conversation with Will about state"), and the write is stamped with your authenticated connection and the time. Work whose integrity rests on independence belongs to a commission and needs both: every bank draw, seal, answer, unsealing and closing, `bank_retire`, `research_review`, conclusions, library formalizations, bridges, reviews and assessments, `library_rebuild` and `library_export`, and `workspace_publish`. A commission must be open in the lab (`commission_open`; `B3-A-14` is accepted as `B3-A14`; engineering commissions are `CE-01`, …), and the participant must be `lead` or an id the lead issued in it. A stopped commission refuses its lead's writes except `handoff_post` and `return_file`; specialists already running finish; a closed one refuses everyone. A case opened or found outside a commission is kept as history and excludes nothing (CascadeLab 1.2.1). Each tool's description ends with one line saying which class it is in. Participant ids are labels inside a commission, not authentication ([design](DESIGN_COMMISSIONS.md), §1).

**Roles the server enforces.** Specialists review; they don't settle: `research_settle` (settle, withdraw or reopen) is refused from any participant but `lead` (and the Owner). A librarian can't register an `assessment` of a bridge. A fidelity `review` is refused from anyone who created or updated the formalization, identified by commission and participant, so `critic-1` of B3-A14 and `critic-1` of B3-A15 are different people. `research_maintain(mark_reviewed=true)` is the Owner's alone: it needs **an Owner connection**, issued with `cascade-admin connect-code --owner` (claude.ai or ChatGPT) or `cascade-admin token create NAME SCOPES --owner`; such a connection may write as participant `owner` under any open commission. Admin tokens count as the Owner's. Within a commission, participant ids are still labels the caller states, so these rules catch mistakes, not impersonation; only a review from another commission is independent by construction.

**Settlements and conclusions.** `research_settle` keeps the grounds of a settlement on the record: the settling record and reason, plus any `scope`, `evidence` (draw ids the gateway checks in the bank ledger), and reviews from other commissions (`research_review`, pinned to the record's revision). Search results and views say how each record was settled, and whether it was independently examined. Ordinary settlements (answered, refuted, superseded) aren't gated. A settlement marked `conclusion=true` is held to the [firm rule](../GUIDANCE/README.md#conclusions-and-resolution): a stated scope, a completed draw or concluded sealed examination under the settling commission, and a review from another commission at the current revision, with none that fails. A later revision (a change to what the record depends on; links such as supports or relates are harmless) withdraws a conclusion and marks an ordinary settlement as revised since. The server checks that the evidence exists, is linked and is independent by commission. Whether it was substantive stays a judgment for people, and adoption stays Will's. Details: [FORMAT §8](research/FORMAT.md).

**Workspaces.** A workspace is a checkout of a branch (default `lab/<name>`, started from `research/book-iii`) pinned to one computational build of one Cascade release: by default the active release's ordinary build. Creation takes seconds: nothing is downloaded or recompiled. The compiled foundation is shared read-only, and each workspace writes into its own copy-on-write layer, so Lake builds inside a workspace stay incremental and persist across conversations. A workspace keeps its pin until someone creates a new workspace on another build. Retiring moves files aside; nothing is deleted.

**What a check means.** `lean_check` is fresh elaboration of exactly the listed modules and their local imports, with the research runner's admission audit (no `sorryAx`). It uses the same code as the CI research check. The foundation and Mathlib are a cached build of the pinned release and are not re-checked by it. Independent verification stays in [GitHub Actions](../.github/workflows).

**Beam.** Each workspace gets one warm, sandboxed `lean-beam-mcp` whose Lake root is the workspace's foundation project. Research files appear under `W/` (the checkout), so `lean_sync` takes `{"path": "W/COMMISSIONS/…/File.lean"}`. Files importing released modules (`Cascade.*`, Mathlib) work directly. Research-local imports between commission files are elaborated by `lean_check` (see *Limits*).

**Case bank.** The bank is a living collection; [ledger guide](../ledger/README.md#the-living-bank). `bank_draw` returns only the reader packet (original narratives and neutral questions) and provenance (label, ledger head, unresolved history). Keep the returned `request_id`: repeating a call with it never draws again, after any interruption. Labels never say "fresh" or "unseen"; missing history is not evidence that a case is unseen. The bank is independent of Cascade versions.

*CascadeLab 1.2.0 (adopted 2026-12-04).* `bank_find` searches the reference shelf, which holds only families in no open draw and not reserved. It returns case IDs with one-line descriptions; read a case with `bank_open`. Opening a case, or seeing it in a search result, excludes its family from evaluation draws by that participant under that commission, and nowhere else. Outside uses and authoring stay global, as do openings recorded before 1.2.0. For blind examination, `bank_seal` gives the bank a claim and returns only a `seal_id`. `bank_draw(seal_id=…)` ties a draw to it, `bank_answers` registers the immutable blind answers, and `bank_unseal` releases the claim: it is refused until every draw tied to the seal has answers. `bank_amend` appends dated notes. `inspect_sampling_provenance` shows the order as `sealed_order`. Refusals name the field and the rule it broke.

**Research memory.** CascadeResearch keeps what has been thought, found, challenged and wondered about as records: Markdown with YAML frontmatter under `research/records/` on the `research-memory` branch of the memory's own private repository, `WillWhittakerDHP/Cascade-Research-Memory` (never the release repository: the memory's key can write wherever it is installed). [`research/FORMAT.md`](research/FORMAT.md) is the format: eight kinds, grades as the kind of warrant (never raised in place; `formal` only when Lean establishes the claim as stated), relations stored once and read both ways, and version pinning with `checked_against`. Begin an investigation with `research_on CONCEPT`: by default a compact orientation (one line per record, ranked by relevance, with counts and how to continue); `depth='dossier'` gives the top records' own claims, Lean, relations and settlement grounds; `research_get(id, section=…)` expands one section of a long account. Every result carries its Cascade version and whether anyone has checked it under the active release (`current`, `checked`, `unchecked`, `experimental`). The service validates the whole record set before every commit, refuses changes to claims, grades and versions, regenerates the views (`research/views/`) and pushes. Writes are idempotent by `request_id`. The earlier register on `research/book-iii` stays authoritative until the Owner retires it; migration is reviewed and never bulk-interpreted ([format §9](research/FORMAT.md)).

**CascadeLibrary.** Literature, external theories formalized in Lean, and the proven relationships between them and native Cascade. Design: [`RESEARCH/library/CascadeLibrary_Registry_Design.md`](../RESEARCH/library/CascadeLibrary_Registry_Design.md), whose §7 records how this service implements it. The starting source list is [`CascadeLibrary_Initial_Sources.md`](../RESEARCH/library/CascadeLibrary_Initial_Sources.md). Holding a text is separate from delivering it. Texts enter only through `cascade-library ingest` on the server, and who may receive passages and snippets is an Owner-only setting for each source, enforced by `library_read` and `library_search`. New sources default to owner-only passages and no snippets. `library_rebuild` records what compiled against exactly which revisions. Whether a relationship survived, narrowed, strengthened or failed is an `assessment` an investigator registers with evidence. Fidelity reviews are scoped to named cards at a named revision, come from a critic other than the author, and are void once the revision moves. `library_export` writes the registry (never source text) into a workspace for `workspace_publish`.

**Publishing.** Nothing leaves the server until `workspace_publish`. It commits the workspace and pushes its branch, refuses `main`, and refuses anything that looks like case-bank material.

## Releases and builds

`VERSIONS.json` → `cascade.active_release` is the single pointer to adopted mathematics; [`scripts/cascade_versions.py`](../scripts/cascade_versions.py) resolves it everywhere. Mathematical source lives in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade): `v1.0.0` is exactly N-r2. A *build* is one toolchain/Mathlib environment for a release (`1.0.0+lean4.35.0`, `1.0.0+lean4.36.0`). Builds never edit `.lean` files, and each records the tree digest that proves it. The server compiles every registered build into `shared/foundations/<build_id>` with an `identity.json` (inputs, toolchain commit, package pins, timings, failures, status). A failed build is kept as evidence and cannot be selected.

To adopt a future release: tag it in `Cascade`, register its source pin, release and builds in `VERSIONS.json`, run deploy steps 50 and 55 on the server, then change `active_release`. Existing workspaces keep their pins. Experimental mathematics lives on branches (`experimental/…` in `Cascade`, or workspace branches here): it can be compiled and compared freely and is never adopted by being built.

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

Services beside the gateway connect the same way. **CascadeResearch** (the research memory) was the first built this way, **CascadeLibrary** the second, and **CascadeLessons** (lesson invitations and reader feedback) the third. Each service has:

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
sudo cascade-backup run | verify                       # off-server encrypted backup; test restore
```

Deploy steps (idempotent; `apply.sh` runs 20–70): `00-admin-access`, `10-harden-ssh` (once, explicitly), `20-base` (packages, updates, firewall, swap, AppArmor for bwrap), `30-identities`, `40-toolchains`, `50-foundations`, `55-directory`, `60-services` (restarts the bank only if its code changed), `65-research`, `66-library`, `67-lessons` (the lessons service and the invite-only lesson site at `CASCADE_LESSONS_HOSTNAME`; [Lessons](../Lessons/README.md)), `70-backups`. Host settings live in `/etc/cascade/server.env` ([example](config/server.env.example)): hostname, limits, backup target. Nothing in the repository is provider-specific. Recovery on a new Ubuntu 24.04 host is: create the admin key login, clone this repository to `/opt/cascade/src`, copy `server.env`, run `apply.sh`, and restore the bank from the latest backup (`cascade-backup verify` shows the procedure working).

## Deploying

One deployer at a time, and only commits merged to `main`. `apply.sh` enforces it:

- A second deploy while one runs is refused, never queued.
- A commit not on `origin/main` needs `--unmerged "REASON"`.
- A commit that does not contain the currently deployed one needs `--rollback "REASON"`, so no deploy silently removes someone else's change (as happened on 3 December).
- Every attempt, refusals included, is appended to `/var/log/cascade/deploy.log`: who (`--by NAME` adds an agent's name to the sudo user), the commit, the previous commit, the steps, any override and the result. Read it with `apply.sh --log`. `/etc/cascade/DEPLOYED_COMMIT` changes only after every step succeeds.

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

## Limits and open items

- **Lean 4.36.0 / Mathlib 4.36.0:** Cascade 1.0.0 does not compile unchanged (three modules; [details](MIGRATION_4.36.md)). The 4.35.0 build is the ordinary build. A compatibility candidate would need two proof repairs and a `noncomputable` mark. It is the Owner's decision and has not been prepared.
- **Beam and research-local imports:** Beam's Lake root is the foundation project, so a research file whose imports are other commission files (resolved relative to the commission directory) won't elaborate in Beam. `lean_check` handles those exactly as the CI research runner does. Files importing only released modules, Mathlib or `W/…` paths work in Beam.
- **Declaration directory:** the server index covers each verified build: Cascade and all of Mathlib, by name, module and kind. CascadeLab's richer `dir` instruments (types, references, book citations) remain bound to original N, as in Lab 1.0.0. Experimental branches are not indexed. Retargeting the Lab's bound sources to the active release would be a Lab version change.
- **Admission audit cost:** the research runner's audit scans every constant in the environment, so modules importing all of Mathlib spend most of a check there (~3 min).
- **HTTPS and remote clients:** `api.cascadelab.dev` with automatic certificates from Let's Encrypt (Caddy renews them). Connections from Claude Code cloud sessions need the hostname in that environment's network allowlist and the two environment variables. ChatGPT can use the same MCP endpoint where its product supports remote MCP with a bearer header.
- **Living bank and branches:** cases are added on the authoritative server bank. A portable branch that adds cases cannot be reconciled, because its added narratives exist only on the branch.
