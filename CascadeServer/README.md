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
| `ops` | server operations: deploy merged commits, e2e, health, the deploy log, reconcile ([OPERATIONS.md](OPERATIONS.md#operations-through-the-gateway)); issued only by `cascade-admin`, never offered on the approval page |
| `admin` | administration (server-side only; never granted through OAuth) |

A token can hold any combination; `research` is shorthand for the first four (it does not include `bank`, `memory` or `library`).

### Tools

| Purpose | MCP tools (read-only ones marked ◦) |
| --- | --- |
| The adopted mathematics | ◦`get_active_foundation`, ◦`lab_status` |
| Mathematical inquiry | ◦`search_theorems`, ◦`inspect_definition`, ◦`trace_dependencies`, ◦`compare_versions`, ◦`find_related_mathlib_results`, ◦`source_list`, ◦`source_read`, ◦`search`, ◦`fetch` |
| CascadeRuntime: Lean | `workspace_create`, ◦`workspace_list`, `file_write`, ◦`file_read`, ◦`file_list`, `lean_check` (`connected` builds importers), `lean_snippet`, `evaluate_expression`, `inspect_proof_goals`, `beam` (all Lean Beam operations; ◦`beam_tools`), `lake`, `workspace_publish`, `workspace_sync`, `job_cancel`, `workspace_retire` |
| CascadeLab | `lab` (any instrument), `experiment_with_histories`, `python_script` |
| Release workspaces (Cascade's own sources) | `release_workspace_create`, `release_check`, `release_publish`; with `file_*`, `lake`, `beam`, `lean_snippet` as usual |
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

**Retrospective recovery.** Search an exact commission ID (e.g. `B3-A09`) to include recorded source provenance, even if the ID is absent from the claim. `research_search(source_commission=...)` lists origin and cited associations; `origin_commission=...` restricts to the origin field. These associations are derived from recorded text, not proof of commission participation. `research_get(id, section="sources")` gives origin, Lean pins, source links and ready-to-use pinned source locators without the full body. `source_read(path, source="exp:<full commit>", declaration="Qualified.name")` locates bounded textual declaration candidates in the development mirror; `start_line`/`end_line` select a window. This is source inspection, not a compiled declaration check, and absent mirror objects return their exact GitHub link. Accented mathematical concept tags are accepted and human-text retrieval is accent-insensitive. Existing source archives and the adopted build are unchanged.

For compiled experimental evidence, use `inspect_experimental(workspace, source, path, name)` with a research workspace on the intended foundation and the full Git commit. Repeat the same call while its state is `running`. The completed result gives the type, axioms and hashes of the freshly compiled commission files. Source reads also consult the development checkout refreshed by the deployer. `research_status` reports whether the running research service matches the deployment. Deploy steps 60 and 65 together for changes spanning the gateway and research service.

For a recovery with many findings, `research_record_batch(records)` previews the proposed IDs and validates relations across the set. Use a stable `request_id` and `dry_run=false` for a single commit and push of up to 50 individually retrievable records. One commission and participant binding covers the batch. Supply a date and slug per item if another item needs to refer to its ID across a date change.

**CascadeLibrary.** Literature, external theories formalized in Lean, and the proven relationships between them and native Cascade. Design: [`RESEARCH/library/CascadeLibrary_Registry_Design.md`](../RESEARCH/library/CascadeLibrary_Registry_Design.md), whose §7 records how this service implements it. The starting source list is [`CascadeLibrary_Initial_Sources.md`](../RESEARCH/library/CascadeLibrary_Initial_Sources.md). Holding a text is separate from delivering it. Texts enter only through `cascade-library ingest` on the server, and who may receive passages and snippets is an Owner-only setting for each source, enforced by `library_read` and `library_search`. New sources default to owner-only passages and no snippets. `library_rebuild` records what compiled against exactly which revisions. Whether a relationship survived, narrowed, strengthened or failed is an `assessment` an investigator registers with evidence. Fidelity reviews are scoped to named cards at a named revision, come from a critic other than the author, and are void once the revision moves. `library_export` writes the registry (never source text) into a workspace for `workspace_publish`.

**Release workspaces.** Work on Cascade's own sources (proof repairs, a port to a new toolchain) happens on the server, not on anyone's computer. `release_workspace_create(workspace, branch)` checks out [Cascade](https://github.com/WillWhittakerDHP/Cascade) on a `candidate/<name>` or `port/<name>` branch (an existing one is checked out; otherwise it starts from `main`). The checkout's `NATIVE/LEAN` project sits where a foundation usually is, so `file_read`/`file_write`, `lake` (`build`, `env`, …), `beam` and `lean_snippet` work on it as usual. Its toolchain is the checkout's `lean-toolchain`, and Mathlib and its dependencies come from the server's shelf at the manifest's exact revisions, offline: a pin the server can't serve is refused with the fix (register a build with that toolchain and Mathlib, a candidate will do). `release_check` builds the default targets, which include Cascade's `Audit`, and writes `RELEASE_CHECK.json` (head, Lean tree digest, toolchain, Mathlib, failed modules, the Audit's report, axioms). `release_publish` commits (never `.lake/`) and pushes the branch to Cascade; `main` and tags are never written. Informal (no commission): the pull request to Cascade is the review, and adoption stays the Owner's. [Design](proposals/release-workspaces/DESIGN.md).

**Publishing.** Nothing leaves the server until `workspace_publish`. It commits the workspace and pushes its branch, refuses `main`, and refuses anything that looks like case-bank material.

## Releases and builds

`VERSIONS.json` → `cascade.active_release` is the single pointer to adopted mathematics; [`scripts/cascade_versions.py`](../scripts/cascade_versions.py) resolves it everywhere. Mathematical source lives in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade): `v1.0.0` is exactly N-r2. A *build* is one toolchain/Mathlib environment for a release (`1.0.0+lean4.35.0`, `1.0.0+lean4.36.0`). Builds never edit `.lean` files, and each records the tree digest that proves it. The server compiles every registered build into `shared/foundations/<build_id>` with an `identity.json` (inputs, toolchain commit, package pins, timings, failures, status). A failed build is kept as evidence and cannot be selected.

To adopt a future release: tag it in `Cascade`, register its source pin, release and builds in `VERSIONS.json`, run deploy steps 50 and 55 on the server, then change `active_release`. Existing workspaces keep their pins. Experimental mathematics lives on branches (`experimental/…` in `Cascade`, or workspace branches here): it can be compiled and compared freely and is never adopted by being built.

## Limits and open items

- **Lean 4.36.0 / Mathlib 4.36.0:** Cascade 1.0.0 does not compile unchanged (three modules; [details](MIGRATION_4.36.md)). The 4.35.0 build is the ordinary build. A compatibility candidate would need two proof repairs and a `noncomputable` mark. It is the Owner's decision and has not been prepared.
- **Beam and research-local imports:** Beam's Lake root is the foundation project, so a research file whose imports are other commission files (resolved relative to the commission directory) won't elaborate in Beam. `lean_check` handles those exactly as the CI research runner does. Files importing only released modules, Mathlib or `W/…` paths work in Beam.
- **Declaration directory:** the server index covers each verified build: Cascade and all of Mathlib, by name, module and kind. CascadeLab's richer `dir` instruments (types, references, book citations) remain bound to original N, as in Lab 1.0.0. Experimental branches are not indexed. Retargeting the Lab's bound sources to the active release would be a Lab version change.
- **Admission audit cost:** the research runner's audit scans every constant in the environment, so modules importing all of Mathlib spend most of a check there (~3 min).
- **HTTPS and remote clients:** `api.cascadelab.dev` with automatic certificates from Let's Encrypt (Caddy renews them). Connections from Claude Code cloud sessions need the hostname in that environment's network allowlist and the two environment variables. ChatGPT can use the same MCP endpoint where its product supports remote MCP with a bearer header.
- **Living bank and branches:** cases are added on the authoritative server bank. A portable branch that adds cases cannot be reconciled, because its added narratives exist only on the branch.

## Engineering

Architecture, extension points, administration, deployment and measurements: [OPERATIONS.md](OPERATIONS.md). Live state and what's in flight: [ENGINEERING_HANDOFF.md](ENGINEERING_HANDOFF.md).
