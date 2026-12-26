# Cascade research server

A persistent place to work on Cascade mathematics. Lean, Mathlib, the compiled Cascade release, the Laboratory (CascadeLab) and the case bank are already there; an investigation opens a workspace and starts on mathematics. Researchers reach it over authenticated HTTPS, through MCP or the `cascade-lab` CLI. They never get a shell on the host.

[Front door](../README.md) · [Environment guide](../GUIDANCE/ENVIRONMENT.md) · [Release registry](../VERSIONS.json)

## For researchers

The server is **`https://api.cascadelab.dev/mcp`**, a standard remote MCP endpoint (Streamable HTTP) that any MCP client can use. The same tools are also plain HTTPS (`/api/v1/<operation>`) and a command-line client.

### Connect

| Client | How |
| --- | --- |
| **Claude Code** (cloud or terminal) | The repository's [`.mcp.json`](../.mcp.json) reads `CASCADE_LAB_URL` (`https://api.cascadelab.dev`) and `CASCADE_LAB_TOKEN` from the environment. In a cloud environment, set both as environment variables and allow `api.cascadelab.dev` in its network settings. Or connect with OAuth: `claude mcp add --transport http Cascade_Lab https://api.cascadelab.dev/mcp`, then `/mcp` to sign in. |
| **Claude** (claude.ai, Desktop, mobile) | Settings → Connectors → Add custom connector → URL `https://api.cascadelab.dev/mcp`. Either OAuth client option works ("Claude's published identity" or "Register automatically"). Approve on the Cascade Lab page that opens. |
| **ChatGPT** | Settings → Apps & Connectors (developer mode where required) → create a connector → URL `https://api.cascadelab.dev/mcp`, authentication **OAuth**. Approve on the Cascade Lab page. Plans limited to read/fetch see the read-only tools, including `search`/`fetch`; plans with full MCP see everything granted. |
| Anything else | OAuth 2.1 (discovery at `/.well-known/oauth-protected-resource/mcp`), or a bearer token from an administrator. |

**Approving a connection.** On the approval page the Owner signs in with GitHub, from any phone or computer, and ticks what the connection gets. The page names the client, the address it returns to and its id: approve only a connection you started yourself. If GitHub sign-in is not set up or not available, `ssh cascade-lab cascade-admin connect-code` on the server makes a one-time code for the same page, valid for 15 minutes. `https://api.cascadelab.dev/ops/access` lists and ends connections, as do `cascade-admin connections` and `cascade-admin disconnect CLIENT_ID|FAMILY`. Access tokens last an hour, and refresh tokens 90 days with rotation.

**When a client asks to be authorized again.** It should not have to: one approval is meant to last until the refresh token's 90 days run out. If it happens, `cascade-admin connections` now answers why — `recent_refusals` gives the last refusals with their reason (`refresh_unknown_or_expired`, `refresh_reuse_detected`, `pkce_failed`, `unknown_client`, `code_invalid`), and `metadata_fetch_failing` names any client whose Client ID Metadata Document has stopped loading. A rotated refresh token keeps working for five minutes, so a renewal cut off in transit recovers on the client's own retry; presented after that it counts as reuse and the whole chain is revoked deliberately, which `recent_refusals` will say. Both credential stores are written under a lock (`core.store_lock`), because `cascade-admin` writes them from its own process while the gateway serves — before that, a `token create` or `connect-code` landing beside a renewal could discard the credential the client had just been given. `CascadeServer/tests/oauth_test.py` holds all of this.

### Permissions

| Scope | Grants |
| --- | --- |
| `inspect` | search and inspect declarations (Cascade and Mathlib), dependencies, version comparisons: read-only |
| `source` | read the source of registered releases and the corpus: read-only |
| `experiment` | CascadeLab instruments and Python experiments in sandboxed workspaces |
| `lean` | workspaces, files, Lean elaboration, Lean Beam, publishing branches |
| `bank` | the living case bank |
| `memory` | commissions, participants, reviews and first readings |
| `library` | CascadeLibrary: search and read held texts (as each source's delivery setting allows), register publications |
| `release` | publish a release candidate branch; offered only to the Owner signed in, never ticked in advance |
| `ops` | reach server operations, on the Cascade Ops connector; [what each connection may do there](OPERATIONS.md#permissions-for-operations) is granted separately |
| `admin` | administration (server-side only; never granted through OAuth) |

A token can hold any combination; `research` is shorthand for the first four (it does not include `bank`, `memory` or `library`).

### Tools

| Purpose | MCP tools (read-only ones marked ◦) |
| --- | --- |
| The commission | ◦`commission_status`, `commission_open`, `commission_amend`, `participant_issue`, `commission_stop`, `commission_close` |
| The adopted release and the server | ◦`get_active_foundation`, ◦`lab_status`, ◦`lab_usage` |
| Orientation | ◦`landscape` (every development, compact or `detail="extended"`), ◦`development` (one of them, or the statements about one construction), ◦`inspect_definition` (one declaration, with its reviews), `opening_leads` |
| Finding mathematics | ◦`search_theorems`, ◦`search`, ◦`fetch`, ◦`trace_dependencies`, ◦`compare_unfolded`, ◦`compare_versions`, ◦`find_related_mathlib_results`, `sweep_candidates`, ◦`source_list`, ◦`source_read` |
| Does it already exist | ◦`existing` (by name, by files being written, by family; what is unsettled; coverage) |
| Judging a statement | `first_reading` (what a statement claims, before anything said about it is shown), `review_declaration` (a verdict kept at the digests you read) |
| Lean | `workspace_create`, ◦`workspace_list`, ◦`workspace_status`, `file_write`, `file_edit`, ◦`file_read`, ◦`file_list`, `lean_check` (`connected` builds importers), `lean_snippet`, `inspect_experimental`, `evaluate_expression`, `inspect_proof_goals`, `beam` (all Lean Beam operations; ◦`beam_tools`), `lake`, `job_cancel` |
| Changing the corpus | `migrate`, `workspace_sync`, `workspace_publish`, `workspace_retire`, ◦`residual_questions`, `question_answer` |
| CascadeLab | `lab` (any instrument), `experiment_with_histories`, `python_script` |
| Release workspaces and probes | `release_workspace_create` (`probe=true` for a probe), `release_check`, `release_publish` (needs `release`; never for a probe) |
| Case bank | ◦`bank_catalogue`, `bank_find`, `bank_open`, `bank_draw`, `bank_add`, `bank_casebook`, `bank_survey`, `bank_note`, `bank_apply`, `bank_applications`, `bank_flag`, `bank_retire`, ◦`bank_exposure`, ◦`bank_status`, ◦`retrieve_draw`, ◦`inspect_sampling_provenance`, `bank_close`, `bank_seal`, `bank_answers`, `bank_unseal`, `bank_amend` |
| CascadeLibrary | ◦`library_status`, ◦`library_search`, ◦`library_read`, ◦`library_query`, ◦`library_guide`, `library_register` |
| Atlas (every module of the corpus on one map, open to anyone) | ◦`atlas_info`, `atlas_accept` |

The ordinary session:

| Step | MCP tool | CLI |
| --- | --- | --- |
| See releases, builds, capacity | `lab_status` | `cascade-lab status` |
| Open or resume a workspace | `workspace_create` / `workspace_list` | `cascade-lab ws create cascade-research` |
| Read and write Lean | `file_read`, `file_write`, `file_list` | `cat`, `put`, `ls` |
| Elaborate files (+ local imports, admission audit) | `lean_check` (`connected` adds importers) | `cascade-lab check NAME FILE…` |
| Try a fragment | `lean_snippet` | `cascade-lab snippet NAME < f.lean` |
| Goals, hovers, proof probes, symbols | `beam` (`beam_tools` lists Lean Beam's operations) | `cascade-lab beam NAME TOOL JSON` |
| Search Cascade and all of Mathlib | `search_theorems`, `find_related_mathlib_results` | `cascade-lab decl QUERY` |
| CascadeLab instruments, Python experiments, Lake | `lab`, `python_script`, `lake` | `lab`, `py`, `lake` |
| Publish to GitHub | `workspace_publish`, `workspace_sync` | `publish`, `sync` |

**Is my client current?** MCP clients cache the tool list when a connection is made (ChatGPT freezes it until the connector is refreshed), so a deploy doesn't reach a client by itself. `lab_status(my_tools=[…])`, given the Cascade tool names your client lists, answers `capabilities.current`, names the tools missing from your client and those it lists that the server no longer has, and names the tools your connection's permissions don't cover. Without `my_tools` it reports the deployed commit, the tool count and a digest. The fix it suggests: ChatGPT, Refresh in the connector's settings and start a new chat; Claude, **Refresh tools list** in the connector's menu and a new session; missing permissions, reconnect and tick them on the approval page. `ops_capabilities` answers the same for the Cascade Ops connector.

**Request ids.** One rule everywhere (bank, library, commissions): 6-64 characters of `[A-Za-z0-9._-]`, starting with a letter, e.g. `a014-critic-001`. An omitted optional `request_id` is generated and returned. Retrying with the same id after an interruption never repeats a write, and reusing an id for a different call is refused.

### Searching and reading

**Declarations and dependencies.** `inspect_definition` and `trace_dependencies` ask Lean itself, against the compiled build of the chosen release (default: active). Their answers are readings of the build, not fresh proof checks. `trace_dependencies` follows theorem proofs, definition bodies and opaque values, and attributes references inside Lean's generated auxiliaries to the declaration they belong to (`via`). `transitive=true` gives the closure within Cascade's own modules with distances. Whole-library questions are answered from the build's reference index where there is one; `answered_from` and `index` say which was used and why. Each answer says whether it is `complete`.

**`search_theorems`** has several ways to match:

| `match` | Finds |
| --- | --- |
| (default) | declaration names |
| `"words"` | declarations ranked by the words of their names, docstrings and the constants their statements mention |
| `"statement"`, `"docstring"` | every query word in the statement or docstring |
| `"shape"` | statements of the same form once names are replaced by placeholders. The query is a declaration name or a statement as Lean prints it. For definitions the statement is the signature, not the body. |
| `"pattern"` | Loogle-style patterns over Cascade's own elaborated statements, with `?x` variables |
| `"related"` | generalizations, specializations, equivalent and identical statements, and unused hypotheses of a declaration |

A match is something to read, never evidence that two statements are equivalent or related. An empty result covers only what the index holds.

**`compare_unfolded(a, b, depth=2)`** asks whether two declarations agree once Cascade's own definitions are unfolded, for up to `depth` rounds (0–4). It gives both statements before and after, `same_structure_unfolded`, `same_shape_unfolded` and `definitionally_equal` (null when undecided within the budget). Repeat the call while `state` is `running`. Only `definitionally_equal: true`, confirmed with `lean_check`, licenses using one for the other.

**Mathlib.** `find_related_mathlib_results(query=…)` looks up Mathlib declarations by name fragment; `pattern=…` is a [Loogle](https://github.com/nomeata/loogle) pattern (`(?a + ?b = ?b + ?a)`, `Real.sqrt, Real.pi`, `|- _ < _ → _`) matched against Mathlib's statements. A missing index returns `unavailable` with the reason. A hit is a lead, and no hit is not evidence of absence.

**Orientation.** `landscape` and `development` are generated from the corpus. A commission's lead receives the compact landscape once, in `commission_open` or in `commission_status(participant_id="lead")`, and afterwards only the developments that changed.

**Structural leads.** After each integration a deterministic sweep ranks duplicates, equivalences, instances of open statements (`Cascade.Wanted`), limits that bear on a hypothesis, generalizations, unused explicit hypotheses, shared proofs and Mathlib-shaped statements. The served edition adds what it found inside proofs, with the reuses Lean's kernel accepted or refused. `sweep_candidates` lists them, the same for everybody who asks. Examine the mathematics before relying on a lead.

**Reviews and first readings.** `review_declaration` records a verdict at the statement, closure and gloss digests the reviewer read, and is refused if one has changed since. `inspect_definition` shows the reviews, and marks as outrun any whose statement, definitions or glosses changed. While a participant has a first reading open, every other tool is refused to calls naming that participant. A review that names an `application` judges what was concluded from a case; only `bank_applications` shows it, to whoever may see the application.

### Commissions

Ordinary intellectual work needs no commission: writing Lean in a workspace, registering a library source, reading the bank's reference shelf, creating and editing workspaces. Leave `commission` and `participant_id` out, and the write is stamped with your authenticated connection and the time. A workspace made that way opens only by the name and key `workspace_create` returned.

Work whose integrity rests on independence belongs to a commission and needs both: every bank draw, seal, answer, unsealing and closing, `bank_retire`, `review_declaration`, `first_reading`, conclusions, and `workspace_publish`. Each tool's description ends with one line saying which class it is in. The commission must be open, and the participant must be `lead` or an id the lead issued in it.

- **Numbers.** `A001`, `B001`, `C001` by phase, and `CE-01` for engineering. `commission_status("list")` gives the open commissions and the next free numbers.
- **The brief.** `commission_open(commission, title, text)` registers it. `commission_status(ID)` gives it while the commission is open. After that the server keeps it unserved. `commission_amend(commission, text, participant_id="owner")` replaces it, for whoever commissioned the work: not its lead or a specialist, except that an engineering commission's lead restates its own. `revisions`, on either call, lists the full commits of `main` the commission may read beside the corpus; a commit in the text opens nothing.
- **Stopping.** The lead stops its commission on finishing (`commission_stop`). A stopped commission refuses its lead; specialists who were at work have a day to finish, with the reads and writes that takes, and none is added. Stopped is the ordinary final state, and nothing more is owed. `commission_close` makes an immutable record for exceptional cases (`reopen=true`, with the same `participant_id`, reopens one, and answers with its brief; one stopped before the registry was renewed has none here and needs `text=`).
- **Deleting.** `ops_commission_delete(commission)`, on Cascade Ops, is for one opened by mistake. It previews the exact record and everything that depends on it; with the `digest` it returns, it deletes that record. It is refused while the commission is open, while its specialists may still be writing, or while anything depends on it. Its old request ids are void, so a repeated `commission_open` does not bring it back. Unfinished requests that do not say which commission they were for become void too: the preview counts them, and one that was another commission's is made again under a new id. Its number is then like one never used.

**Roles the server enforces.** Specialists review; the lead settles what a revision is to hold. What is the Owner's alone needs an Owner connection, issued on the server. Within a commission, participant ids are labels the caller states, so these rules catch mistakes, not impersonation; only a review from another commission is independent by construction.

### Workspaces and checks

**Workspaces.** A workspace is a checkout of a branch (default `lab/<name>`, started from `main`) pinned to one build of one Cascade release: by default the active release's ordinary build. Creation takes seconds. The compiled foundation is shared read-only, and each workspace writes into its own copy-on-write layer, so Lake builds stay incremental and persist across conversations. Names are 1–31 lowercase letters, digits or hyphens, beginning with a letter or digit. A workspace keeps its pin until someone creates another on another build. Retiring moves files aside; nothing is deleted.

**What a check means.** `lean_check` is fresh elaboration of exactly the listed modules and their local imports, with the admission audit (no `sorryAx`). The foundation and Mathlib are a cached build of the pinned release and are not re-checked by it. Independent verification stays in [GitHub Actions](../.github/workflows).

**Waiting for a check.** `lean_check` accepts every check with a `check_id` and never refuses one because the server is busy. Each call waits up to 40 s for the result. A reply whose `state` is `queued` or `running` asks you to call again with the same workspace, files, `connected` setting and that `check_id`; repeating never starts a second check. `position` is the number of jobs ahead right now, not a time estimate. A call without `check_id` after you edit a listed file starts a fresh check and drops the pending one. REST answers the same way; `cascade-lab check` asks until the check is complete. `poll=false` waits in one call: a client that disconnects from it loses the result while the check runs on, and asking again starts another.

**Following any long run.** `lean_verify`, `lean_snippet`, `lab`, `experiment_with_histories`, `python_script` and `lake` take the same optional `check_id` over MCP. Over REST they answer in one call, as before, unless given `poll=true`. The mechanism is the gateway's `checks.py`:

- **One run for one request.** A call that timed out is repeated as it was, with its `check_id` if you have it. It joins the run, waiting, running or finished, until an outcome has been sent to a client that was still connected. After that the `check_id` still reads the outcome, and a call without it is a new run. An outcome lost further along, between the gateway's proxy and you, can't be told from one received: use the `check_id`.
- **Which request.** The connection (not its name), commission, participant, this use of the workspace, build, arguments, time limit and the content of the files named: the script, or the Lean files. Another participant's identical call is another run.
- **Files that change.** If a named file changes while the run waits, the run does not start and says so. Other Lean, Python and TOML files, and files named in the arguments, are read as they are when it starts, and `changed_while_queued` and `changed_while_running` list what changed. For `python_script`, `lab` and `lake` that may be the run's own output, so it never starts or stops anything. Data files read without being named in the arguments are not watched.
- **Stopping.** A client that goes away stops nothing. `job_cancel(job)` does, also for a job that still waits.
- **How long.** An outcome is kept an hour, or 15 minutes after it was last read. A restarted gateway knows no `check_id`: it then answers that nothing is kept and starts nothing, but it cannot say how the run ended, so look at what it wrote. `RECEIPTS/verify` files are evidence about the mathematics, and are not these.

**Compiled evidence from a workspace.** `inspect_experimental(workspace, source, path, name)` gives the type, axioms and hashes of freshly compiled research files. Repeat the same call while its state is `running`.

**Beam.** Each workspace gets one warm, sandboxed `lean-beam-mcp` whose Lake root is the workspace's foundation project. Research files appear under `W/` (the checkout), so `lean_sync` takes `{"path": "W/CascadeMemory/…/File.lean"}`. Files importing released modules (`Cascade.*`, Mathlib) work directly. Imports between research files are elaborated by `lean_check` (see *Limits*).

**Python sandbox (`python_script`).** Scripts run the server's system Python (3.12, Ubuntu 24.04) in the job sandbox, with no network. Besides the standard library they can import **numpy, sympy, networkx, hypothesis and z3** (Ubuntu packages, installed by deploy step 20; hypothesis for property tests with shrinking, z3 for finite constraint witnesses; pass `settings(database=None)` to hypothesis so it writes no `.hypothesis/` directory into the workspace; versions <!-- sandbox-libs -->numpy 1.26.4, sympy 1.12, networkx 2.8.8 (as e2e reported on 5 Dec 2026)<!-- /sandbox-libs -->; e2e checks the imports). This is for exploratory work only (Owner): CascadeLab instruments stay standard-library and exact wherever an exact claim depends on it, so a library being here doesn't make it allowed in the Lab. Anything heavier (GAP, SageMath) isn't installed.

**Publishing.** Nothing leaves the server until `workspace_publish`. It commits the workspace and pushes its branch, refuses `main`, and refuses anything that looks like case-bank material. The commit message is made from the change: the declarations and files it adds, removes and changes. Publishing adopts nothing. The lead publishes any workspace of its commission; a specialist publishes the workspace it created under the same commission, to that workspace's own `lab/*` branch, and nothing else.

**Resuming.** Use `workspace_list` to find the workspace and `workspace_status(workspace)` to read its requested base, original checkout commit, current HEAD, build and uncommitted-change flag. `last_known_upstream` comes from a cached remote-tracking ref and may be stale. A publish with `push.pushed=true` confirms that GitHub accepted the commit. If the push failed, call `workspace_publish` with `push=true` and the same commission binding to retry. `workspace_sync` fetches the branch and only fast-forwards a clean checkout.

### Case bank

The bank is a living collection, independent of Cascade versions ([ledger guide](../ledger/README.md#the-living-bank)). Cases are not secrets.

- **Reading.** `bank_find` and `bank_open` read from the reference shelf, which holds only families in no open draw and not reserved. A reading excludes the family from evaluation draws by that participant under that commission, and nowhere else.
- **Casebooks** are collections gathered by intellectual concern over the one population and exposure ledger. `bank_catalogue` describes each one; reading it records nothing. `bank_find(casebook=ID)` with no topic reads a few cases at random, one per family (`read=true` returns their text). `bank_casebook` defines casebooks and assigns families; revising one needs `expected_revision`. `bank_survey` fixes an order of families so that curators can share out a systematic reading.
- **Drawing.** `bank_draw` returns only the reader packet (original narratives and neutral questions) and provenance (label, ledger head, unresolved history). Keep the returned `request_id`: repeating a call with it never draws again. `casebook=ID` draws from one casebook, and `setting="residential"` or `"other"` from one setting. Small fields are pooled, and `provenance.pooling` records how. Labels never say "fresh" or "unseen"; a missing record is not evidence that a case is unseen.
- **Blind examination.** `bank_seal` gives the bank a claim and returns only a `seal_id`. `bank_draw(seal_id=…)` ties a draw to it, `bank_answers` registers the immutable blind answers, and `bank_unseal` releases the claim: it is refused until every draw tied to the seal has answers. `bank_amend` appends a dated correction. `inspect_sampling_provenance` shows the order as `sealed_order`.
- **Claims that follow the Lean.** `claim_record` (on `bank_draw`, `bank_add`, `bank_seal`) is a Lean declaration, kept at its present statement digest. A family used for a claim is left out of later draws for the same mathematics after a rename, move or merge and in any commission. Where a match is not settled, it is left out too. Given to `bank_seal`, the claim's identity is as private as the claim. Cases that share a source carry one `shares_with` label, and a draw then reports `independent_sources`.
- **Adding.** `bank_add` with no arguments gives the authoring brief. `developed_for` names the declarations (or the claim record) a case was written for while developing a claim: its family is then excluded from draws naming any of them and from draws by its author in that commission. `split_of` moves a variant into a family of its own that carries all of the original family's exposure.
- **Applications.** `bank_apply` records that declarations were applied to a case (premises, evidence, what is outstanding, or `built-from`), and `bank_applications` reads them under the shelf's rules and records the reading.

<a id="conclusions-about-the-world"></a>

**Conclusions about the world.** `bank_apply(…, concludes=true, evidence=[draw ids])` records one: the first declaration named is taken to hold of the case, at the hypotheses listed with it. No store holds a verdict. Each time an application is shown, the gateway computes `conclusion_standing` from three sources: the bank's ledger (each draw completed or a concluded sealed examination, under the applying commission or one it continues, holding no case of the applied family), the commission store (a review naming the application, from a commission neither in that line nor continuing it, standing at the present digests, with none that fails) and the served corpus (the cited declarations unchanged). It is `provisional`, with `missing` saying why, until all hold, then `concluded`. Where the reviews cannot be read, none is counted.

### CascadeLibrary

The publications Cascade reads: a record of each, and for some the text. `library_guide` gives a record's fields, and says how a publication is cited in Lean and compared with a declaration (`review_declaration`). Holding a text is separate from delivering it. Texts enter only on the server, and who may receive passages and snippets is an Owner-only setting for each source, enforced by `library_read` and `library_search`. New sources default to owner-only passages and no snippets. `library_search` ranks what has any of the words, the rarest counting most.

### Release workspaces and probes

**Release workspaces.** Work on Cascade's own sources (proof repairs, a port to a new toolchain) uses `release_workspace_create(workspace, branch)`, which checks out [Cascade](https://github.com/WillWhittakerDHP/Cascade) on a `candidate/<name>` or `port/<name>` branch. `file_read`, `file_write`, `lake`, `beam` and `lean_snippet` work on it as usual. Its toolchain is the checkout's `lean-toolchain`, and Mathlib comes from the server's shelf at the manifest's exact revisions, offline: a pin the server can't serve is refused with the fix. `release_check` builds the default targets, which include Cascade's `Audit`, and writes `RELEASE_CHECK.json` (head, Lean tree digest, toolchain, Mathlib, failed modules, the Audit's report, axioms). `release_publish` commits and pushes the branch to Cascade; `main` and tags are never written. The pushed branch is what gets reviewed, and adoption stays the Owner's.

**Probes.** `release_workspace_create(workspace, "probe/<name>", base, probe=true)` makes the same checkout on a local `probe/*` branch, starting at the adopted release's tag or at the `base` you give. An investigator with `lean` replaces a declaration in Cascade itself, then runs `release_check` to verify what `lab dir compare` predicted. The receipt carries the build, Cascade's `Audit`, its import rules, a `sorry` count, and every declaration's axioms compared with the adopted build's. `build_ok` is the build alone. `rules` gives each check as passed, failed or unchecked. `ok` is true only when the build succeeded and every rule passed. A probe is never published. Release builds run one at a time by default, and a call made while the slot is busy returns at once, naming the running build. A probe unused for 14 days is retired, and every receipt is kept on the server.

## Releases and builds

`VERSIONS.json` → `cascade.active_release` is the single pointer to adopted mathematics; [`scripts/cascade_versions.py`](../scripts/cascade_versions.py) resolves it everywhere. Mathematical source lives in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade). A *build* is one toolchain/Mathlib environment for a release. Builds never edit `.lean` files, and each records the tree digest that proves it. A failed build cannot be selected. Experimental mathematics can be compiled and compared freely and is never adopted by being built.

## Limits

- **Active release:** <!-- pointer:active_release -->1.0.1<!-- /pointer -->, ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->`.
- **Beam and research-local imports:** Beam's Lake root is the foundation project, so a research file whose imports are other research files may not elaborate in Beam. `lean_check` handles those. Files importing only released modules, Mathlib or `W/…` paths work in Beam.
- **Declaration directory:** the server index covers each verified build: Cascade and all of Mathlib, by name, module and kind. Check `lab_status.structural_index` for actual coverage and failures.
- **Admission audit cost:** the audit scans every constant in the environment, so modules importing all of Mathlib spend most of a check there (~3 min).
- **Remote clients:** connections from Claude Code cloud sessions need `api.cascadelab.dev` in that environment's network allowlist and the two environment variables.
- **Living bank and branches:** cases are added on the authoritative server bank. A portable branch that adds cases cannot be reconciled, because its added narratives exist only on the branch.

Engineers start at [ENGINEERING.md](../ENGINEERING.md).
