# Design pressure: working notes

Working notes for Will from the lead engineer, started 4 December 2026 (UTC), at handover. They aren't a report: add to them, strike them out, argue with them. Each note gives what was observed, who it affects, why it matters, how severe it is, and a remedy where there is one.

**Legend.**
- **[V]** verified, with the call or file that shows it. **[S]** suspected, not yet confirmed.
- **[W]** needs Will's decision.
- Severity: **BLOCKS** (blocks work or is a live risk), **TIME** (costs time or invites mistakes), **POLISH**.

The aim throughout: for every activity that matters, one clear way in.

---

## For Will: the five that matter most

1. ~~The research memory pushes to a public repository, with a key that can rewrite the releases (O-1).~~ Resolved: the memory has its own private repository and key. The release repository is public by the Owner's decision; only secrets and protected material must stay out of it.
2. **Nobody can tell who did what.** Every Claude.ai connection is the same principal, the gateway keeps no per-tool audit, and participant and author names are self-declared and can be edited later (L-5, S-1, W-1). BLOCKS for review and for the resolution rule, [V].
3. **The firm rule lives outside the lab.** The memory can mark a question `settled` without draws or review. Commissions, reviews, handoffs and acceptance exist only in GitHub and chat. Nothing links a claim to its bank batches, its review and its Lean (L-1, L-2, L-3). BLOCKS for Phase A at scale, [V], [W].
4. **A cold agent can't orient from the MCP alone.** There's no tool for "what is current, what's allowed, where do I start". The firm rule and commissions aren't readable through the connector except by checking out a workspace. Client-side tool descriptions go stale silently (C-1, C-2, C-3). TIME, [V].
5. **Protection of bank material rests on three byte markers.** `workspace_publish` checks for them, the memory checks nothing, and neither catches pasted narrative text (S-3). BLOCKS as a latent leak, [V].

### Status, 4 December 2026 (evening)

- **Resolved:**
  - O-1: the memory moved to its own private repository, `Cascade-Research-Memory`, and its key is only there; `Cascade` has no deploy keys.
  - O-2: the deploy guard is live and has refereed three agents' deploys.
  - O-3: e2e skips the real bank.
  - S-3: the case-text check ran at every exit (#77), and was then withdrawn by the Owner's ruling that case text is not protected (4 December).
  - W-4, in part: CascadeLab 1.1.1 is live, and every tool follows `active_release`.
  - `bank_close` works; batch `b3a01-bankertest-002` is closed (`withdrawn`).
- **Designed, awaiting the Owner (#79):** L-1, L-2, L-5, S-1, S-4 and W-1, via commission records, commission-bound connections, the audit log and the resolution gate.

---

## Lead investigator: a Book III Phase A commission, start to finish

**L-1. The commission isn't an object in the lab.** [V] TIME
- **Observed:** `bank_draw(commission=…)` takes a free-text string. Workspaces have a free-text `purpose`, often empty (`critic-open-attr`, `formal-adjacency` and `formal-placed-exists` all have `purpose: ""`). Memory records have `origin`. Nothing ties these together.
- **Affects:** the investigator, the reviewers, Will.
- **Why it matters:** "show me everything done under B3-A13" means searching GitHub, the ledger, the memory and the workspace list separately.
- **Remedy:** a `commission` registry in the gateway (`commission_open`, `commission_status`), with every workspace, draw, record and publish tagged by commission ID, and a `commission_view` that shows them together.

**L-2. Acceptance and review have no tool.** [V] BLOCKS, [W]
- **Observed:** the rule ([GUIDANCE/README.md](../GUIDANCE/README.md#conclusions-and-resolution)) needs both independent draws and independent review. The lab has draws, but review is a PR comment or a chat. `research_settle` sets `state: settled` by naming *any* existing record (`cascade_research_service.py`, `settle`).
- **Affects:** the investigator, critics, Will.
- **Why it matters:** "settled" in the memory reads as "resolved" to the next agent, which breaks the firm rule from inside the lab.
- **Remedy:** either settlement requires (a) a closed bank batch whose `claim` matches and (b) a review record by a different principal, or the state is renamed so it can't be mistaken for acceptance. Add `review_request` and `review_record` (or treat a memory `objection` or `finding` with `answers` as the review, and require it).

**L-3. The register and the memory are two sources of truth.** [V] TIME, [W]
- **Observed:** CascadeServer/README says the `research/book-iii` register "stays authoritative until the Owner retires it". The memory is live with 264+ records, and a migration session is writing to it now (`c479451`, `research-memory` head moving at 01:52 UTC).
- **Why it matters:** agents won't know which one to update, and both will drift.
- **Remedy:** decide the cut-over date. Until then, have `research_status` say plainly "secondary to the register on research/book-iii", or have the register say it is frozen.

**L-4. No way to get from a finding to its evidence in one call.** [V] TIME
- **Observed:** a record carries `lean` declarations (checked only against the index, "non-binding") and free-text sources. A bank batch has `claim` and `purpose`. A workspace has a branch. Nothing joins them.
- **Remedy:** a `research_get` option or an `evidence_view(record)` that resolves the record's Lean (with a `lean_check` status), the batches whose claim cites it, the workspace or branch, and the reviews.

**L-5. Draws by role don't establish independence of people.** [V] BLOCKS for the resolution rule
- **Observed:** `participant_id` is a free string ("Participant names are declarations, not authentication": [ledger/README.md](../ledger/README.md)). All Claude.ai sessions authenticate as `oauth:Claude` (`cascade-admin connections`; `workspace_list` `created_by`).
- **Why it matters:** "independent review" and "independent draws by a different participant" can't be shown from the server's records.
- **Remedy:** see S-1. Per-agent identities that the gateway asserts, and the bank records the authenticated principal beside the declared participant.

**L-6. There's no "my open batches" view, and batches aren't closed.** [V] TIME
- **Observed:** `bank_status` lists all batches. The banker's test batch `b3a01-bankertest-002` is still `opened` after the `bank_close` fix went live (bank head `2a6123fc…`, 10 events).
- **Remedy:** `bank_status(participant=…, commission=…)` filters. `lab_status` could warn about open batches older than N days.

**L-7. Leaving the MCP is routine.** [V] TIME
- **Observed:** the investigator leaves the MCP to read the commission (GitHub), the guidance (GitHub), the register (GitHub), to open PRs (GitHub; the gateway publishes branches but opens no PR), to ask for review (chat), and to hand off (a Markdown file).
- **Remedy:** read-only `guide_read` and `commission_read` tools over the repository at `main` and `research/book-iii`, plus a `workspace_publish(open_pr=true)` option.

## Specialist agents (banker, critic, formalizer) under one investigator

**S-1. One identity for every Claude.ai agent.** [V] BLOCKS
- **Observed:** OAuth principals are named after the client (`oauth:Claude`, `oauth:ChatGPT`). Three live Claude connections share the name. `workspace_list` shows `created_by: oauth:Claude` for workspaces made by four different specialists within 30 seconds (22:38–22:39 UTC).
- **Affects:** everyone downstream of "who did this".
- **Remedy:** let the connect-code step name the connection (`cascade-admin connect-code --as critic-b3a13`), or accept an `X-Cascade-Agent` label that the gateway records but doesn't trust for authorization. Either way, log it.

**S-2. Workspaces have no owner and no access control.** [V] TIME
- **Observed:** any token with `lean` can write to or retire any workspace (`core.py`, `retire_ws`: no ownership check). That's good for sharing, but a critic can retire the formalizer's workspace by mistake. Retired names are burned forever: `ws_create` reports "workspace e2e-a already exists" after retirement.
- **Remedy:** record an owner and allow writes by the owner plus named collaborators (or by commission). Allow an un-retire. Tell the caller in the error that the name is retired.

**S-3. The protected-material guard is weak and inconsistent.** [V] ~~BLOCKS (latent)~~ withdrawn
- **Observed:** `PROTECTED_MARKERS` (`core.py`) are three byte strings checked only at `workspace_publish`. The memory's `/create` and `/maintain` check nothing before pushing. A narrative pasted into a `.lean` comment or a record body passes both.
- **Today:** a count-only scan of all 276 record files found zero shared 8-word runs with the bank's 5,960 narrative strings, and no family IDs.
- **Remedy:** the bank service exposes `contains_protected(text) → bool` (shingle match inside the bank's namespace, never returning text). Publish, the memory, and any future Library ingest call it.
- **Withdrawn 2026-12-04:** the Owner ruled that case text is not protected ("nothing about telling a human about a thought is radioactive"). The check and `/contains_protected` are removed; the byte markers for the bank's own data files stay at `workspace_publish`.

**S-4. No agent-to-agent channel.** [V] TIME
- **Observed:** handing a draw to a critic, asking the formalizer to formalize a record, or returning a review all go through chat, files or the investigator's context.
- **Remedy:** a minimal `task` object (`task_create(for, commission, about=record|batch|workspace)`, `task_list(for=me)`, `task_done(result=record)`). It's small, but it gives the "who asked whom" trail.

**S-5. Holdouts aren't reservable.** [S] TIME
- **Observed:** exclusion is global and per family (1.1.0). The 1.2.0 commission's per-participant, per-commission exclusion conflicts with that (handover §3). I haven't seen a way to reserve families for a later blind reader without drawing them now.
- **Remedy:** that's Will's 1.2.0 design question. Note it there, not here.

**S-6. The roles and kinds `bank_draw` accepts aren't in the tool schema.** [V] TIME
- **Observed:** `role` must be one of `lead, investigator, subagent, critic, reviewer, reader, coordinator, other` (`workflow.py` `ROLES`), and `kind` one of `evaluation, discovery`. The MCP schema says only `string`, with defaults. This is the same class of problem as the undocumented field rules that cost a day.
- **Remedy:** `Literal[...]` types in `app.py`, so the schema enumerates them.

## A new agent arriving cold

**C-1. No orientation tool.** [V] TIME
- **Observed:** the server instructions say "Start with lab_status". That returns builds, disk and scopes, but nothing about what's current (the active commissions, where the register is, the firm rule, what not to do).
- **Remedy:** a `start_here` tool (or fold it into `lab_status`) that returns the active release, the current commissions with links, the firm rule in two sentences, the standing limits (never test-draw genuine families), and pointers to `research_on`.

**C-2. Client tool descriptions go stale silently.** [V] TIME
- **Observed:** this session's connector shows the *old* `bank_draw` description, without the field rules that #65 added. Live is `81b4e5f`, which has them. MCP clients cache `tools/list`, and nothing tells an agent its copy is old.
- **Remedy:** put a `tools_version` (the deployed commit) in `lab_status`, and add the field rules to error messages as well as descriptions (#65 already does the latter).

**C-3. Guidance is readable only through a workspace checkout.** [V] TIME
- **Observed:** `source_read` reads the Cascade release archives, not this repository. An MCP-only agent (ChatGPT) can read `GUIDANCE/` only by creating a workspace (default base `research/book-iii`) and using `file_read`.
- **Remedy:** see L-7, `guide_read`.

**C-4. Errors are now visible; check the rest of the tools.** [V] POLISH
- **Observed:** #65 fixed the hidden-error problem for `GatewayError`. Not checked: exceptions from Beam or the Lab job runner that aren't `GatewayError`.
- **Remedy:** an e2e step that triggers one known failure per tool group and asserts the text arrives.

**C-5. A workspace can't take new commits from its base.** [V] TIME
- **Observed:** `workspace_sync` only fast-forwards the workspace's own `lab/<ws>` branch. A fix pushed to the base branch reaches the workspace only if someone pushes it to `lab/<ws>` with Git (done by hand for `eng-lab-111`).
- **Remedy:** `workspace_sync(from_base=true)`, which merges the base when the workspace has no unpublished changes.

**C-6. Tool descriptions stale in clients: seen again.** [V] TIME
- **Observed:** after #76 added `note` to `bank_close`, this session's connector still offered the old signature. The batch had to be closed through REST.
- **Remedy:** C-2's `tools_version`, and a line in `lab_status` telling agents to reconnect when it changes.

**C-7. A connection doesn't gain a new permission when one is added.** [V] TIME
- **Observed:** a claude.ai session saw no `research_*` tools (engineering to-dos, item 5). `cascade-admin connections` shows Claude connections approved before `memory` existed, carrying `inspect, source, experiment, lean, bank` only. OAuth grants are fixed at approval.
- **Remedy:** reconnect that connector, which is the fix today. Longer term, `lab_status` could list permissions that exist but aren't granted to the caller.

**C-8. Specialists have no server tools outside Claude Code's `cascade-lab` registration.** [V] BLOCKS
- **Observed:** `.claude/agents/cascade-*.md` allow only `mcp__cascade-lab__*` tools, which `.mcp.json` provides when `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN` are set. In this cloud session neither is set, and the claude.ai connector registers as `Cascade_Lab`.
- **Affects:** a specialist dispatched here runs with no bank, Lean, memory or library tools.
- **Remedy:** set the two variables in every cloud environment that leads use; `session-check.sh` should fail loudly when they're missing.
- **Resolved (2026-12-04):** the server has one name, `Cascade_Lab`, in the agents' tool lists, `.mcp.json` and the claude.ai connector, so specialists get their tools either way.

## Continuity across sessions

**K-1. A workspace remembers files, not intent.** [V] TIME
- **Observed:** `purpose` is optional and often empty. There's no notes field and no link to a commission.
- **Remedy:** make `purpose` required, and add `workspace_note`.

**K-2. Memory records outlive the reasons for them.** [S] POLISH
- **Observed:** `version_flag` handles release changes well. Nothing handles "the commission that motivated this closed". Probably fine once L-1 exists.

**K-3. The ledger history gaps are permanent and stated.** [V] info
- **Observed:** D1/D2, D3 and the Mac freeze are listed in `bank_status.unresolved`, and every label stays `exploratory`. That's correct and well surfaced. No change needed.

## Will, as Owner

**W-1. "What did agents do today?" has no answer.** [V] BLOCKS for oversight
- **Observed:** the gateway logs `POST /mcp 200` with an IP (`journalctl -u cascade-gateway`): no principal, no tool, no arguments.
- **Remedy:** an append-only audit log (time, principal, agent label, tool, workspace, commission, request_id, outcome; never arguments that might be protected), and `cascade-admin audit [--since] [--principal]`. Later, an Owner-only `audit` tool.

**W-2. Approvals and adoption are Git steps.** [V] TIME, [W]
- **Observed:** adopting CascadeLab 1.1.0 (live in the bank service, "Owner adoption pending" in `CHANGES.md`), moving `active_release`, and granting a new scope all happen through commits, PRs and SSH.
- **Remedy:** an approvals queue: `pending` items (adoptions, scope grants, release moves), each with its evidence, and a one-line `cascade-admin approve ID`. It doesn't need to be on MCP.

**W-3. Connections can't be told apart, and revocation is coarse.** [V] TIME
- **Observed:** `cascade-admin connections` shows three Claude entries with identical names. A leaked static token (`tefd86aac`, pasted in chat) is still active.
- **Remedy:** S-1, plus `token revoke` showing last use, so you can tell whether a token is still needed before revoking it.

**W-4. Live code isn't what's been adopted.** [V] TIME, [W]
- **Observed:** the bank service runs CascadeLab 1.1.0, but `VERSIONS.json` `lab.status` says 1.1.0 is "delivered … for Owner adoption".
- **Remedy:** record the adoption (with the 104/105 selftest exception), or note in `VERSIONS.json` that the server runs a candidate.

## Operations

**O-1. ~~The research memory target was public, and its key could write to the releases.~~** Resolved 4 December. The memory is in `Cascade-Research-Memory` (private) and its key works only there. Both public repositories are public **on purpose** (Owner's decision): don't flag their visibility; keep protected material and secrets out of them.
- **Observed:** `gh api repos/WillWhittakerDHP/Cascade` returns `visibility: public`, and an anonymous request for `/branches/research-memory` returns 200. The deploy key `CascadeResearch` has `read_only=false`. `main` reports "Branch not protected", and there are no rulesets. All the docs call the repository private.
- **Remedy:** see PR #70 for both options.

**O-2. Deploy collisions.** Fixed in #66.
- **Observed:** `apply.sh` refuses concurrent deploys, unmerged commits (without `--unmerged REASON`) and commits that don't contain the live one (without `--rollback REASON`), and logs every attempt to `/var/log/cascade/deploy.log`.
- **Caveat:** it takes effect at the first deploy from `main`, because until then the old `apply.sh` is checked out on the server.

**O-3. The e2e `bank` step would have drawn genuine families.** Fixed in #68. [V]
- **Observed:** it drew 9 families from whatever bank was live and restarted the bank. It now skips itself unless the ledger kind is `synthetic`.
- **Gap:** there's still no way to test bank operations safely. A synthetic bank instance (a second socket and ledger) would let e2e exercise draws, close and add.

**O-4. Backups: memory included, but never restore-tested.** [V] TIME
- **Observed:** the 6-hourly timer and the logged `research memory fa7efa411206` both work. `cascade-backup verify` restores only the bank.
- **Remedy:** have `verify` also clone the bundle and run the memory's validator.

**O-5. The Mac is the only admin route.** [V] TIME, [W]
- **Observed:** SSH from the Mac via Desktop Commander. If the Mac is asleep, nothing administrative is possible, including revoking a token.
- **Remedy:** a second admin key held somewhere else (for example a hardware key, or an emergency key with a different holder), and an Owner-only `token_revoke` over the connector as a break-glass.

**O-6. No monitoring or alerting.** [V] TIME
- **Observed:** nothing tells anyone if the gateway, bank or memory stops, disk fills, a backup fails, or the memory stops pushing. Today: 270 GB free, load 0.3.
- **Remedy:** a timer that runs `cascade-admin health --check` and pushes failures somewhere you'll see them (email, or an ntfy topic). That's a paid change only if a hosted service is used.

**O-7. CascadeLibrary is further along than "planned only".** [V] info
- **Observed:** PR #64 (`infra/cascade-library`) implements the registry service, gateway tools and a `library` permission. It isn't deployed, and it needs the same review as #70 (separate identity, protected-text handling, backup).

**O-8. Branch sprawl.** [V] POLISH
- **Observed:** about 90 remote branches and 20 open PRs, many of them finished commission work. It's hard to see what's live.
- **Remedy:** archive finished commission branches as tags.

## Lessons at cascadelab.dev

**LS-1. The lesson's six case originals are public elsewhere, and the bank didn't know.** [V] ~~BLOCKS~~ resolved
- **Observed:** the claude.ai artifact "Cascade Books I–II: an interactive lesson" is public and inlines the originals of CP03-C2-001, CP03-C2-009, CP04-D1-012, CP03-C1-018, CP10-R1-004 and CP03-C5-018. `bank_exposure` shows all six `drawable: true` with no global or evaluation exposure; the lesson's draws (LESSON-BI-II-D1/D2) are not recorded. The invite gate on cascadelab.dev keeps them off that site, not out of public view.
- **Affects:** any evaluation draw that lands on these families.
- **Remedy:** record a global outside use for the six (a bank write, the Owner's call), or unpublish the artifact.
- **Resolved 2026-12-04:** at the Owner's instruction, outside use recorded for all six (`bank_note`, commission `LESSONS-BOOKS-I-II`, seq 19–24); `bank_exposure` now shows each with global exposure.
- **But the remedy over-excludes.** [W] An outside use is global exclusion by rule (`living.py`: "outside uses, authoring: excluded for everyone"), so the six families can no longer be drawn by anyone, for anything. The Owner calls that a flaw: telling a reader about a case doesn't make it unusable. The ledger is append-only and has no retraction, so undoing it means changing what an outside use excludes (a CascadeLab change). The same rule makes every authoring and every 1.1.0 opening global. **Owner's ruling 2026-12-04: an outside use excludes nothing** (CascadeLab 1.2.1, PR #113), which releases the six from the next draw after deploy; authoring and 1.1.0 openings are unchanged.

**LS-2. The lesson teaches Version N; the active release is 1.0.0 (N-r2).** [V] TIME
- **Observed:** the page says so in its header. Whether the repair touches anything the stations say is for the teacher's first run, not for the build check.

**LS-3. The station text is JavaScript, not data.** [V] POLISH
- **Observed:** content (`content/slides_*.js`) is `S({...})` calls with HTML in template strings and helper calls (`claim`, `P`, `proof`). It is separate from the engine, but a revision still edits JS.
- **Remedy:** convert to Markdown-with-directives when the teacher first finds the JS getting in its way, not before.

**LS-4. "Where?" points at block text, not authored anchors.** [V] POLISH
- **Observed:** a choice's ID is a hash of the block's text. Revising a paragraph gives it a new ID, which is the intended meaning: an answer about the old wording should not be credited to the new. Excerpts begin with a chip label ("Book proves …").

**LS-5. `lessons` is not yet grantable through OAuth.** [V] TIME
- **Observed:** until it is added to `GRANTABLE`, `lesson_invite` and `lesson_feedback` work for admin tokens and the CLI, not through a Claude.ai connection.
- **Remedy:** one-line change after the launch check passes.

**LS-6. Every lesson file passes through the gateway.** [V] info
- **Observed:** `forward_auth` asks the gateway, which asks cascade-lessons, on each request. That's one SQLite lookup per file, and the site has three files. If the gateway is down, invited readers see "unavailable for a moment" (503) rather than the lesson.

**LS-7. The checked build has no model-against-fixture comparison.** [V] TIME, [W]
- **Observed:** the lesson's core says it is "shared by the page and the Node tests", and the page claims 139 assertions, but those tests never left the session that built the lesson (not in the artifact, the Downloads folder or any searchable chat; that chat was probably in a Project). The Book I-only lesson's `checks.js` (chat "Book I teaching materials", 28 November) compares *its* models with Lean fixture outcomes and is the pattern to follow.
- **What the check does instead:** declarations, sections, and a headless run of every station (941 interactions). That catches stale citations and broken machinery, not a model whose answer has drifted from the mathematics.
- **Remedy:** pair each model with the fixture or theorem it reproduces and state the outcome; careful transcription, not research. Its own small commission.

**LS-8. Book II changed between Version N and N-r2; no citation did.** [V] info
- **Observed:** Book I is byte-identical (`d36e3e5c…`); Book II is not (`670edf8d…` → `cceb9088…`), but every Book II heading is unchanged, so the changes are inside sections. The checker reports "Book II changed since the version this lesson teaches" and cannot say more. Whether a station's claim is affected is the teacher's first job.

## Second handover (4 December, from 05:37 UTC): building #79 steps 3–5

**P-1. The approved design isn't on `main`.** [V] TIME
- **Observed:** `DESIGN_COMMISSIONS.md` exists only on PR #79's branch. The handoff, README and every step PR link to it.
- **Remedy:** merge #79 (Owner).

**P-2. Commission binding halts research until a commission is open in the lab.** [V] BLOCKS once #104 deploys, [W]
- **Observed:** at 05:40 UTC the only registered commissions were B9-A98 and B9-A99, the compaction tests, both closed. The LIB-P01 draw at 05:10 UTC was recorded under the free-text commission `LIB-P01`. Since then, #101 (05:42 UTC) gives library commissions book numbers: the pilot is **B3-A15**. It still has to be opened in the lab with `commission_open` before it can write under #104. e2e and the 1.2.0 tests used `CL-SERVER-E2E`.
- **Remedy:** leads `commission_open` before any write. For engineering work, e2e uses `B0-A99` (book 0). Is book 0 the convention for engineering commissions? (Will)

**P-3. Phase skills aren't in this repository.** [S] TIME
- **Observed:** the lead's procedure lives in the `phase-a-investigator` and `phase-b-synthesizer` skills, outside the repo. I can't check that their tool calls match the new signatures (`commission`/`participant_id` on writes; `scope`/`evidence` on settle; `research_review`).
- **Remedy:** the Owner updates them with #104/#107. The PRs say what changes.

**P-4. Gating obligations.** [V] [W]
- **Observed:** #107 gates every `settled`. Some obligations are engineering items no draw can test (`2026-12-01-n-f1-pycache-manifest`).
- **Remedy:** exempt obligations, or discharge them with `withdrawn` plus a decision (Will).

**P-5. Identity inside a commission is still declared.** [V] info (design §1, unchanged)
- The binding checks that a participant id was *issued*, not who is using it. A lead could still write as `critic-1`.
- Independence is enforced only across commissions: role rules and the gate count a review from another commission and never trust the label.
- Library records made before binding carry no commission, so their authorship is compared by name only.

**P-6. Four stacked PRs.** [V] TIME
- #104 → #105 → #107 → #108. Each is based on the one before. Merge in order, retargeting each to `main` after its parent merges.
- I deploy each merged step with `apply.sh` (merged commits only) and run e2e.

**P-7. After the deploy, clients will show stale signatures.** [V] TIME (C-2, C-6 again)
- Every write tool's arguments change. Connected clients keep the old schema until they reconnect, so expect "missing argument" refusals from cached clients.
- `tools_version` in `lab_status` (C-2) would make that visible.

**P-8. Clients see a frozen catalog.** [V] TIME (C-2, C-6 resolved in part)
- **Observed:** the server lists 76 tools (06:40 UTC). ChatGPT's connector showed 61 in both reviews. ChatGPT freezes a custom connector's tool list until **Refresh** is pressed in its settings (OpenAI's developer-mode behaviour; there is no API to trigger it). Two ChatGPT OAuth connections are live: one granted `memory` and `library`, one not. The second lacks 28 tools' permissions even after a refresh.
- **Remedy (built):** `lab_status(my_tools)` compares the client's list with the server's and says what is missing and how to refresh; the deployed commit is reported.
- **Owner:** press Refresh on ChatGPT's Cascade connector after a deploy that adds tools, and disconnect the ChatGPT connection without `memory`/`library` (`cascade-admin connections`; `disconnect CLIENT_ID`) once the other is confirmed in use.

**P-9. Connection naming works in a claude.ai-connector session.** [V] info
- **Observed:** in this cloud session (claude.ai connector `Cascade_Lab`, no `CASCADE_LAB_URL`), the five specialist agent types load with `mcp__Cascade_Lab__*` tools, matching `.mcp.json`. A token-based Claude Code session registers the same name from `.mcp.json`. Not yet observed: a specialist run in a token-based session after the rename.

## Toolchains (third session, 4 December, from ~07:00 UTC)

**T-1. Registering a verified build can change the ordinary build without moving `active_release`.** [V] BLOCKS (latent), [W]
- **Observed:** `ordinary_build()` takes the first `verified` build in the release's `builds` list, and `1.0.0+lean4.36.0` is listed **first**. Setting a build listed ahead of 4.35.0 to `verified` makes it every new workspace's build at the next deploy.
- **Why it matters:** adopting a build is the Owner's decision; today a one-word status edit adopts by side effect.
- **Remedy:** an explicit `ordinary_build` per release (or `adopted: true` on one build), with `verified` meaning only "compiled here"; or keep order but have `cascade_versions.py` refuse a verified build listed ahead of the current one without an `adopted_by` receipt.
- **Taken (4 Dec):** each release names its `ordinary_build`; `cascade_versions.py` selects only that build, refuses it unless listed and verified, and `--check` (run by routine integration) refuses an adopted release without one or an unadopted release with one. Status no longer selects.

**T-2. No status for a registered build that has not been tried.** [V] TIME
- **Observed:** registry statuses in use are `verified` and `incompatible`, set by hand after the fact. The server's own verdict is `identity.json`. Nothing says what to put in `VERSIONS.json` before the first build, and nothing reconciles the two (a registry `verified` with a server `incompatible` only shows in `lab_status`).
- **Remedy:** a `candidate` status (built and reported, never selected), and a check in step 50 that fails loudly when registry and server disagree.

**T-3. CascadeLab and CascadeRuntime accept only Lean 4.35.0.** [V] TIME
- **Observed:** `CascadeLab/cascadelab/__init__.py` `LEAN_VERSION = "4.35.0"`; `env.py` refuses any other Lean; the runtime locks name 4.35.0. A `lab` job in a workspace on another build would find no acceptable Lean.
- **Why it matters:** a new build would give Lean checks but no CascadeLab until those pins follow the build.
- **Remedy:** have CascadeLab read the workspace's build identity (it already resolves its foundation from `active_release`, 1.1.1).

**T-4. The admission audit is Lean code and moves with the toolchain.** [V] TIME
- **Observed:** `research-lean.py` `admission_audit` uses `env.constants`, `getModuleIdxFor?`, `header.moduleNames` and `collectAxioms`. If one of those changes, every check fails (or, worse, the audit passes vacuously).
- **Remedy:** a build-time control: run the audit on a known `sorry` module and a known clean one under each toolchain, and record the result in `identity.json`.

**T-3 resolved (CascadeLab 1.2.2, #140).** The expected Lean follows the foundation in use (server build toolchain, else the foundation's runtime lock, else original N's pins).
**T-4 checked on 4.36 [V] (4 Dec, 17:26 UTC):** against the server-built 1.0.1 candidate, the research runner's four compiler controls pass, a clean module is admitted and a `sorry` module refused (`proposals/native-check/toolchain436_checks.sh`). A build-time control in `identity.json` is still open.
**R-1. A foundation on a new toolchain needs its own runtime bundle, and the old publishing job had been removed.** [V] BLOCKS (resolved)
- CI's research check and cloud sessions provision the active foundation from a CascadeRuntime bundle pinned by a lock; N-r2's job (b3c4b67) only rebuilt N-specific pieces. `scripts/publish-foundation.py` + `foundation-publish.yml` (push to `release/foundation/<ID>`) build everything from official sources on a hosted runner: fresh compile, `lake check`, pack, smoke, pin, receipt, immutable release. 1.0.1: 27 min, all steps exit 0.
- `scripts/foundation.py` checked every lock against one global Lean (4.35); each foundation now takes its Lean from its own lock (N and N-r2 resolve unchanged).
- **CascadeRuntime 1.1.1:** a bundle packed on a runner records uid 1001; extracted by root, git refused the packages ("dubious ownership"). Extraction now ignores archived owners; pack records owner 0. Verified: fetch 29 s + provision 30 s of 1.0.1 (minimal) from the release, CascadeLab `ready`, smoke 3/3 (+ the out-of-closure import, expected to fail in minimal).

**T-5. Toolchain pins are uneven.** [V] POLISH
- **Observed:** `lean4.36.0` records a release tarball digest and its bundled tools; `lean4.35.0` records only the Lean commit.

**T-6. A registered build is built on every host at the next deploy.** [V] info
- About 8 GB disk and 5–7 minutes per build, plus a 2.5-minute, 7 GB-peak declaration index if it verifies. Fine at this size; worth knowing before registering several.

## Native checking: lake check, --paranoid, lake comparator (4 December, ~07:10–07:40 UTC)

Tested in a scratch cloud container on the exact registered tarballs (4.35.0 `eb6cafb7`; 4.36.0 `611c117b`, digest = `VERSIONS.json`), no bwrap there, so with `--inadvisably-no-sandbox` on our own toy files. Nothing ran on the server.

**V-1. Both registered toolchains already ship it.** [V] info
- `bin/` of 4.35.0 and 4.36.0: `leanexport`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`; `lake check` and `lake comparator` exist in both (`lake help`). Release notes: added in 4.35.0 (2026-10-12). 4.37.0-rc1 adds `--json` (#16019) and checks axioms before kernels (#15762).
- **No toolchain move is needed to use them.**

**V-2. The 4.36 audit flag is `ctorIdx`, and it is not mathematics.** [V] [W]
- 4.35.0: `T.ctorIdx` is an ordinary definition. 4.36.0 (#15407): for every inductive with more than one constructor, `T.ctorIdx` is `implemented_by` a generated `unsafe T.ctorIdx._impl` (reads the runtime tag). Structures: no pair. Cascade's `#audit_compiler_substitutions` refuses any `implemented_by`/`unsafe`, so it fails.
- `set_option genCtorIdx false` removes both declarations on either toolchain (probe), which would change 1.0.0's declaration set; untested on Cascade.
- The question is what the substitution audit should trust, not anything in the mathematics: Owner's decision.

**V-3. `lake check` can take over the axiom audit; it cannot replace the substitution audit.** [V]
- On 4.36: a project with a multi-constructor inductive passes `lake check` and all five `--paranoid` kernels (the `_impl` is not in the export).
- Negative controls: `sorry` and a custom axiom → exit 1, both named. A deliberately false `@[implemented_by]` (kernel proves `honest n = n`; `#eval honest 5` = 6) → **exit 0**. Compiled-vs-kernel agreement is what `#audit_compiler_substitutions` guards (the `cascade` executable, `evaluate_expression`, native checks); keep it.

**V-4. Cost, and the server's sandbox.** [V]/[S] TIME
- Toy project (Init only, ~58.5k declarations): `lake check` 115 s, `--paranoid` 417 s in this container. Cascade imports Mathlib: [S] tens of minutes and much more memory; must be measured on the server before it is a gate.
- ~~[S] `lake check` runs its own `bwrap` … nested namespaces may not.~~ **Refuted [V] (4 Dec, 15:45 UTC):** a probe in a real workspace job (`eng-native-check`, `python_script`; `NoNewPrivs=1`, `CapEff=0`) started bwrap with a new user namespace, with `--unshare-all`, and with fresh `/proc` and `/dev`: all rc 0 (the host allows user namespaces through the `cascade-bwrap` AppArmor profile, and nesting works under it). Not yet run: a full `lake check` through `cascade-job run … lake check` (the `lake` tool refuses `check`; see V-8).

**V-5. Comparator config** (`lake help comparator`, 4.35.0): `challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms` required; `definition_names` (definition holes), `external_kernels` optional. Choosing what goes in a challenge is research/Owner work, not engineering.

**V-6. A `ctorIdx` exemption must compare with Lean's generator, not names.** [V] BLOCKS (for any 4.36+ move) [W]
- **Observed:** the reverted exemption passes five planted lookalikes in which `#eval` and the kernel disagree (lying `_impl`, lying kernel value, permuted indices, tampered tag read, a pair on a one-constructor type where Lean's source says a tag read is wrong).
- **Remedy (prototype, `proposals/ctoridx-audit/`):** rebuild the pair with `mkCtorIdx`'s construction and conditions and require equality; 6 lookalikes rejected, genuine pairs (7 shapes) and Lean's own generator pass. Fails closed if Lean changes the generator.

**V-7. Measured on the server: `lake check` and `--paranoid` on Cascade 1.0.0 (`1.0.0+lean4.35.0`).** [V] TIME
- Harness: `proposals/native-check/measure.sh` (overlay of the build's project, so the shared store is never written; own unit as `cascade-lean`, no network, Nice 10, MemoryMax 9G, CPUQuota 500%; outside the research slice).
- **Standard:** exit 0; "Lean default kernel accepts the solution"; axioms `propext, Quot.sound, Classical.choice` (the same three Audit.lean reports). **543 s** wall, largest single process 1.76 GiB, unit peak 5.3 GiB counting page cache. Wrote nothing to the project (upper layer 4 KB); the export lives in its own sandbox.
- **Paranoid** (15:43-16:00 UTC): Lean's paranoid kernel accepts; `lean4lean` accepts (234,468 declarations; slowest single theorems 20-30 s, `Form.Joint*`); then **`nanoda` was OOM-killed at the unit's 9 GiB cap** (`Result=oom-kill`; anonymous memory 9.5 GiB at the last sample). So `--paranoid` on Cascade needs more than 9 GiB: on this 11 GiB host only alone, with the cap raised and swap, or on a larger host. Not yet completed. (An earlier note here said it was still running at 16:42; that was a log that had stopped.)
- **Candidate 1.0.1-rc.2 (Cascade PR #2, `7ed9215`, Lean 4.36.0), 17:09-17:21 UTC** (`proposals/native-check/candidate.sh`: clone at the commit, Mathlib from the 4.36 shelf by overlay, offline): `lake build` 3852/3852 jobs, 292 s, Audit as on the Mac (31,691 constants on the three axioms; 264 ctorIdx declarations admitted); **`lake check` exit 0, "Lean default kernel accepts the solution", axioms `propext, Quot.sound, Classical.choice`, 407 s**, largest process 4.3 GiB, unit peak 6.7 GiB with page cache. The export is the server's own, made from the commit; the Mac's export was not used.
- **Per-kernel check, first complete results (5 Dec, 01:16–01:48 UTC; #167, runs 47460290630 and 47460291203).** `lake check --paranoid` runs its kernels in one sequence and nanoda died before con-leche and con-ron, so the per-kernel check exports once and runs each kernel alone on that export, on its own runner. **Every kernel that ran accepts both refs**; nanoda skipped (one fewer independent check, not a failure). Axioms (Lake's audit): `propext, Quot.sound, Classical.choice`. Wall time / max RSS:

  | kernel | v1.0.0 (Lean 4.35.0) | candidate/1.0.1-rc.2 (Lean 4.36.0) |
  |---|---|---|
  | export (lean4export 3.1.0) | 57 s, 1,155,029,968 B, `ee9e8b85…` | 52 s, 1,156,483,718 B, `f5601fcc…` |
  | lean (`lake check --from-export`) | 351 s, 1,764 MiB | 328 s, 1,765 MiB |
  | con-leche (4 workers) | 138 s, 7,398 MiB | 177 s, 8,564 MiB |
  | con-ron (4 workers) | 68 s, 4,830 MiB | 291 s, **12,664 MiB** |
  | Lean paranoid | 386 s, 4,253 MiB | 338 s, 4,257 MiB |
  | lean4lean | 406 s, 3,482 MiB | 412 s, 3,482 MiB |
  | nanoda | skipped (needs >33 GiB) | skipped |

  con-leche and con-ron grow with their worker count (each worker reserves stack); the verdict doesn't change with it (their `--help`). On this 11 GiB host they run with one worker (`ops_native_check`, #169). systemd's unit memory peak reads near zero on hosted runners, so max RSS (`/usr/bin/time -v`) is the measurement there.
- Consequence for 1c/1d: standard `lake check` is cheap enough for every new build (step 50) and on request; `--paranoid` is adoption evidence run alone, as an ops operation, not a research tool.

**V-9. Beam on 4.36 [V] (4 Dec):** the 4.36 toolchain's bundled `lean-beam-mcp` is v0.2.0 with the same 24 tools as ours; `lean_run_at`, `lean_run_at_handle`, `lean_run_with`, `lean_run_with_linear` gain an optional `profile`. The gateway passes arguments through: compatible.

**V-8. The `lake` tool can't reach `check` or `comparator`.** [V] info — **superseded 5 Dec:** `lake check` (no options) is allowed (#175); its nested sandbox needed mount points `/root`, `/run/user`, `/var` and a system gitconfig in the job sandbox (#175, #181, #182). Research-level verification is `lean_verify` (#179), since `lake check` covers the project's default targets (Cascade itself), not research files.
- `op_lake` allows `build, env, query, lean, check-build, print-paths`. Good while costs are unmeasured; a verify tool (1c) is the way in, not widening `lake`.

**S-7. e2e put tokens on curl's command line.** [V] BLOCKS (fixed in #133)
- `ps` on the host showed `t9cb170cd`'s secret during e2e (4 Dec), as it had `te6c0d66b`'s. #133 passes tokens as root-only header files. Revoke `t9cb170cd` once #133 is deployed (e2e makes a fresh one).

**P-10. Two lead-engineer sessions ran at once (4 Dec, 13:38-13:57 UTC).** [V] TIME
- Both deployed or prepared under the name `lead-engineer`; one fixed an e2e probe the other had just fixed (#132). The deploy lock kept them from colliding; the deploy log couldn't say which was which. `ops_deploy` (#133) logs the connection's own name.

**E-1. e2e can be broken by a concurrent deploy, and couldn't say so.** [V] TIME
- **Observed:** another agent's step 67 restarted the gateway mid-e2e (12:55). e2e always exited 0.
- **Remedy:** exit status fixed in #128. **Lock: #133** (e2e holds the deploy lock for its whole run; apply.sh refuses meanwhile and says why).

**P-11. Several connections deploy through `ops_deploy`, with no named owner.** [V] TIME
- 4 Dec, 19:46-21:25 UTC: `oauth:Claude`, `oauth:ChatGPT` and `lead-engineer-4` all deployed. The lock serializes them and the log names each, so nothing collided, but nothing stops one connection deploying in the middle of another's multi-step move. Procedural remedy first: one named deployer while a move is in flight; a server-side hold only if this recurs.

**S-8. Three non-expiring tokens are still live.** [V] TIME
- `tokens.json`, 5 Dec 00:50 UTC: 5 live tokens, not the 34 `cascade-admin token list` appeared to show (it listed expired OAuth access tokens as if active; #164 marks expiry). Never expiring: `t9cb170cd` (e2e's old token; its secret appeared in `ps`, S-7), `tefd86aac` (pasted in chat), `t502efb4e` (the cloud environment's). Revoking the first two is the Owner's call.

**R-1. Lake's check and Cascade's build both run close to the 6 GiB research job limit.** [V] TIME
- 5 Dec, build 1.0.1: `lake check` in a workspace job peaked at **5,990 MiB** (442 s); `release_check` (full `lake build` of a Cascade checkout) peaked at **5,145 MiB** (411 s). The limit is `CASCADE_JOB_MEM` (6G). One more Book's worth of mathematics could push either over, and an OOM kill in a job looks like a failed check.
- Options (the Owner's): raise the job limit for `lake`/release jobs only (the host has 11 GiB + 8 GiB swap; services use ~1 GiB), or keep `lake check` to step 50 and `ops_native_check`, where caps are set per run.
- **Resolved (Owner, 5 Dec, #185): both.** Release-workspace jobs get `CASCADE_RELEASE_JOB_MEM` (8G); `lake check` is refused in research workspaces, which use `lean_verify`.

**S-9. A claude.ai reconnect silently drops `ops`.** [V] TIME (not a server bug)
- **Timeline (4 Dec, UTC; `oauth.json`, sudo journal, gateway access log):** 19:45:06 `connect-code --ops`; 19:45:37 Claude approves with it (grant with `ops`); 19:46 that connection deploys `2679fb2`. 19:52:35 a plain `connect-code` (no `--ops`), from a non-TTY admin session; 19:52:42 Claude approves again from the Owner's browser: a new grant without `ops`. claude.ai keeps one grant per connector per account, so every claude.ai chat switched to it. 00:19 (5 Dec) that grant refreshed, still without `ops`. The 19:45 `ops` grant is still valid on the server; no client holds it.
- **Refresh is fine:** ChatGPT's `ops` grant refreshed at 00:03 and kept `ops`; `ops_test` covers refresh, re-approval and narrowing.
- **Likely cause [S]:** the reconnect was to refresh the tool list after the 19:46 deploy, which `lab_status.how_to_refresh` recommended ("reconnect the connector").
- **Fix:** `how_to_refresh` now says to start a new session, and that a reconnect keeps `ops` only with a `--ops` code; OPERATIONS.md explains. The server can't carry `ops` across re-approvals itself: all claude.ai users share one client id. Durable option for engineering: a static `ops` token kept out of chat transcripts (Owner's decision).

## The Mac and Drive (item 0, from 4 December, ~14:50 UTC)

**M-1. What still sends agents to the Mac or Drive (item 0c inventory).** [V] TIME
- *Specialists (`.claude/agents/`) and the phase skills:* nothing. No Mac, Drive, SSH or local-file steps.
- *`ledger/README.md`, "Where the material lives" and "Bringing the material into a session":* tells sessions to read the companion, a snapshot and `CURRENT_HEAD.txt` from the Drive store. Stale since the server's bank became authoritative. Corrected in this PR (the server is the bank; Drive is an archive; `CURRENT_HEAD.txt` retired).
- *`Lessons/README.md`:* `ssh cascade-lab cascade-lessons …`. The Owner's `lesson_invite`/`lesson_feedback` tools do the same over MCP. Corrected in this PR.
- *Connect codes:* the approval page and README say "on your Mac: `ssh cascade-lab cascade-admin connect-code`". Still true after #133: approving a new connection needs a code from the server. Option [W]: an `ops_connect_code` tool (never `--owner` or `--ops`), so an ops connection can issue codes for research connections.
- *Drive store, top level (read-only listing, 16:30 UTC):* `SUPERSEDED_CURRENT_HEAD_2026-12-03.txt` (retired); `WRITER_RECORD_2026-12-03_research-server.txt`; snapshots `CascadeBank_Ledger_REAL_2026-12-01_1b2a495d0637.json` and `…_2026-12-03_addf3aa76299.json` (both behind the live head `d3710eff`, 25 events); `Cascade_Gen9_Case_Bank_Companion.zip` (the frozen companion, still the archive's original); folders `B3-A12 protected session` and `Register originals (CL-05, 2026-12-02)` (`RESEARCH/MIGRATION.md` cites the latter as the originals). [W] Mark the two snapshots and the writer record superseded the way the head file was (description + read-only); keep the companion and the two folders as archive.
- *Historical:* ~40 research records cite "Gen 9 folder (read-only source on the Owner's Mac)" as provenance, and CL-03/CL-04 closeouts mention the Mac ledger. That is history: leave it.

---

## Log

- 2026-12-04 01:36–02:10 UTC. Handover. Every note above was observed in this session unless marked [S].
- 2026-12-04 03:00–04:00 UTC. Owner decisions carried out (memory repository, Lab 1.1.1); C-5, C-6 and C-7 added; status block.
- 2026-12-04 05:00–06:30 UTC. Lessons commission, steps 1–2: LS-1 to LS-6 added.
- 2026-12-04 06:00–07:00 UTC. Lessons step 3 (checked build): LS-7, LS-8 added; LS-1 resolved.
- 2026-12-04 05:37–07:45 UTC. Second lead-engineer handover. Live state checked: #79 unmerged; bank at 19 events (LIB-P01); CascadeLibrary deployed `a8f7e4f` (step 66) at 05:43. #79 steps 3–5 and the request-id rule built and tested as PRs #104, #105, #107 and #108 (stacked, unmerged, undeployed), rebased onto `d4c646d`. P-1 to P-7 added.
- 2026-12-04 ~07:00 UTC. Third lead-engineer session. Mac offline (deploy still pending). Toolchain survey: T-1 to T-6. Lean 4.60.0 not found upstream.
- 2026-12-04 ~07:10–07:40 UTC. Native checking tested on both registered toolchains (scratch container): V-1 to V-5.
- 2026-12-04 12:50–13:20 UTC. Deployed e3af23a; e2e collision with the Lessons agent (E-1); reconcile 197 → 267/277 with #130; ctorIdx lookalike controls (V-6).
- 2026-12-04 13:35–16:45 UTC. Fourth lead-engineer session. Parallel session observed (P-10); e2e token on argv (S-7). Measured `lake check` and `--paranoid` on the server (V-7); nested bwrap works in jobs (V-4 refuted). Item 0: #133 (ops through the gateway, E-1 lock), #136 (release workspaces); Mac/Drive inventory (M-1).
- 2026-12-05 ~00:40–01:20 UTC. Fifth lead-engineer session: S-9 (ops lost on a claude.ai reconnect: traced, documented, `how_to_refresh` fixed; `token list` marks expired tokens).
- 2026-12-05 ~00:50–01:45 UTC. Fifth session: backup drill all ok; deployed d9c04eb, e2e 47/47 on a 1.0.1 pair; P-11, S-8 (corrected); #165 (RESEARCH/ Lean), #167 (per-kernel check).
- 2026-12-05 ~14:00–15:45 UTC. Fifth session, second day: every open PR closed; lean_verify, ops_connect_code, lake check in jobs, step-50 lake_check, registry superseded/transition/candidate/pins, live-doc pointers; release_check measured (5.02 GiB peak); e2e token-revocation fix.
