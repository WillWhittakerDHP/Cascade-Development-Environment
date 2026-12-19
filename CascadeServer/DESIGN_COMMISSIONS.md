# Commissions, handoffs and held returns in the lab: design

> **Amendment, 9 December 2026 (Owner).** Phase A and B mathematical commissions keep no lead handoff and file no lead report: their mathematics lives in the current cards. The server refuses `handoff_post` for them and `return_file` from participant `lead`; `commission_status` no longer presents a handoff or lead return (its own or a predecessor's); the compaction notice drops the handoff step and keeps the one preserving archivist; a stopped lead's final message may list the cards it touched. Specialists' returns, held returns and preservation are unchanged. Engineering (`CE-`) and recovery (`RR-`) commissions keep the design below unchanged. Where this design says "handoff" for Phase A or B, read it as superseded.
>
> **Openings, 9 December 2026 (Owner).** One lead return remains in Phase A and B: the *openings* return (`report_request_id` `openings-…`), questions, extensions, conjectures and limitations the lead could not put into cards itself, addressed to the archivist. Successors never see it (`commission_status` lists it, marked `openings`, only in the commission's own status, never in a successor's view of its predecessor); PRESERVE gives each opening a home in the cards; it is preservation outstanding until a pass covers it, and a stopped lead may still file it. A return filed since 9 Dec 23:00 UTC that no pass covers is outstanding whether or not the commission stopped. The harm of a handoff was that successors read it; this return is read only by the archivist.

**Status:** the Owner approved this design on 4 December 2026, with the decisions below. Building is in progress; each step is a PR for the Owner (the author doesn't merge).
**Answers:** the engineering commission "compaction as a stop condition, and returns held in the lab", and the identity question from the design-pressure notes (S-1, L-5, W-1).

## Owner's decisions (4 December 2026)

- **§1–§5 approved.**
- **Specialists stop too.** When a specialist's own context is compacted, it stops like the lead: it files its return, including what it hadn't finished, and ends. The guard applies to every agent whose own session was compacted. The marker is per agent: `session_id` plus `agent_id`, or plain `session_id` for the lead.
- **Where hooks live:** in the repository (`.claude/settings.json`, `.claude/hooks/`). They run only in Claude Code sessions (CLI and cloud), not in claude.ai chats or ChatGPT. For leads outside Claude Code, the server adds a **commission stop**: `cascade-admin commission stop ID` (or the `PreCompact` hook calling `commission_stop`). After that, the gateway refuses the commission's mutating calls except `handoff_post` and `return_file`.
- **A stop applies to the lead only** (raised in review, 4 December). When step 3 stamps the commission on every call, a stopped commission refuses the **lead's** mutating calls (participant `lead`), except `handoff_post` and `return_file`. Specialists already running keep their Lean, bank and library calls until they file their returns, as the Owner's rule requires; `participant_issue` (new dispatches) is refused. Today only the commission-record operations check the stop, so nothing conflicts yet.
- **Commission numbers:** from 8 Dec 2026 a phase letter and a three-digit index, with no Book: `A001`, `B001`. Historical ids keep working: `B3-A14` (ChatGPT writes `B3-A-14`; the lab stores `B3-A14`), `CE-01`, `RR-13`. Launch prompts need a `Commission: B3-A14` line (either form), or the hooks ignore the session.
- **Participant IDs (decided 4 December):** kept, and issued by the lead with `participant_issue` (role plus creation order: `critic-2`). They are labels inside a commission, not authentication (design-pressure note S-1): a lead could still seal and answer under two IDs. Only a review from another commission is enforced as independent.

## 0. What exists today (so nothing is built beside it)

- **No commission object.** `bank_draw(commission=…)` takes a free string. Workspaces, memory records and library records don't carry one. The "migration already under way" that the commission mentions is the design proposed in conversation on 4 December. It isn't code.
- **Research memory** (CascadeResearch): git-backed records with history, validation, an hourly push to its own private repository, backed up, and with the case-text check (PR #77). It is the natural home for the new records below.
- **Hooks:** `.claude/settings.json` on `main` has one `SessionStart` hook (`scripts/session-check.sh`). Claude Code passes `agent_id` (and `agent_type`) on tool events **only when a subagent makes the call** ([hooks reference](https://code.claude.com/docs/en/hooks)). `agent_type` also appears on the main thread of a session started with `--agent`, so the guard keys on `agent_id`, never on `agent_type`.

## 1. Identity: the commission is the worker's name

Your rule: workers are identified by commission number. Specialists under a commission share it; their `participant_id` (for example `cascade-critic`) names the role inside it.

- **A connection or token is issued for a commission:**
  - `cascade-admin connect-code --commission B3-A14` (claude.ai or ChatGPT connector);
  - `cascade-admin token create NAME --commission B3-A14` (cloud sessions);
  - the gateway stamps that commission on every call;
  - a mutating call naming a different commission is refused.
- **Your own connection is issued with `--owner`.** It's the only way to get Owner rights over MCP (adoption, `mark_reviewed`, library delivery). Today every Claude.ai connection, yours included, is `oauth:Claude`, so nothing can be "Owner-only" over MCP. This fixes that.
- **Unbound connections** (the ones that exist today) keep working for reading. Their mutating calls must name a `commission` argument that is registered and open. That's the commission's item 5.
- **The audit log** gets one line per call: time, connection, commission, participant, tool, workspace, request ID and outcome. Arguments are never logged. `cascade-admin audit --commission B3-A14` shows who did what.
- **Honest limit:** within a commission, `participant_id` is still self-declared. The rules below that depend on it (the sealer can't answer; a review must come from a participant other than the author) catch mistakes, not deliberate impersonation. Independence *across* commissions is enforced, because a review commission has its own connection.

## 2. Records (in the research memory, new kinds)

| Kind | Key | Written by | Mutability |
|---|---|---|---|
| `commission` | its ID (`B3-A14`) | the lead or a successor stops it (the ordinary end) or, exceptionally, closes it (superseded 19 Dec 2026: no Owner-only closure) | state changes only: open, stopped, closed (close and reopen: Owner only, checked by the gateway and the research service); `continues: B3-A13` |
| `handoff` | commission ID | the lead | updated in place; git keeps every version |
| `return` | commission + specialist + request ID | a specialist or the lead | **never edited or deleted after filing**; `taken_up_by: <later commission>` may be added once |
| `review` | the reviewed record + reviewer | a participant other than the author, from another commission | immutable; pinned to the claim's revision |

Tools (`memory` scope, every write carrying its commission):
- `commission_status(commission)`: the commission, what it continues, its handoff, and its returns, **unread first**;
- `handoff_post(commission, text)`;
- `return_file(commission, specialist, request_id, text)`, which returns a filing ID for the specialist's `ARTIFACTS`;
- `return_take_up(return_id, by_commission)`;
- (historical) the Owner opened and closed commissions; since 19 Dec 2026 agents open them with `commission_open` and leads or successors stop or close them.

**Interim import.** A one-time `cascade-admin commission import-workspace <commission>-handoff` reads `HANDOFF.md` and `returns/*.md` from the workspace the skills currently prescribe, and files them.

## 3. The resolution gate (commission item 5)

`research_settle` (to `settled`) and any acceptance are refused unless the record has:
- a stated scope;
- at least one linked closed bank batch (or sealed examination) under its commission;
- at least one `review` from another commission, recorded after the claim's last substantive revision.

A new revision withdraws the acceptance automatically: its state reopens and says why. Specialists can't settle, because settling needs the lead's commission connection and every gate above. This replaces the to-do's "settle is never available to specialists" with a rule the server can actually check.

## 4. Compaction hooks (in `.claude/settings.json`, beside the existing `SessionStart`)

- **`PreCompact`** (matchers `auto` and `manual`):
  - writes `~/.cascade/stopped/<session_id>.json` (time, commission if known);
  - files the transcript to the lab as a `return` from `lead-transcript` under the commission.
- **`SessionStart` matcher `compact`:** injects the stop notice: write or update the handoff, dispatch nothing new, wait only for running specialists, file their returns, tell Will, end.
- **`PreToolUse` guard:**
  - It applies when the marker exists **and the input has no `agent_id`**: that's the lead.
  - It allows reading files, `commission_status`, `handoff_post`, `return_file`, and messaging Will.
  - It denies everything else (dispatches, bank, Lean, edits, publish) with `permissionDecision: deny` and a reason naming the stop.
  - Specialists' calls carry `agent_id` and pass.
- **Clearing the marker:** only a new session clears it. `SessionStart` `startup` deletes markers for other session IDs. `resume` keeps them.
- **`SessionStart` matcher `startup`:** lists the commission's handoff and unread returns. The commission comes from the launch prompt's commission line or `$CASCADE_COMMISSION`; if it can't be found, the notice says so.
- **Specialists stop too** (Owner's decision). A specialist whose own context is compacted files its return and ends. Its `PreCompact` writes a marker keyed by its `agent_id`, and the guard refuses that agent's calls except the stop set.

## 5. Order of work

1. Records and tools (§2), with tests on a throwaway memory.
2. Hooks (§4), tested in a cloud session, including a forced compaction with the notice ignored.
3. Identity binding and the audit log (§1).
4. The resolution gate (§3).
5. Specialists: a proposed `RETURN_CONTRACT.md` addition and the `tools:` lines, as a PR for you.

Each step is a PR for your review. Per the commission, I don't merge them myself.
