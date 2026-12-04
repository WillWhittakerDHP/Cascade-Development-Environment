# Engineering commission: enforce the investigator's standing commitments in the tools

**From Will (Owner), December 2026.** This is infrastructure work. Don't undertake mathematical research, and don't change Cascade's definitions or proofs. Don't edit the investigator personas, `GUIDANCE/` or `CLAUDE.md`. If they need to change, propose the change to Will.

## Why

Lead investigators now run as personas (`.claude/agents/phase-a-investigator.md` and `phase-b-investigator.md`). Their shared commitments come from one source, `GUIDANCE/INVESTIGATOR_CORE.md`, and CI keeps the copies identical. A persona makes the rules always present, but it is still prose, and an agent can misread it or work around it. The commitments that protect the integrity of the research should hold even when an agent gets them wrong. This commission moves them into the server and the repository, where they are enforced rather than requested.

The principle: **the persona carries judgment, and the tools carry integrity.** Every item below should make a violation impossible, or at least loud. It should not merely discourage one.

For each item, start by establishing what already exists. Several of these may be partly in place. Report what you found before you change it.

## 1. Verify that personas activate in cloud sessions

The design relies on documented Claude Code behavior: an agent named by the `"agent"` key in `.claude/settings.json`, or by `claude --agent`, becomes the main agent of the session. Its prompt replaces the default system prompt, CLAUDE.md still loads, and its frontmatter hooks run. None of this has been tested in our environment.

- On a scratch branch, set `"agent": "phase-a-investigator"` in `.claude/settings.json` and start a **cloud** session. Confirm that:
  - the persona is in effect;
  - the frontmatter `PreToolUse` guard fires (try an Edit to `VERSIONS.json`). The docs say frontmatter hooks are skipped until the folder is trusted, so find out what "trusted" means for a cloud session;
  - the Cascade_Lab MCP tools are available;
  - the session can dispatch a specialist subagent, for example `cascade-critic`, once committed.
- Confirm what happens after a compaction: the persona should still be in force.
- Because the persona replaces Claude Code's default system prompt, list anything operationally important the default supplied that the investigator now lacks (git safety, background-task handling, tool-use conventions). Propose additions to the "Operating basics" section of the core. Don't make them yourself.
- **Done when:** a short report with the evidence (session links, screenshots or transcripts), and the one-line change that activates the Phase A persona on `research/book-iii`, ready for Will to approve. Review and engineering sessions also run on that branch, so say how they should avoid inheriting the investigator persona: for example, by working only on branches cut from `main`, or by a launch-time override.

## 2. Commissions as a server-side registry

The commission ID is the thread identifier. Today it is a free-text parameter.

- Add a commission registry on the server: `cascade-admin commission open <ID> --phase A|B --title …` and `… close <ID>`, with `commission_list` / `commission_status` as read-only MCP tools.
- Every mutating bank and research operation must carry an **open** commission ID and is refused otherwise: `bank_draw`, `bank_open`, `bank_note`, `bank_close`, `research_record`, `research_relate`, `research_settle`, `research_maintain`, and `workspace_create` / `workspace_publish`. `bank_open` currently treats `commission` as optional; make it required.
- Validate the ID format (`B<book>-<phase><index>`, e.g. `B3-A14`), and a separate prefix for engineering and review commissions.
- **Done when:** each listed tool refuses a missing, malformed or closed commission with a clear error, and an end-to-end test covers it.

## 3. Holdout exposure, enforced per commission

The rule, exactly as Will set it: a family looked at for reference stops being a holdout **only for those who looked at it, and only within that commission**. It is not permanent, and it does not spread to other participants or other commissions.

- Record every reference look (`bank_open`, and any read that exposes a narrative) as an exposure of (commission, participant, family).
- `bank_draw` must never return, *as an independent draw*, a family that the requesting participant has been exposed to within the same commission. It must remain eligible for that participant in other commissions, and for other participants.
- `bank_exposure` answers the question "is this family a holdout for participant P in commission C?" directly, with the reason.
- Draw records carry the exposure state at the time of the draw, so a later reader can tell whether a draw was independent when it was made.
- **Done when:** tests cover each case. That means the same participant in the same commission is excluded; the same participant in a different commission is eligible; a different participant in the same commission is eligible; and a retry with the same request ID returns the same families and never draws twice.

## 4. The resolution gate in CascadeResearch

The one firm rule: a conclusion is accepted only after **independent random case-bank draws** and **substantive independent review** have examined it at its stated scope. Tools cannot judge "substantive" or "at its stated scope". They can refuse an acceptance that lacks the structure those judgments need.

- A record cannot move to any accepted, resolved or established status (through `research_settle` or any other path) unless it has all of the following:
  - a stated **scope** field;
  - links to at least one bank draw request ID, made under a commission and naming this record or claim in its purpose;
  - links to at least one **review** record whose participant differs from the claim's author, which cites the claim's scope, and which was recorded after the claim's last substantive revision.
- If the claim's statement or scope changes after review, the acceptance is automatically withdrawn back to provisional, with a note saying why. A stale review does not carry over.
- `research_validate` reports every accepted record that fails these conditions, so a migrated record from the hand-maintained register is visible rather than silently grandfathered.
- **Known limit, to be documented rather than hidden:** participant IDs are self-declared, and every agent in a session uses the same token. The server can verify that reviewer ≠ author as strings; it cannot verify that the reviewer ran in a separate context. Propose what would strengthen this, for example a per-subagent token or a review receipt bound to a separate workspace, and say what it would cost.
- **Done when:** the gate refuses each missing element with a specific error, the staleness downgrade works, and `research_validate` lists the current violations.

## 5. The locked foundation, server-side

- Confirm and test that workspace writes outside `Research/` are refused, and that the foundation overlay is read-only to the workspace user.
- `workspace_publish` must refuse any publish whose diff touches foundation paths, and must carry the commission ID.
- **Done when:** negative tests show each refusal, and they run in the e2e suite.

## 6. Protected paths in the repository

The persona's guard (`scripts/investigator-guard.py`) blocks the investigator's Edit and Write tools on protected paths. It does not cover shell commands, and it only runs when the persona is loaded.

- Add a CI check on pull requests from commission and research branches (`research/**`, `commission/**`) that fails if the PR changes:
  - the adopted sources (`sources/`, `CascadeRuntime/`, `VERSIONS.json`);
  - the investigator's own rules (`.claude/`, `GUIDANCE/`, `CLAUDE.md`, `AGENTS.md`);

  unless the PR carries a label that only Will can apply (for example `owner-approved-maintenance`).
- Consider a `PreToolUse` hook on `Bash` in the persona that refuses obvious writes to the same paths. Report whether it is worth the false positives. Don't ship it if it would routinely block legitimate work.
- **Done when:** the CI check passes on a clean research PR and fails on one that touches each protected path.

## Not in scope

- The personas' judgment content, the phase guidance and the mathematics.
- Making delegation to specialists mandatory. That remains the investigator's judgment, apart from the review requirement in item 4.

## Return

A short report organized by item. For each one: what existed, what you changed, the tests and their results, and what remains unenforced and why. Open the work as pull requests, one per item where practical, for Will to review. Nothing is merged without his approval.
