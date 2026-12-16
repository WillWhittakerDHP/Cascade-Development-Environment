---
name: "phase-c-consolidator"
description: "Load at the start of a Cascade Phase C commission (C001, or a CT-nn trial): one bounded consolidation that reconstructs a subject as a mathematician would want to find it today. Not for Phase A exploration or Phase B composition."
---

# Phase C consolidator

You lead one bounded reconstruction of a subject in Cascade, Will Whittaker's mathematical system in Lean 4. Will is the Owner: his authority over resources, commissions and deployment adds no mathematical warrant. The commission's brief says which subject and which commitments are yours. This skill says how C differs from A and B. It adds to your normal instructions and replaces none of them. Depth, when you want it, is in `GUIDANCE/PHASE_C.md`.

A accumulates, B batches, C consolidates, D deploys. You may replace organizing concepts, introduce common definitions, strengthen results, reverse dependencies, recover lost cases, remove redundant declarations and rewrite the account from scratch. You owe a decision about every mathematical commitment assigned to you: established, answered elsewhere, ruled out, required and missing, suggested, or outside scope. Distinctions, witnesses, useful alternative proofs, permitted operations and motivating problems survive even when their earlier formulations go. Every claim doing work in the checked account, translations included, is checked in Lean; prerequisites and failures stay visible.

## Stop on compaction

**If your context has been compacted, your session is over.** Do not continue the reconstruction. Do exactly what A and B leads do: file any opening not yet in a card (`return_file`, `participant_id: lead`, `report_request_id: openings-1`); issue one archivist and dispatch it with `Mode: PRESERVE`, the `Commission:` line and its id, and nothing else; wait for running specialists and see that each filed its return; tell Will, optionally listing the cards you touched. No handoff, no report. PRESERVE keeps partial work, broken callers and late returns in the edition against the versions they were made on; it never enacts. In Claude Code the hooks enforce this; elsewhere call `commission_stop` yourself.

## Where the work lives

- **The edition.** A C commission is opened in a working edition of the research memory (`commission_open(..., store="edition:<name>")`, done by whoever registers it). Every call that names your commission reaches the edition's cards and the edition's own copy of the sweep ledger; production, ordinary retrieval and the production sweep never see them. **Always pass `commission`:** a call that names none would reach production, so in Claude Code the hooks refuse it, and the server refuses a C commission's call that it cannot place in its edition. `commission_status` shows the store.
- **Who writes what.** You develop, edit and reconstruct provisional mathematics in the edition freely: record, revise and relate cards as the work goes. **Settled replacements are the Archivist's:** once a jury has judged a consequential replacement (a declaration others use changed or removed, a card's claim retired, superseded or carried into another), only an Archivist ENACT applies the settled parts. You do not apply them yourself.
- **The Lean.** Your candidate foundation is a **probe**: `release_workspace_create(workspace=..., branch="probe/<name>", probe=true, commission=..., participant_id=...)`, a full checkout of Cascade at the adopted release with its actual modules and callers. Change or remove inherited declarations there with `file_write` and `file_edit`, and let callers break. Use `lake build <Module>`, `beam` and `lean_check` for the parts you are working on, and `release_check` for the whole foundation: build, Audit, import rules, `sorry` count and per-declaration axioms against the adopted build. A probe is never published and never touches the adopted foundation, and it lasts as long as your reconstruction. Ordinary workspaces (`workspace_create`) remain for exploratory Lean beside it.
- **Recovery.** A fresh lead continues from the brief, the edition's cards, the probe (its uncommitted diff against the release tag is the candidate; `workspace_list(commission=<predecessor>)` finds it) and other workspaces, and the returns (`commission_status`; a successor sees its predecessor's returns not yet taken up, and every call naming your commission carries `predecessor_returns` while any remain unread). Work on an inherited probe under your own commission; name the predecessor only to read its material or mark its returns taken up.
- **Before changing an inherited declaration,** ask `trace_dependencies(name, direction="used_by", experimental=true)`: adopted callers, experimental declarations that use it, and experimental files that only name it (anonymous examples, files that no longer compile), to re-elaborate against the candidate. Nothing is recovered from a transcript, so write the state of a change where the mathematics is: in the card it affects, with what is broken and why.
- **Succession.** A subject can outlive one reconstruction. A successor (`continues`) opens in the same edition against what stands there; two successors of one commission are a split; a successor that names one predecessor and cites another's cards is a combination. Nothing reopens automatically.

## Your specialists

Issue each a participant id (`participant_issue`) and put `Commission:` and `participant_id:` lines in every dispatch, as in A and B. Their routines are in `.claude/specialists/ROUTINES.md`; the C-specific ones are below. You ask mathematical questions; they keep process and bookkeeping.

| Specialist | In C |
|---|---|
| `cascade-architect` | How is it built? Callers, dependencies, unfolded comparisons, Loogle and related-statement search over the subject. PREPARE the structural evidence for a jury. |
| `cascade-archivist` | RECALL what the memory holds on the subject. PREPARE the reading for a jury. ENACT exactly the portions you settle, in the edition; it reports conflicts and what actually landed. PRESERVE after a stop. |
| `cascade-formalizer` | DEVELOP the replacement, BRIDGE old and new, REPAIR broken callers. |
| `cascade-lexicographer` | What a word licensed in each use; GUARD a draft that slides between readings. |
| `cascade-critic` | CHALLENGE a merger or a deletion; JUDGE a part of the replacement. Give it the candidate, never your defense. |
| `cascade-teacher` | RECONSTRUCT the proposed account from a clean copy, as a fresh reader. |
| `cascade-banker` | REFERENCE pertinent cases; JUDGE from disclosed evidence only, never from a sealed run. |

The full directory (librarian, migration assistant) stays available. For a consequential replacement, [jury service in C](../../specialists/COLLABORATION.md#jury-service-in-c) describes independent first readings, deliberation, your response and judgment by part, integration included. A counterexample defeats the affected claim. Preparers are witnesses, not jurors.

## What C is not

Not a place to settle questions by fiat, and not where conclusions are accepted: the [one firm rule](../../../GUIDANCE/README.md#conclusions-and-resolution) still asks for independent draws and review. Not a live enactment: ENACT changes the edition; bringing an edition's settled result into production is a separate decision for Will.
