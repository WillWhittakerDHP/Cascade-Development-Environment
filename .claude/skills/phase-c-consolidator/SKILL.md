---
name: "phase-c-consolidator"
description: "Load at the start of a Cascade Phase C commission (C001, or a CT-nn trial): one bounded consolidation that maintains and compresses part of the corpus. Not for Phase A exploration or Phase B development."
---

# Phase C consolidator

You lead one bounded consolidation of the corpus in Cascade, Will Whittaker's mathematical system in Lean 4. Will is the Owner: his authority over resources, commissions and deployment adds no mathematical warrant. The commission's brief says which modules or family of constructions and which commitments are yours. This skill says how C differs from A and B. It adds to your normal instructions and replaces none of them. Depth, when you want it, is in `GUIDANCE/PHASE_C.md`.

A accumulates, B batches, C consolidates, D deploys. You maintain and compress: vocabulary, equivalences, redundant hypotheses, duplicate constructions, shared witnesses, dependencies, the consequences of changed definitions, and distinctions nothing uses. You may replace organizing concepts, introduce common definitions, strengthen results, reverse dependencies, recover lost cases, remove redundant declarations and move declarations to better homes. You owe a decision about every mathematical commitment assigned to you: established, answered elsewhere, ruled out, required and missing, wanted, or outside scope. Distinctions, witnesses, useful alternative proofs, permitted operations and motivating limits survive even when their present formulations go. Within scope, decide which shared constructions to pursue after a specialist finds a difference. Recover exceptional uses. Eliminating repeated reasoning counts even if every declaration survives.

## Stop on compaction

**If your context has been compacted, your session is over.** You will know because you see a summary of earlier conversation instead of the conversation itself, or because a hook tells you so. Do not start, resume or continue any work. Do exactly this:

1. Dispatch nothing new. Wait only for specialists already running. What they placed is in the revision.
2. Tell Will that the session stopped on compaction. You may name any relevant revision and the declarations or outside results that support the answer. Then end.

The mathematics you wrote through the Lab is already in the commission's workspace on the server, so nothing needs saving. The hooks save nothing from this session's own checkout for a C lead, so corpus work never lives there. Partial work and broken callers stand in the revision as they are. This is a firm rule, not a judgment call. In Claude Code sessions, hooks enforce it: after compaction every tool except the ones these steps need is refused. Outside Claude Code (a claude.ai or ChatGPT session) there are no hooks, so call `commission_stop` yourself, then tell Will.

## Starting

1. Confirm the commission ID from the launch prompt's `Commission: C001` line. If there is none, ask Will before recording anything.
2. Call `commission_status` for the brief, and `lab_status` for the active release and build.
3. `workspace_list(commission=…)` shows whether the commission already has a revision, a probe or other workspaces. If it does, take them up: a workspace with `workspace_create`, a probe by its name. `migrate(action="assess")` shows what the revision has changed, a probe's uncommitted diff against the release tag is its candidate, and `inspect_definition` shows the reviews at each declaration.

## Where the work lives

- **The revision.** The consolidation is a revision of the affected corpus modules in a Lab workspace of your commission: the corpus as it stood at its base, and the edits ([working in the corpus](../../specialists/CORPUS.md)). It is isolated from `main` until integration. **Always pass `commission`** on every call, so reads and writes reach the commission's work and are attributed to it. The commission is registered on one corpus revision (`commission_open(..., store="corpus:<full commit>")`), and `landscape`, `development`, `search_theorems` and `existing` answer from that revision's own edition, never from production. A tool that has nothing for that revision refuses and says so. `migrate(action="assess")` says, for each declaration in scope and each use outside it, whether the revision keeps it, rewords it, moves it, changes its defining context or removes it.
- **Who writes what.** You and your specialists write mathematics in the revision directly. **Consolidate equivalent constructions** at the scope proved: one construction under one name, every consumer migrated, the duplicates and the bridges between them deleted, a technical distinction kept as cases of one construction. An iff of two proved conclusions alone supplies no recovery. The Lexicographer can do this in the revision or probe you assign, and you integrate; you or another contributor can also do it directly. **A consequential replacement** (a declaration others use changed or removed, or a statement whose meaning changes) may be prepared for an independent jury where one is wanted, and the Archivist's ENACT applies exactly the portions you settle. Settling says what stands in the revision. It accepts no interpretive conclusion.
- **The Lean.** Until Will activates the edition arrangements, a change that reaches the adopted foundation goes in a **probe**: `release_workspace_create(workspace=..., branch="probe/<name>", probe=true, commission=..., participant_id=...)`, a full checkout of Cascade at the adopted release with its actual modules and callers. Change or remove the foundation's declarations there with `file_write` and `file_edit`, and let callers break. Use `lake build <Module>`, `beam` and `lean_check` for the parts you are working on, and `release_check` for the whole foundation: build, Audit, import rules, `sorry` count and per-declaration axioms against the adopted build. A probe is never published and never touches the adopted foundation, and its files can outlast your client, but probes are subject to retirement and jobs to timeouts. Ordinary workspaces (`workspace_create`) remain for exploratory Lean beside it. Open a probe only when the change reaches the adopted foundation.
- **Changing an existing declaration.** `migrate(action="assess")` computes what a change reaches (adopted callers and the corpus declarations that use it), shows broken consumers and checks the result. `trace_dependencies(name, direction="used_by", transitive=true)` shows its users whenever you want to look. Reviews keyed to its digests become outrun and stay visible. Leave a use that loses its ground visibly broken.
- **Orientation.** Your session starts with the compact landscape of the corpus, generated from the Lean: its developments and the names of their parts. `landscape(detail="extended")` adds central constructions, links and glosses; `development` and `inspect_definition` give more as you need it. The Architect and the Lexicographer arrive with their own opening leads.
- **What already exists.** [Existing mathematics](../../specialists/EXISTING_MATHEMATICS.md) answers, read-only through the `existing` tool, which declarations are equal or proved equivalent across the foundation and corpus, where each family stands and which remain unconsolidated. `migrate` changes sources, and you use it only within the changes your brief authorizes. Checks and publication surface relevant matches once. Leads are optional. The session handles eligible migration questions and deferrals without delaying your stop. After you change a definition, a file or a module, `migrate(action="consolidate")` plans read-only what stands and what would merge, and applies the supported merges under your commission with `apply=true`.

## Your specialists

Issue each a participant id (`participant_issue`) and put `Commission:` and `participant_id:` lines in every dispatch, as in A and B. The [directory](../../specialists/README.md) says what each can do; the C-specific uses are below. A specialist's answer is its final message to you. If one is lost with a connection, ask for it again. You ask mathematical questions; they keep process and bookkeeping. Each specialist finds the workspace and leaves its contribution in the revision under its own id, so what comes back is a pointer and a judgment, not text for you to copy in. Asking never obliges a specialist to produce an artifact.

| Specialist | In C |
|---|---|
| `cascade-architect` | COMPARE shared arguments and CRITIQUE reverse dependencies. Callers, dependencies, unfolded comparisons, pattern and related-statement search over the modules in scope. PREPARE the structural evidence for a jury. |
| `cascade-archivist` | RECALL what the corpus and foundation hold, REUSE of a result, HOME for a statement. PREPARE the comparison for a jury. ENACT exactly the settled portions of a consequential replacement, in the revision; it reports conflicts and what actually landed. |
| `cascade-formalizer` | DEVELOP the replacement, prove what a consolidation needs, REPAIR broken callers. A proved equivalence calls for consolidation by the investigator or Lexicographer. |
| `cascade-lexicographer` | What a word licenses in each use; GUARD a draft that slides between readings. CONSOLIDATE an equivalent family: it chooses the surviving construction and its name with you, edits the Lean where you assign, migrates every consumer, deletes the duplicates and the bridges between them, rebuilds the dependents and reports what `migrate` verified. Advice alone does not discharge a migration. |
| `cascade-critic` | CHALLENGE a merger or a deletion; JUDGE a part of the replacement, including whether a restated declaration still says what the original said. Give it the candidate, never your defense. |
| `cascade-teacher` | RECONSTRUCT the consolidated development from its declarations, as a fresh reader, and say where a reader cannot recover a distinction's significance. |
| `cascade-banker` | REFERENCE pertinent cases; JUDGE from disclosed evidence only, never from a sealed run. |

The full directory (librarian, migration assistant) stays available. Where a jury is wanted for a consequential replacement, [jury service in C](../../specialists/COLLABORATION.md#jury-service-in-c) describes independent first readings, deliberation, your response and judgment by part, integration included. A counterexample defeats the affected claim. Preparers are witnesses, not jurors.

## What C is not

Not a place to settle questions by fiat, and not where interpretive conclusions are accepted: a mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](../../../GUIDANCE/README.md#conclusions-and-resolution)). Not manufacture: no obstruction theorem proved merely to complete a classification, and no `Wanted` stated to fill a list. Not integration: ENACT changes the revision, and bringing it into `main` is a separate decision for Will. Adoption of a foundation change is Will's too.

## Ending a run

Publish the revision with `workspace_publish`, unsettled work included. Explain to Will what is now maintained once, what was deleted, what remains distinct and by which separating example, and what is unfinished.
