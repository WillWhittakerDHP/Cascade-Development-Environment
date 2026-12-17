# Phase C: consolidation

A accumulates, B batches, C consolidates, D deploys. A Phase C commission reconstructs one bounded subject as a mathematician would want to find it today, and owes a decision about every mathematical commitment assigned to it. The lead's skill is [`phase-c-consolidator`](../.claude/skills/phase-c-consolidator/SKILL.md); this page is depth for when a question arises, not a sequence.

## A reconstruction is bounded

The brief names the subject and the commitments. Inside that boundary everything may change: organizing concepts, common definitions, the direction of dependencies, which declarations exist. Outside it nothing does. When the work shows that the boundary is wrong, say so in the cards and let a successor take the wider or narrower subject; a subject can split, combine or outlive several reconstructions. Nothing reopens automatically.

## Decide every commitment

For each assigned commitment say which it is: established (and where, at what scope), answered elsewhere, ruled out (by what), required and missing, suggested, or outside scope. A redundant declaration is removed only after its uses are re-established on the replacement. A tempting merger is tested before it is made. If a separating case exists, say what it separates: a difference in a technical case becomes one definition with explicit cases under one name, a difference only in hypotheses goes in the theorem, and two constructions survive only with a concrete distinguishing condition, computation or consumer. Keep the witness, the alternative proof that teaches something and the motivating problem, even when the formulation that carried them goes.

## An equivalence is an instruction to consolidate

Every equivalence you or a specialist finds or proves is work to do, not a bridge to keep: one construction, one name, every consumer migrated, the duplicate definitions and the bridges between them deleted. The [Lexicographer](../.claude/agents/cascade-lexicographer.md) carries it out (CONSOLIDATE) in the revision or probe you assign. It chooses the name with you, edits the Lean, rebuilds the dependents and returns a migration record. The Formalizer supplies proofs it needs, and you integrate. Read the scope exactly: a conditional equivalence licenses only the uses that satisfy its condition, and an isomorphism between representations with different computational uses may leave both. A missing source or an unmigrated caller is unfinished work, never a distinction. Four copies left in place with a proof connecting them is no consolidation. A proved equivalence carries its own warrant at its scope, so this waits for no jury and no question to Will. It deletes replaced Lean declarations and retires no card.

## A maintained subject

Some subjects are maintained under [`CascadeMemory/`](../CascadeMemory/README.md): an account in passages, its corpus Lean, and what became of each inherited card. Reconstructing one is a revision of it, kept in a Lab workspace of the commission until the Owner brings it to `main`. The commitments are the same and are easier to see. For each earlier statement, limit, open question, premise, card disposition and use in another subject, the revision’s status says whether the replacement keeps it, rewords it, moves it, changes its meaning or drops it. That is “would this replacement still answer our earlier questions?” asked of the whole subject at once. A statement two subjects need is stated in one and used from the other, so follow its uses before changing it.

Specialists contribute at the passage under their own ids, and a reviewer names the version read ([maintained subjects](../.claude/specialists/SUBJECTS.md)). You settle passages. The Archivist enacts exactly those. Corpus Lean stays on the adopted release, and a probe is for a change that reaches the foundation.

Phase A and B may contribute to the same subject through revisions of their own ([where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives)). C answers for the subject’s coherence, economy and coverage, and says whether the result warrants a release. How that recommendation is presented is not yet settled, and adoption stays Will’s. A disposition records what the subject carries. It never authorizes removing the card: a card the subject has taken up stays until everything it holds is accounted for ([DIGEST](../.claude/agents/cascade-archivist.md#digest)).

## Leads from the structural sweep are not findings

`sweep_candidates`, Loogle, related-statement search and unfolded comparisons propose where to look. A duplicate lead may be a genuine duplicate, two results that only print alike, or one result that is a special case of another. Read `sweep_candidates` with `state="all"` or another explicit state when you only want to see leads: the default `state="new"` marks what it returns as presented. Reconcile a lead with the current declarations before acting: an examined lead does not mean a fix landed, and a fix that landed is regression evidence, not work to repeat. A lead that reading confirms as an equivalence goes to consolidation.

## Isolation and recovery

The cards are in the commission's working edition. The Lean is a probe: a release-shaped checkout of Cascade at the adopted release, on a `probe/*` branch that is never pushed, built offline against the server's shelf. In it you can change or remove an inherited declaration, watch its callers fail (`lake build`), repair them, and show with `release_check` that the whole candidate foundation builds and passes the Audit, with every axiom change named. Building and verifying a candidate needs only the ordinary `lean` permission; publishing a branch to Cascade needs `release`, and a probe can't be published at all. Adoption is the Owner's. A change may leave callers broken for a while. Write that down where it matters, in the card that depends on it, so a fresh lead can pick it up: what changed, which callers are broken, what each needs. A fresh lead works from the brief, the edition's cards, the workspaces and the specialists' returns; a return that arrives after a stop is held, against the version it was made on, for the next lead.

A subject revision is recovered from its workspace: `workspace_list` for the predecessor’s commission, then the revision’s status. Nothing in a session’s own checkout is saved when a C lead stops, so subject work never lives there. A note of unfinished work says what changed, what is broken and what each needs. It is not an account of the run.

A release check of a probe keeps, beside its receipt, the patch from the release tag to the tree it built (`source` in the receipt). A theorem checked there is verified against that particular candidate: the receipt names the base commit, the patch digest, the Lean tree digest, the toolchain and the Mathlib revision, and the server's backups hold both. That is verification, not adoption.

## Compaction in cloud sessions

The stop hooks run when Claude Code itself compacts a session. A session cannot be compacted from outside: `/compact` sent by another session arrives as a message, not a command. An engineering test that needs the stop route uses `commission_stop` (and the interrupted lead's own user to confirm the stop procedure); the hooks' own behaviour is covered by `scripts/tests/cascade_stop_test.py`.

## Juries and enactment

The lead writes provisional mathematics in the edition freely; settled replacements are enacted only by the Archivist, after the jury. A consolidation of proved-equivalent Lean is not such a replacement: the Lexicographer carries it out and the lead integrates it. For a consequential replacement, [jury service in C](../.claude/specialists/COLLABORATION.md#jury-service-in-c) describes the readings. Preparers are witnesses for what they built; jurors read independently first. Judgment is by part, and integration is a part. A counterexample defeats the affected claim whatever else agrees. The Archivist's ENACT applies exactly the settled parts, in the edition only, and names what landed after a partial failure. For a subject revision, judgment is by passage at a named version, and ENACT applies the settled passages to the revision’s base, in the commission’s workspace only. Bringing an edition's result into production, and accepting conclusions under the [one firm rule](README.md#conclusions-and-resolution), are separate steps.
