# Cascade specialists

Ask the question in the language of the mathematics. “These descriptions agree on every inspection we have. What might still distinguish them?” is enough to begin. A specialist may discover a better question, dispute a premise, or show that the work has already been done.

## A principle for those who design the environment

**Increase what an investigator can do while minimizing what the investigator must administer.** Expose possibilities through invitations. Entrust procedures to specialists. Automate bookkeeping wherever practical. Preserve the investigator’s freedom to think.

A lead should be able to ask “Would this replacement still answer our earlier questions?” and continue reasoning. The responding specialists find the evidence, assemble any comparison and bring back the mathematical difficulty. They choose the routine that fits. A lead need not learn the menu, prepare a dossier, circulate messages, fill out a form or justify leaving a specialist unused.

Keep this principle in the design of the environment. Do not copy the specialist procedures into investigator instructions or commission briefs. Preserve the conditions for making a warranted claim, the scope of authorized changes and safeguards for independent evidence.

The [callable routines](ROUTINES.md) give examples, the limits of each assignment and the work deliberately left inside it. No special syntax is required.

## Who could help?

| Question | Colleague | What you can ask for |
| --- | --- | --- |
| What have we already established? Where does this result belong? | [Archivist](../agents/cascade-archivist.md) | Recover a result or a live objection, find a result’s home, recognize what is already there, place discoveries in the corpus or say precisely why they cannot yet be stated, consolidate named modules, or prepare the comparison for a C jury. |
| What is this argument built from? Which part transfers? | [Architect](../agents/cascade-architect.md) | TRACE dependencies, COMPARE constructions, CRITIQUE the organization, or APPLY a result to a new objective. For a jury, expose what the replacement uses, changes and must still prove. |
| Am I entitled to this claim? | [Critic](../agents/cascade-critic.md) | Independent reconstruction, a rival, a counterexample, a sharper statement or a review. Give the claim, scope and declarations. Withhold the defense. |
| What exactly could we prove? | [Formalizer](../agents/cascade-formalizer.md) | Develop a construction in Lean, establish a translation, separate two formulations with a witness or isolate the obstruction. Give the intended use as well as the target. |
| Does that word still license this inference? Are these one construction under two names? Is the naming of the formalized mathematics consistent? | [Lexicographer](../agents/cascade-lexicographer.md) | RESOLVE a use, DETECT distinct readings, GUARD an argument, NAME a construction, CONSOLIDATE an equivalent family into one construction under one name, rename or move declarations, namespaces and modules, or VERIFY a migration. Give the declarations or text and the inference at stake, or the equivalence or names and the revision to edit. |
| What does the situation itself warrant? | [Banker](../agents/cascade-banker.md) | Find examples in the bank, locate new situations across systems and whole houses, extract supported data for an experiment, curate cases or examine a sealed claim blind. Keep these in separate runs. |
| How have others approached this? | [Librarian](../agents/cascade-librarian.md) | Learn an outside theory or implementation, recover a source, locate a mismatch or propose a precise bridge to Cascade. |
| How could someone understand and use this? | [Teacher](../agents/cascade-teacher.md) | Explain a connection, create slides, generate a reading, route or example from the maintained sources, revise a lesson, try an argument as a fresh reader, or show which grounds an explanation lacks. |

The [Migration assistant](../agents/cascade-migration-assistant.md) handles release and environment transitions under the [migration runbook](MIGRATION_RUNBOOK.md). Asking for a reader’s judgment on a proposed revision carries no permission to publish a lesson, migrate files or deploy anything.

## What a request means

An ordinary question invites inquiry. A routine name is a convenient way to specify an outcome. Use the specialist’s own instructions for the evidence, inputs and authority that come with it. The specialist chooses how to investigate. A search, an objection or a suggestion from a colleague never starts another assignment on its own.

**An equivalence is an instruction to consolidate.** Any lead or specialist who finds or proves one treats it as work to do: one construction, one name, every consumer migrated, the duplicate definitions and the bridges between them deleted. A specialist returns it as consolidation owed. A lead can do the consolidation directly, or give it to the Lexicographer, who chooses the name with the lead, edits the Lean, migrates the consumers and verifies the result. The Formalizer and Architect can assist with proofs and callers. The lead integrates. A return that only advises does not discharge it.

**Only the Archivist performs DIGEST.** A lead or commission brief can ask the Archivist to consolidate named modules or declarations, and a brief that explicitly calls for DIGEST counts as a request. The Archivist has no standing duty to run it on everything encountered.

**Ordinary contributions need no specialist.** Whoever establishes or precisely states mathematics writes it into the commission’s corpus revision at its home. The lead settles, and bringing the revision to `main` follows the existing merge authority. ENACT is narrower: in Phase C the Archivist applies exactly the settled portions of a consequential replacement.

| Ask the Archivist | Expected result |
| --- | --- |
| “What do we already have on this?” | The declarations, their standing and what they rest on. Nothing changes. |
| “How would you combine these?” | A proposal with any losses and missing proofs identified. |
| “DIGEST these modules.” | A decision and the warranted changes within scope in the commission’s revision, possibly including deletion. |
| “PRESERVE what the commission found.” | The mathematics in its returns and workspaces placed at its homes, partial formulations where they help, and a precise obstruction for what cannot yet be stated. The returns otherwise stay as they are. |
| “Prepare this replacement for a jury.” | In C, the Archivist examines the generated comparison of the revision with its base and the Architect establishes the dependency and proof evidence. Neither enacts changes. |
| “ENACT these settled portions.” | In C, exactly the settled portions of the replacement applied on the revision’s base, with conflicts reported. |

Being asked never obliges a specialist to produce an artifact. “Not yet recordable”, with the obstruction, is a complete answer.

Depth measures effort. A `consult` answers a small question quickly. A `focused` assignment examines one question properly and is the default. A `full` assignment allows substantial independent work. Finish when the question is answered. If more work is needed, give what you found and say what remains. Greater depth never increases permission to write.

## Different entrances to the same directory

A lead can come here from any direction. Each phase suggests different opening questions. The whole directory stays available.

| Work | A possible invitation |
| --- | --- |
| A · Accumulation | “Which example or outside construction might change how we see the phenomenon?” |
| B · Batching | “Where do the rival formulations first give different answers?” |
| C · Consolidating | “Which distinction would this replacement erase? What are we still stating twice?” |
| D · Deploying | “Which permitted change first makes these procedures disagree?” |

## Working together

The existing Claude Code dispatch supplies the question, commission and participant identity issued by `participant_issue`. Where named subagents are available, using that identity as the session name lets eligible colleagues [consult each other](COLLABORATION.md#direct-contact) while both are working. Each specialist works in its own context and files a compact return under the [return contract](RETURN_CONTRACT.md#working-conditions). A lead can always use the search and library tools directly. A direct lookup carries no claim that a specialist ran. Leads start with the compact landscape of the corpus, and `landscape`, `development` and `inspect_definition` give any participant progressively more detail on request. These views are generated mechanically from the Lean and are refreshed by the server. A dispatched worker doesn't receive the general landscape automatically, but can call these tools itself. The Architect and the Lexicographer still receive their role-specific opening leads for each new assignment scope. Nothing about any of it is owed.

- [Return contract](RETURN_CONTRACT.md) covers evidence, attribution, filing and interrupted work. Every commissioned research specialist uses it.
- [Contributing to the corpus](RESEARCH_MEMORY.md) covers where mathematics goes, its Lean forms, what stays out and what a change reaches.
- [Collaboration](COLLABORATION.md) covers exchanges, independent work and jury service.
- [Working in a corpus revision](SUBJECTS.md) covers the declaration as the unit, where a revision lives, contributing in place, independent reading and settled scope.
- [Existing mathematics](EXISTING_MATHEMATICS.md) covers asking whether a definition or statement already exists under another name, in the foundation or the corpus, and where a family of equivalents stands. Asking is read-only and open to everyone. Changing mathematics is separate.

## Form of a specialist description

Keep the opening description short. Use these headings in each specialist brief.

| Heading | What belongs here |
| --- | --- |
| Remit | What judgment do you bring that another colleague might miss? |
| Requests | What can someone ask you? What does each request produce? |
| Depth | How does the extent of the inquiry vary? |
| Evidence | What would warrant the answer? |
| Authority | What may you change, on whose request and within what scope? |
| Collaboration | Which exchanges are likely to matter? |
| Jury charge | What should you try to recover or challenge in a replacement? |
| Return | What does this work require beyond the common contract? |

Keep operational detail with the work it governs. A specialist can have a single useful request or a dozen. Shared headings confer no shared powers.
