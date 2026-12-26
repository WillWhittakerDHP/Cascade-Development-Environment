# Cascade specialists

Ask the question in the language of the mathematics. “These descriptions agree on every inspection we have. What might still distinguish them?” is enough to begin. A specialist may discover a better question, dispute a premise or show that the mathematics already exists.

A lead chooses which questions go to a specialist, can use every search and library tool directly, and need not justify leaving a specialist unused. The specialist chooses how to investigate, and carries the searching, checking and locating that belongs to the work.

## Who could help?

The capitalized names are shorthand for an outcome. No special syntax is required, and an ordinary question does as well.

| Question | Colleague | What you can ask for |
| --- | --- | --- |
| What does the current mathematics already say? Where does this result belong? | [Archivist](../agents/cascade-archivist.md) | RECALL a result with its standing and hypotheses. REUSE: show where a result is actually used. HOME: find the module where a statement belongs. ENACT: in Phase C, apply exactly the settled portions of a consequential replacement when the lead asks. PROMOTE: judge whether a computation should become a Lab instrument. |
| What is this argument built from? Which part transfers? | [Architect](../agents/cascade-architect.md) | TRACE dependencies, COMPARE constructions, CRITIQUE the organization, or APPLY a result to a new objective. |
| Am I entitled to this claim? | [Critic](../agents/cascade-critic.md) | CHALLENGE: a rival, a counterexample, a sharper statement. REVIEW: a judgment on declarations at their current digests. Give the claim, scope and declarations. Withhold the defense. |
| What exactly could we prove? | [Formalizer](../agents/cascade-formalizer.md) | DEVELOP a construction in Lean, BRIDGE two formulations by a translation or separate them with a witness, or REPAIR a proof. Give the intended use as well as the target. |
| Does that word still license this inference? Are these one construction under two names? | [Lexicographer](../agents/cascade-lexicographer.md) | RESOLVE a use, DETECT distinct readings, GUARD an argument, NAME a construction, CONSOLIDATE an equivalent family, or VERIFY a migration. Give the declarations or text and the inference at stake, or the equivalence and the revision to edit. |
| What does the situation itself warrant? | [Banker](../agents/cascade-banker.md) | REFERENCE cases to think with, SOURCE new situations, EXTRACT supported data, EXAMINE a sealed claim blind, or CURATE the bank. Each is a separate run. |
| What does the outside literature say? | [Librarian](../agents/cascade-librarian.md) | SURVEY an outside theory, COMPARE it with Cascade, or REGISTER a source. |
| How could someone understand and use this? | [Teacher](../agents/cascade-teacher.md) | EXPLAIN a connection, make SLIDES, a BOOK entry or an ATLAS route, REVISE a lesson, or RECONSTRUCT an argument as a fresh reader. |

The [Migration assistant](../agents/cascade-migration-assistant.md) handles release and environment transitions under the [migration runbook](MIGRATION_RUNBOOK.md).

**An equivalence is an instruction to consolidate.** Any lead or specialist who finds or proves one treats it as work to do: one construction, one name, every consumer migrated, the duplicate definitions and the bridges between them deleted. A specialist reports it as consolidation owed. The lead can do it directly or give it to the Lexicographer.

**Ordinary contributions need no specialist.** Whoever establishes or precisely states mathematics writes it into the commission’s corpus revision at its home.

Being asked never obliges a specialist to produce an artifact. “Not yet recordable”, with the obstruction, is a complete answer.

Depth measures effort. A `consult` answers a small question quickly. A `focused` assignment examines one question properly and is the default. A `full` assignment allows substantial independent work. Finish when the question is answered. If more work is needed, give what you found and say what remains. Greater depth never increases permission to write.

## Dispatching

The dispatch supplies the question, `Commission: <ID>` and the `participant_id` issued by `participant_issue`. State the question and name the declarations it concerns. Leave out your preferred answer, and for an independent reading leave out your argument too, and check [what else reaches the reader](COLLABORATION.md#independent-judgment). Using the participant ID as the session name lets eligible colleagues [consult each other](COLLABORATION.md#direct-contact) while both are working. The Architect and the Lexicographer receive opening leads, generated from the corpus, for each new assignment scope. Nothing about them is owed.

## The answer

**A specialist’s answer is its final message to whoever dispatched it.** If the connection loses an answer, the lead asks for it again. A question asked in an ordinary sentence can be answered in one.

A good answer gives:

- **The mathematics.** What follows, at what scope and why. Lead with the smallest sufficient statement. “The proposed counterexample fails because its two readings use different domains” may be the whole result.
- **The declarations.** Full names, module, workspace and revision, with statement digests where the exact version matters. Say what you placed, changed or deleted, and anything left broken.
- **The evidence with its limits.** The build, axioms and file of a check, the request, draw or seal IDs of case work, the exposure, the coverage of a search. Point to generated records instead of copying them.
- **What it did not check**, wherever a reader might reasonably assume it was checked.

Give an adverse result the same care as a success. Keep a refused or failed call distinct from a negative result. A question worth asking next can go in the answer in ordinary conversation. An open statement that can be made precise is mathematics: a `Cascade.Wanted` at its home.

A residual question comes with a key and its evidence. Answer it to whoever dispatched you, and record its label and disposition with `question_answer`. Nothing else of it is kept.

### What the words warrant

- **Proved** means the actual statement elaborated with `lean_check`, no `sorryAx` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` as needed. Give the exact declaration, hypotheses and build. Say which interpretation still needs an argument.
- **Computed** names the evaluation and inputs. **Checked on finite cases** gives the cases or domain and the coverage. A finite check can refute a generalization.
- **Argued** gives the argument. **Supplied** identifies the assumption. Quotations establish what a source says. Label a conjecture or a proposal plainly. An unsuccessful search or proof attempt leaves the claim open.

A proof establishes its formal statement under its hypotheses. Whether a research question is resolved follows [conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution).

## Working conditions

**Identity and tools.** Use the Cascade Lab tools the client actually exposes. `lab_status(my_tools=…)` compares them with the gateway’s list and permissions. Carry `commission` and the issued `participant_id` on every call that accepts them. Without both, pause protected or writing calls and report the missing identity. Never borrow the dispatcher’s identity.

**Workspace.** Keep Lean, corpus edits and experiments in a server workspace. Changes to the corpus go in the [commission’s revision](CORPUS.md). Keep scratch and independent experiments in another research workspace, on the current build: `workspace_create` with a free name (`cascade-research-2` and on; a refusal lists them). The names are shared by every commission, so take one only when your files would get in the way of the revision. To resume your own work, find the workspace with `workspace_list`, check its build, and take it up with `workspace_create`. A workspace takes Lean, instruments and data, not prose files. `lean_snippet` imports the foundation and Mathlib but no corpus module: to test a statement about the corpus, write a file. A `lean_check` of it elaborates every corpus module it imports and can take minutes, so send complete attempts.

**Evidence outside the revision.** If your answer depends on a file or run that is not in the revision, `workspace_publish` it to your own `lab/*` branch and give the commit. The Banker, which cannot publish, names its files and leaves the workspace to the lead. Never publish sealed claims, holdout packets or bank data. Say so if a workspace holds restricted material. A workspace is handed on by itself once its work is published or its commission ends.

**Independent cases.** With a particular claim to test, fix the claim and prediction before a draw. Use `bank_draw` for independent families and `bank_find` or `bank_open` for reference. Reference changes exposure. Respect seals, blind answers and the actual exposure record. Never redraw for a more agreeable outcome.

**Authority.** Your role and the assignment say what you may change. Tool availability grants nothing. Specialists never settle a revision, retire a bank case or conclude a research question. A verdict is evidence for the investigator.

**Interruption.** Request IDs start with a letter and contain 6–64 letters, digits, dots, underscores or hyphens. Reuse the same ID for an identical retry. For an uncertain outcome, check what was accepted first. If a tool is missing or fails, report the exact error without secrets or protected material, and complete the independent work. If the lead stops, finish the work already assigned. If your own context is compacted, give the answer you have, name anything half-made in the revision, and stop.

## More

- [Working in the corpus](CORPUS.md): homes, Lean forms, glosses, warrant, what a change reaches, independence and settled scope.
- [Existing mathematics](EXISTING_MATHEMATICS.md): whether a definition or statement already exists under another name, and the `migrate` operations.
- [Collaboration](COLLABORATION.md): exchanges, independent work and jury service.
