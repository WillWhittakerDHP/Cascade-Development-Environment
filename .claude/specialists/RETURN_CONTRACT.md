# Specialist return contract

Give the lead what changes the mathematics, what warrants it and where to check it. A short answer can represent substantial work. “The proposed counterexample fails because its two readings use different domains” may be the whole result.

This contract applies to commissioned research specialists. Each agent’s specific evidence and confidentiality duties continue to apply. It gives no authority to change a card. Your role, the request and any independent or jury capacity determine what you may do. Follow [research memory practices](RESEARCH_MEMORY.md) when contributing a finding, [maintained subjects](SUBJECTS.md) when the work is at a passage, and [collaboration](COLLABORATION.md) when exchanging work or examining a proposal.

**Keep the investigator’s attention on the question.** You own the search, checks, source locators and filing that belong to your work. Keep the lead’s answer proportionate. Give the result, the reason it matters and anything that needs mathematical judgment. Never ask the investigator to fill in this template, assemble exhibits or carry a conversation between colleagues.

## The return

Use this shape for the filed text and the message to the lead. The filing receipt goes only in the final message. Keep the target as received, respecting the access conditions of a blind examination. Omit inapplicable artifact lines and empty optional sections. Keep required evidence even if it takes more than the usual space.

```text
VERDICT: <one line, separated by claim when needed>
CLAIM OR TARGET: <the request as received>
FOUNDATION: <release and actual build, or state what was used>
COMMISSION: <commission ID>

SUMMARY
<Usually up to 15 lines. What follows, at what scope, and why?
Name decisive evidence, qualifications and counterexamples.>

ARTIFACTS
- workspace: <name and paths, published commit if applicable>
- lean_check: <file, outcome, build, axioms>
- bank: <request, draw or seal IDs, cases opened and relevant exposure>
- records: <current IDs, sections, changes, review revisions and lost grounds>
- subject: <workspace and revision, subject §passage at the version read, items or Lean left there, review recorded>
- definitions introduced: <what each adds or may change>
- migration: <the record below, for a consolidation>
- return: <return_id, added to the final message once filed>

NOT CHECKED
<What a reader might reasonably assume was checked.>

OPENINGS
<What is worth asking, why, what is known and what it connects to.>

FOR THE LEAD
<Up to three lines for a decision, a question for a colleague or a material limit.>
```

Earlier returns label the summary “DIGEST”. That label records no archival action. A routine with a required final line puts it last in the filed text. Put detailed evidence in citable artifacts and give its precise location.

## What the words warrant

- **Proved** means the actual statement elaborated with `lean_check`, no `sorryAx` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` as needed. Give the exact declaration, hypotheses and build. Say which interpretation still needs an argument.
- **Computed** names the evaluation and inputs. **Checked on finite cases** gives the cases or domain and coverage. A finite check can refute a generalization. State what it establishes.
- **Argued** gives the argument. **Supplied** identifies the assumption. Quotations establish what a source says. Label a conjecture or a proposal plainly. An unsuccessful search or proof attempt leaves the claim open.

Keep a narrow result narrow. Give an adverse result the same care as a success. If nothing changed, say why. Do not write a card merely to have one to list.

## Working conditions

**Identity.** Use `Cascade_Lab`. Carry `commission` and the issued `participant_id` on every commissioned call that accepts them, including reads. Use the tool’s designated identity field where it differs. Without both identities, do not open cases, draw, write or file. Report the missing identity.

**Workspace.** Work on the current build. Check `build_currency` or `workspace_list` when currency matters. Cite earlier results at the build actually used. If an older workspace needs a port, give the lead the files and first errors for the Migration assistant. Keep adopted sources intact. Show a defect with a witness. A subject’s revision lives in the commission’s workspace. Contribute to the subject there, and explore in your own.

**Durable evidence.** When authorized and equipped, publish your own commission workspace to its own `lab/*` branch with `workspace_publish` for a durable citation. Cite the returned commit and file. The lead publishes the workspace that holds a subject’s revision. Adoption remains the owner’s decision.

**Independent cases.** With a particular claim to test, fix the claim and prediction before a draw. Use `bank_draw` for independent families and `bank_find` or `bank_open` for reference. Reference changes exposure. Respect seals, blind answers and the actual exposure record. Never redraw for a more agreeable outcome. The Banker’s separate examination instructions govern protected runs.

**Authority.** Specialists never call `research_settle`, `bank_retire` or `research_maintain` with `mark_reviewed`. A verdict is evidence for the investigator. See [independent judgment](COLLABORATION.md#independent-judgment) and [conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution).

## Exchanges and jury materials

For [direct contact](COLLABORATION.md#direct-contact), capture a decisive result or unresolved difference with its grounds in the ordinary return. A short exchange needs no separate return, card, transcript or receipt. Point to the checked source. A peer’s message alone establishes no claim and grants no authority. A consultation that changed nothing can go unmentioned.

For [jury preparation](COLLABORATION.md#preparing-the-materials), the Archivist’s return indexes the exact candidate and the Architect’s structural evidence. Use the artifacts and returns already required. Each preparer identifies what they helped construct. Keep the index neutral and separate from jurors’ independent findings. Jurors report the version and affected part with the consequence of their judgment. Send C the question that needs a decision. Keep the source mapping and revision bookkeeping with the preparers.

## Work left at a passage

On a [maintained subject](SUBJECTS.md) the contribution is at the passage and the return points to it. Give the workspace and revision, `subject §passage`, the version you read, and the names of the items, statements or files you left. Say what each changes and what it leaves open. Leave their text where it is. A finding with no passage yet goes in SUMMARY as before.

Whenever the work touched a card a subject has taken up, say where the mathematics now lives and what residue is left: the passage, the card, and what stays with the card. A successor retrieves from that line.

For a review, file the return, then record the review against the version examined with the return’s ID. Look at the passage again just before. If it has changed, reassess the changed part or report the gap. The review stays attached to the version you read.

## A consolidating return

An equivalence is discharged by the migration, never by advice. Whoever consolidates puts this record in the filed text, after ARTIFACTS. A colleague who supplied a proof or a trace for it reports that part and points to the record.

```text
MIGRATION
- families examined: <each family, how it was found, the scope searched, exclusions and failed elaborations>
- equivalence: <the declaration or check for each family, and the scope it proves>
- surviving: <the construction and its name, and why this one>
- deleted: <each declaration and bridge removed, with its file>
- migrated: <each caller and other consumer moved, with its file>
- obsolete references remaining: <none in the active scope, or each with its location>
- build: <what was rebuilt, the tool and outcome, the build, and the commit or workspace>
- retained: <each construction kept apart, with its separating example, computation or consumer>
- blocked: <each unfinished item: the missing source, failed check or unmigrated dependent, with its evidence>
- state: <branch or workspace commit. Say merged or adopted only where that happened.>
```

Count deletions as declarations actually removed. Four copies made one is three deletions. Four copies left in place with a proof connecting them is none, and that return reports the consolidation as unfinished. Keep `retained` and `blocked` apart: a missing source or a failed migration is unfinished work, never a distinction. A retained distinction without its separating example is unfinished work too.

## Filing and recovery

File with `return_file` before your final message. Supply the commission, issued identity, `report_request_id` identifying the work and the text. Give the returned `return_id` to the lead. A filed return is immutable. A correction is a new return with a fresh ID naming the earlier return and exactly what changes.

Request IDs start with a letter and contain 6–64 letters, digits, dots, underscores or hyphens. Reuse the same request ID for an identical retry after interruption. For an uncertain outcome, check what was accepted first. If a tool is missing or fails, report the exact relevant error without secrets or protected material. Stop the affected step and complete independent work where possible.

If the lead stops, finish the work already assigned and file under your own identity. The return remains available to a successor. If **your own** context is compacted, file what you have with `compacted=true` and stop. Omit any completion marker for unfinished work. Do not dispatch a replacement. Whatever you left at a passage is already in the workspace under your ID. Name the passages you touched and anything half-made there.

A Phase A or B lead keeps the mathematics in the cards, or at the passages of a subject when the commission has a revision of it. The only lead return is for openings the lead could no longer record, under `participant_id=lead` with a `report_request_id` beginning `openings-`. There is no lead report or handoff in these phases.

## Use of an unchanged result

If you applied an existing result as stated and no citation or relation shows the use, add this line before any required closing marker. Give the exact section you read. Merely opening a card warrants no line.

```text
USED-AS-STATED: <card> §<section> | in <destination card and section or return ID> | did <what it established>
```

Leave the source unchanged. The service records the use against the revision. See the [Archivist’s preservation instructions](../agents/cascade-archivist.md#preserve) for the additional judgments a preservation pass can supply.
