# Cascade Research Register — earlier register, kept as history

**The research memory has moved.** Since 3 December 2026 the shared memory of questions, hypotheses, findings, objections, opportunities and their relations lives in **CascadeResearch** on the research server: MCP tools `research_on`, `research_search`, `research_get`, `research_history`, `research_view` to consult it, and `research_record`, `research_relate`, `research_maintain`, `research_settle` to contribute (permission `memory`). Its [record format](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeServer/research/FORMAT.md) keeps each claim as written, records the kind of warrant it has, and links later understanding to earlier records instead of rewriting them.

All 277 records here were migrated at commit `698ba9569117` with their wording, sources, aliases, links and dispositions; each migrated record links back to its file in this directory and stays marked *migrated* until Will reviews it. **Do not add or amend records here.** This directory, the book overviews and the index pages are kept unchanged so that the earlier formulations remain readable and citable. The sections below describe how this register was kept until then.

<a id="connected-book-iii-research-fronts"></a>

| Start with | What it offers |
| --- | --- |
| [Book I — Inquiry](BOOK_I.md) | Bearers, meaning, evidence, support, revision and executable inference |
| [Book II — Organization](BOOK_II.md) | Presentations, placement, wholes and parts, relations, interfaces and joint witnesses |
| [Book III — State and history](BOOK_III.md) | State formation, observation, operations, histories, recurrence and changing grounds |
| [Current questions](CURRENT.md) | A searchable title index of open and deferred records, including later-book and shared questions |
| [Past questions](PAST.md) | Resolved and retired questions, with their scope and reasons |
| [Mathematical sources](SOURCES.md) | The collected Lean, explanatory returns, critics and preparation |

Browse a book overview while forming an approach, then follow the records and sources that look fruitful. Search can bring an unexpected connection into view. Neither a book label nor an overview confines where an investigation may go.

<a id="the-whole-pre-phase-a-preparation"></a>

The [preparation source guide](SOURCES.md#comparison-foundation-and-preparation) opens the original Book III prose and mathematical corpus alongside the later research returns.

## Keep the current understanding clear

Each question has one maintained record, even when it matters to several books. The record explains the question as presently understood: its motivation, serious alternatives, relevant results and assumptions, useful counterexamples and remaining uncertainty. Its length and organization should suit the mathematics.

Rewrite that account when the understanding changes. Integrate the finding into the question it illuminates, qualify a claim at its actual scope, and keep genuinely live rivals visible. A new interpretation can sharpen Will's proposal without silently replacing its original meaning. Sources lead to the actual arguments, proofs, experiments or motivating discussion.

Claude contributes discoveries and reinterpretations from mathematical work. ChatGPT preserves questions and connections from conversations with Will, including ideas that are not being commissioned. Both can add, combine, reopen or amend questions. Changes to related book overviews can make a consequential new connection easier to find.

As research returns, leave the affected accounts useful to the next reader. Git preserves earlier wording; the return or commit description can briefly explain an important change. A short history note belongs in a current record when the earlier formulation or failure explains the mathematics. Whole sequences of receipt notes and incremental updates need not remain in the reading path.

When contributions disagree, explain the rival meanings or evidence before reconciling the prose. A newer edit does not by itself settle a mathematical disagreement. A proved statement, a proposed interpretation and adoption into a book retain their different meanings.

## Find a question or connection

From the repository root:

~~~sh
python3 scripts/research-register.py list
python3 scripts/research-register.py list --target 'Book I'
python3 scripts/research-register.py list --target 'Book II'
python3 scripts/research-register.py list --target 'Book III'
python3 scripts/research-register.py list --text 'withdrawal'
python3 scripts/research-register.py list --status past
python3 scripts/research-register.py show N:OBLIGATIONS:STATE
~~~

The default list includes open and deferred questions. A target filter matches a book or topic label; text search covers the whole record. `show` accepts a record ID or a qualified historical alias. Ordinary Markdown reading and Git search work too.

[Current](CURRENT.md) and [past](PAST.md) are generated title indexes, not separate copies of the questions. After adding records or changing their titles, labels or status, they can be refreshed with:

~~~sh
python3 scripts/research-register.py index > RESEARCH/CURRENT.md
python3 scripts/research-register.py index --status past > RESEARCH/PAST.md
~~~

A filtered index is also available with `--target`, `--text` or `--kind`. The full record collection remains searchable even when a topic is not mentioned in a book overview.

## Status and earlier interpretations

| Status | Meaning |
| --- | --- |
| `open` | A live question; partial results and competing interpretations belong in its current account |
| `deferred` | Still of interest, with a reason to revisit it in another context |
| `resolved` | Answered at a stated scope, supported by independent case-bank draws and substantive independent review, with evidence and qualifications retained |
| `retired` | Superseded, duplicated, withdrawn, refuted or no longer active in its former formulation |

A narrower theorem can leave a broader question open. Useful failed ideas and counterexamples remain available. A status describes the question; it neither adopts mathematics nor determines a future commission.

Apply the shared rule for [conclusions and resolution](../GUIDANCE/README.md#conclusions-and-resolution). Delete unsupported claims of resolution from the current accepted account and reopen the question. Preserve useful underlying sources and exploratory work as provisional research.

The past index provides access to inactive questions. For an earlier interpretation of a live one, use the file's Git history and linked research sources. Original returns retain their own arguments and evidence. This avoids maintaining a second, diverging copy of every current question.

## Record format

The maintained files are `records/<id>.md`: a small TOML header between `+++` lines, followed by ordinary Markdown. The existing search helper uses:

- `id`: the stable `R-...` identifier matching the filename.
- `kind`: `idea`, `opportunity` or `obligation`.
- `status`: one of the statuses above.
- `targets`: useful book and topic labels; several can apply.
- `sources`: concise anchors to the evidence or original proposal.

An idea can be a question, conjecture, analogy or possible construction. An opportunity describes a promising use or connection. An obligation identifies something needed for a particular claim; a changed formulation may change or remove that need.

Optional fields retain qualified historical `aliases`, a short `disposition` for a non-open status, and links named `requires`, `enables`, `refines`, `supersedes` or `related`. Explain consequential relationships in the prose. These fields aid retrieval; a link does not establish mathematical dependence.

`python3 scripts/research-register.py check` checks IDs, aliases, fields and record links. It does not judge mathematical conclusions or require a particular research sequence.

[Phase A](../GUIDANCE/PHASE_A.md) and [Phase B](../GUIDANCE/PHASE_B.md) offer research advice. Tool engineering belongs with the [Lab](../CascadeLab/docs/EXTENSION_DOCKET.md); protected case narratives and exposure records remain in the [case-bank store](../ledger/README.md).
