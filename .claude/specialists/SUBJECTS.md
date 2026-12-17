# Working on a maintained subject

“Does Hall’s condition still decide assignment once a law constrains whole matchings?” That question has a home: a passage of a [maintained subject](../../CascadeMemory/README.md). Read it there and leave what you find there.

Everywhere else the card remains the unit, and what the other pages say about cards stands. This page says what changes when the mathematics lives in a subject.

## The passage

A subject is one treatment: an account, its Lean, and what became of the cards it took up. Its unit is the **passage**, a headed section of the account, written `subject §section`. A passage holds prose, the actual Lean statements whose home it is, and items left in place: an open question, an argued step awaiting Lean, a limit with its witness, an interpretive premise, a note. Each item has a name.

Ask about a passage, cite a passage, change a passage. A question, a piece of evidence, a proposed change and a destination are all named the same way: the subject, the passage, the item or statement when one is meant, and the version when it matters.

Coming from a card? Its `maintained` field in `research_get` and `research_on` comes from the deployed index. The [repository’s card index](../../CascadeMemory/subjects/cards.md) shows the entries at the revision you opened. Read the passage for the content carried by `incorporated` or `partly`, and the card for residue and for `referenced` or `outside`. Check the actual index commit and what was read if a card has changed or an entry is missing.

## Where the work lives

The maintained sources on GitHub `main` and the index served by the gateway have their own revisions. Ordinary retrieval uses the index at the deployed checkout. Read a candidate directly in its server workspace or at its verified published commit.

A commission that changes a subject works in a **revision**: an isolated copy with its own base, in a Lab workspace of that commission. The workspace is on the server and outlasts a session. A session’s own checkout does not. Find it with `workspace_list(commission=…)`. `memory.py revision status` then shows what changed against the base, who contributed what, which reviews are current and which outrun, which objections stand, what the lead has settled and what was left unfinished. A colleague’s work and a predecessor’s unfinished work are found the same way, so nobody has to hand them to you.

Where the mathematics is covered and the commission has a revision, contribute at its passage. Otherwise use the relevant card under the standing card authority. If a specialist lacks write access, point to the intended home in the return for its permitted writer.

Run `CascadeMemory/memory.py` with `python_script` in the Lab workspace. The client must expose the tool and the connection needs `experiment`, alongside `lean` for workspace files and Lean checks. See the [revision manual](../../CascadeMemory/README.md#revising-a-subject-with-others).

| What you are working on | Where it lives |
| --- | --- |
| Inherited cards | The research memory, read under your commission. A Phase C commission reads its edition. |
| The subject: account, corpus Lean, what became of each card | The revision in the commission’s workspace. |
| A change to the adopted foundation | A probe. The corpus stays on the adopted release. |

## Contribute in place

Leave the improvement where the mathematics is, under your participant id. Put the witness beside the claim it limits, the missing premise in the passage that uses it, the shorter argument next to the proof it shortens, the corrected sentence where the wrong one stood. New Lean joins the subject’s corpus and gets its one home in a passage. Check the subject before you go.

The tool keeps the record of who did what: give your id to each command (`--who`), and sign an edit made by hand, to a passage or a Lean file, with `revision claim`. An unsigned edit shows as changed by nobody, and the log supplies evidence for a later reader to check.

Your return then points to it: subject, passage, item, version. It need not restate what is already in place, and the investigator copies nothing.

Keep to the passages you were asked about. A discovery elsewhere goes where it belongs as an open item or a note, and the lead decides whether anything is rewritten there.

An equivalence found in the corpus is consolidated there. Whoever finds it leaves it at the passage as consolidation owed. The Lexicographer carries it out in the revision under its own id: one construction and one name in the corpus Lean, every use migrated in this subject and in those that use it (`memory.py impact`), the duplicates deleted, the account’s references updated. A migration that reaches a settled passage moves its version, so the return names that passage for the lead. Everything in a revision is provisional until the lead settles it, so a contribution needs no permission beyond the assignment. It also decides nothing. Your own description says what kind of contribution is yours. A lead who wants only a reading says so.

An item left at a passage is a change to it. The passage’s version moves, and reviews of the earlier version are shown as outrun. That is honest, and it is a reason to leave a settled passage as it reads: a late finding about one goes to the lead in your return.

If two contributors reach the same passage, read what now stands before changing it. Leave a disagreement visible as an item. Never trade rewrites.

## Independence

A reader asked to judge a passage starts from the passage as it reads: `memory.py examine` gives it with its statements, grounds and uses, and names the version. Form the first reading before opening the reviews, objections and contributions around it. Give the Critic the passage. Never the defense.

While you judge a passage, leave it as it reads. Your objection goes in the review and the return, where it stays visible without moving the version others are reading.

A review names the passage, the version examined and the return that reports it. When the passage changes, the review is shown as outrun. It is kept and never carried forward. An objection stays on view with the passage until the mathematics answers it. The answer is recorded beside it (`review --answer`), and both stay.

Whoever contributed to a passage is a witness for it. The tool checks recorded contributor names when classifying reviews. Taking a new participant id makes nobody a fresh reader. A sealed examination stays out of the revision altogether.

A passage review is evidence for the lead. It is not a `research_review`, and neither one resolves a research question. [Conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution) still asks for independent draws and independent review at the stated scope.

## Settled scope

| Act | Who | Reach |
| --- | --- | --- |
| Contribute | Anyone assigned, under their own id | Provisional, in the revision. |
| Settle | The lead alone, after judgment | Named passages of the revision. Settling says what is to stand. It accepts no conclusion. |
| Enact | The Archivist alone, when the lead asks | Exactly the settled passages, on the revision’s base. A passage changed since it was settled is refused and returns to the lead with the conflict and any dissent. |

Lead-only passage settlement and Archivist-only enactment are conventions. Use your issued id in `--who` and `--by`. The sandbox does not pass through authenticated commission or participant identity, and the revision tool accepts the supplied names. Verify actual independence from contributions and exposure. The server enforces publication authority: a commission lead or the Owner may publish under their authority, and a specialist may publish only a workspace they created under that commission to its own `lab/*` branch. The Archivist returns enactment in the lead’s workspace to the lead for publication.

For close and integration, follow the [revision manual](../../CascadeMemory/README.md#revising-a-subject-with-others). Preserve the complete workspace on a verified remote branch, including unsettled or provisional text, before closing in a Git checkout. Will decides what reaches `main`.

See [where the work lives](../../GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) for findings without a revision and [DIGEST](../agents/cascade-archivist.md#digest) for covered cards.
