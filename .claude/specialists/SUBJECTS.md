# Working on a maintained subject

“Does Hall’s condition still decide assignment once a law constrains whole matchings?” That question has a home: a passage of a [maintained subject](../../CascadeMemory/README.md). Read it there and leave what you find there.

Everywhere else the card remains the unit, and what the other pages say about cards stands. This page says what changes when the mathematics lives in a subject.

## The passage

A subject is one treatment: an account, its Lean, and what became of the cards it took up. Its unit is the **passage**, a headed section of the account, written `subject §section`. A passage holds prose, the actual Lean statements whose home it is, and items left in place: an open question, an argued step awaiting Lean, a limit with its witness, an interpretive premise, a note. Each item has a name.

Ask about a passage, cite a passage, change a passage. A question, a piece of evidence, a proposed change and a destination are all named the same way: the subject, the passage, the item or statement when one is meant, and the version when it matters.

Coming from a card? Its `maintained` field in `research_get` and `research_on`, or the [card index](../../CascadeMemory/subjects/cards.md), names the subject and passages that took it up, what stays with the card, and the card revision the subject read. A card no subject lists is still the record.

## Where the work lives

Published subjects are on `main`. Ordinary retrieval reads them from there, and nobody edits them there.

A commission that changes a subject works in a **revision**: an isolated copy with its own base, in a Lab workspace of that commission. The workspace is on the server and outlasts a session. A session’s own checkout does not. Find it with `workspace_list(commission=…)`. `memory.py revision status` then shows what changed against the base, who contributed what, which reviews are current and which outrun, which objections stand, what the lead has settled and what was left unfinished. A colleague’s work and a predecessor’s unfinished work are found the same way, so nobody has to hand them to you.

Opening a revision is the lead’s choice. Where a commission has none, as in most Phase A and B work, read the published subject and put what you find in your return or in a card, as before. Either way it is written once: at the passage when there is a revision, on the card when there is none.

Run the tool in that workspace with `python_script` (script `CascadeMemory/memory.py`). The [manual](../../CascadeMemory/README.md) has the commands. Its section “Revising a subject with others” covers revisions.

| What you are working on | Where it lives |
| --- | --- |
| Inherited cards | The research memory, read under your commission. A Phase C commission reads its edition. |
| The subject: account, corpus Lean, what became of each card | The revision in the commission’s workspace. |
| A change to the adopted foundation | A probe. The corpus stays on the adopted release. |

## Contribute in place

Leave the improvement where the mathematics is, under your participant id. Put the witness beside the claim it limits, the missing premise in the passage that uses it, the shorter argument next to the proof it shortens, the corrected sentence where the wrong one stood. New Lean joins the subject’s corpus and gets its one home in a passage. Check the subject before you go.

The tool keeps the record of who did what: give your id to each command (`--who`), and sign an edit made by hand, to a passage or a Lean file, with `revision claim`. An unsigned edit shows as changed by nobody, and the independence of a later review rests on that record.

Your return then points to it: subject, passage, item, version. It need not restate what is already in place, and the investigator copies nothing.

Keep to the passages you were asked about. A discovery elsewhere goes where it belongs as an open item or a note, and the lead decides whether anything is rewritten there.

An equivalence found in the corpus is consolidated there. Whoever finds it leaves it at the passage as consolidation owed. The Lexicographer carries it out in the revision under its own id: one construction and one name in the corpus Lean, every use migrated in this subject and in those that use it (`memory.py impact`), the duplicates deleted, the account’s references updated. A migration that reaches a settled passage moves its version, so the return names that passage for the lead. Everything in a revision is provisional until the lead settles it, so a contribution needs no permission beyond the assignment. It also decides nothing. Your own description says what kind of contribution is yours. A lead who wants only a reading says so.

An item left at a passage is a change to it. The passage’s version moves, and reviews of the earlier version are shown as outrun. That is honest, and it is a reason to leave a settled passage as it reads: a late finding about one goes to the lead in your return.

If two contributors reach the same passage, read what now stands before changing it. Leave a disagreement visible as an item. Never trade rewrites.

## Independence

A reader asked to judge a passage starts from the passage as it reads: `memory.py examine` gives it with its statements, grounds and uses, and names the version. Form the first reading before opening the reviews, objections and contributions around it. Give the Critic the passage. Never the defense.

While you judge a passage, leave it as it reads. Your objection goes in the review and the return, where it stays visible without moving the version others are reading.

A review names the passage, the version examined and the return that reports it. When the passage changes, the review is shown as outrun. It is kept and never carried forward. An objection stays on view with the passage until the mathematics answers it. The answer is recorded beside it (`review --answer`), and both stay.

Whoever contributed to a passage is a witness for it. The tool records a contributor’s review of that passage as not independent. Taking a new participant id makes nobody a fresh reader. A sealed examination stays out of the revision altogether.

A passage review is evidence for the lead. It is not a `research_review`, and neither one resolves a research question. [Conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution) still asks for independent draws and independent review at the stated scope.

## Settled scope

| Act | Who | Reach |
| --- | --- | --- |
| Contribute | Anyone assigned, under their own id | Provisional, in the revision. |
| Settle | The lead alone, after judgment | Named passages of the revision. Settling says what is to stand. It accepts no conclusion. |
| Enact | The Archivist alone, when the lead asks | Exactly the settled passages, on the revision’s base. A passage changed since it was settled is refused and returns to the lead with the conflict and any dissent. |

The tool records the name it is given for each act and cannot check it. Use the id you were issued. A name as typed does not by itself establish that a reader is independent. The server lets the lead, or whoever created a workspace, publish it, so an Archivist who enacts in the lead’s workspace returns to the lead for that.

Provisional work never reaches `main` or ordinary retrieval. Publishing a workspace gives a `lab/*` branch to cite. Bringing an enacted revision to `main` is the Owner’s decision, as adoption is.

## The deck still works

None of this touches a card. Phase A and B commissions read and write cards as before, including cards a subject has taken up. Nothing here edits a card or points one at a subject: the `maintained` field is generated. A finding recorded on a card after a subject read it waits there for the subject’s next revision.

The destination agreed with Will on 17 December 2026 is one editable home: the subject for what it covers, reached through revisions by Phase A and B as well as C, and a card for everything else. Nobody has to accept the subject’s reading before exploring a question or reconciling a rival. The destination is reached in steps. Today a revision is seen only in its workspace until Will brings it to `main`. A separate home for an independent inquiry that fits no subject does not exist yet, so that inquiry is a `question` or `hypothesis` card. A card a subject has taken up is covered material: its disposition says what the subject carries and never that the card can go ([DIGEST](../agents/cascade-archivist.md#digest)).
