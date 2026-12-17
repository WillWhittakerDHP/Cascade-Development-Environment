# Contributing to CascadeResearch

A card holds a current account of the mathematics it still carries. A good contribution may consist of a sharper hypothesis, a counterexample in the right paragraph, a connection, a question worth asking or the removal of a mistaken distinction. Leave the reader able to tell what stands and why.

These practices guide whoever actually contributes to the deck. They do not prescribe an investigator’s research sequence. Whoever undertakes a change also handles the associated checks and recording. A mathematical question alone carries no authority to change the account.

Where a [maintained subject](SUBJECTS.md) carries a claim, read its passage and the card’s residue. Use the commission’s revision for a contribution to its covered mathematics. Otherwise use the card. Follow [where the work lives](../../GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) when the source or edition is unclear.

## Who may change what?

Everyone may point out a mistake, propose a change or recommend a deletion. Give the card and section, the evidence and the consequence. The permission to **make** the change comes from the role and assignment. A request can narrow a role’s authority. It cannot expand it. Tool availability alone grants nothing.

| Acting as | Permitted contribution |
| --- | --- |
| Investigator | Create, connect, revise, reorganize or delete within the investigation. Decide questions deliberately in keeping with the evidence. In C, hold the proposed replacement apart during review. |
| Archivist | RECORD and PRESERVE may add, relate and improve accounts. Only DIGEST and the proposed C routine ENACT authorize the Archivist to retire, supersede, consolidate or delete. See [authority by request](../agents/cascade-archivist.md#authority). |
| Critic | Record and relate an independent result, objection or counterexample. File an appropriate review of the exact revision examined. Leave the subject of criticism intact. |
| Formalizer | Record and relate a result worth using independently, with the checked statement and precise Lean evidence. Propose corrections to an existing account. |
| Architect | When asked, record and relate a question, an opportunity or a note identifying a structural obstacle. Give the mathematical grounds for any proposed reorganization to the Archivist by a permitted exchange or in the return. |
| Lexicographer | When asked, record a question about witnessed readings or a `lexicon` note about a relied-on sense or a canonical name chosen, with its links. A vocabulary migration changes Lean and its current references and no card. List a card whose current text relies on a retired name for its permitted writer. |
| Banker or Librarian | Work in the case bank or CascadeLibrary respectively. Send research discoveries in the return. A library extraction card belongs to CascadeLibrary. |
| Jury preparer, juror, witness or reader of a provisional replacement | Examine and return evidence. Leave the candidate and current deck untouched in that capacity. A separate assignment is needed to implement a decision. |

The Teacher and Migration assistant retain their separate remits. A release task may authorize specific maintenance under its runbook. No general card authority follows from it.

In a revision of a maintained subject the same roles leave their contribution at the passage: an item, a corrected sentence, Lean with its home. All of it is provisional. Among specialists only the Archivist reorganizes named passages, under DIGEST, and only the Archivist enacts what the lead settled. A reviewer, juror or reader of a clean copy leaves the passage as found and records only the review. See [settled scope](SUBJECTS.md#settled-scope).

A lead can give the Archivist responsibility for recording the commission’s discoveries. In that case, supply the result once in your return with the sources needed to preserve it. A review or sealed examination still uses its own evidence channel.

## Give the mathematics a home

**Look for the existing account.** Use the current card, its section and underlying evidence. Where available, `research_on`, `research_search`, `research_get` and `research_grounds` help. Follow a retired address to its current destinations. When a card shows `maintained`, read the passages it names. When a passage depends on a particular version, check it there. Read the schema with `research_schema` when needed. If the service and these instructions disagree, respect the service constraints, retain the narrower assignment and report the discrepancy.

**Write what a reader can use.** State the claim or question, domain, hypotheses, warrant, limits and the example or objection that makes a distinction matter. Use mathematical titles. Refer to a card as `<key> — <title>` and name the section when relevant. Keep the proof source, version, case or return locator. The commission’s chronology and personal endorsements belong outside the mathematics. Supply required attribution to the tools.

**Check what survived.** Send title separately. Put every paragraph, heading, example and open question in `claim`. Context, reason and relation notes cannot carry the body. Check the returned `stored` sections, length and citation count against the intended result, including each written batch item. If absent or doubtful, read the card back with `research_get`. A preview alone proves nothing was saved. Verify any section you refer to by name.

**Repair an incorrect source.** Check each full Lean name against the file at its cited commit. A corrected paragraph can leave the old citation active. An authorized reviser can use `research_revise` with `expected_revision` and `lean_correct` when the live tool supports them. Give old and new locators as specified by `research_schema`. Confirm the erroneous entry disappeared and the correct evidence remains. This is a substantive revision. If the tool lacks correction support, report the unresolved entry precisely. Adding another citation alone does not correct it. A colleague without revision authority returns the proposed correction.

**Choose the smallest adequate change.**

| What you find | Appropriate treatment when authorized |
| --- | --- |
| The current account already covers it | Use or cite the result. Report an otherwise invisible application using [the return contract](RETURN_CONTRACT.md#use-of-an-unchanged-result). |
| An independent result, rival, objection or question | Create it with `research_record` and state its relationship to the relevant accounts. |
| A correction, narrowing or clearer formulation of the same claim | Revise the current card with `research_revise` and a reason. Preserve the argument or witness. Use `substantive=false` only for genuinely verbal changes. |
| A different claim has taken the old claim’s place | State the new claim separately. Use `supersedes` with the reason for replacement where authorized. A live rival can remain beside it. |
| The mathematics survives in a new account | Map the old parts into the new sections with `carries`. Preserve access to every surviving part. |
| An assertion contributes nothing worth keeping independently | An authorized writer can delete it with a reason. Keep any instructive failure where it does mathematical work. |

A contributor who cannot make the indicated change returns the proposal. Do not create a competing card solely to get around that limit.

## Warrant and revision

For graded records, use `formal` only where named Lean declarations establish the claim as stated under the given hypotheses. If the claim needs an interpretive bridge, give the argument and grade that claim `argued`. A proposed answer can be `conjectured`. An observation without an argument can be `remarked`. Distinguish the warrant of each part of a composed account.

Give the actual build and exact declaration. For experimental work give the pinned source, path, foundation and applicable compiler receipt. Confirm a later version preserves meaning before adding `checked_against`. A revision can lower a grade. Stronger warrant belongs in a new supported record. Never claim that an unchecked proof transfers.

A review identifies one revision. Wording changes can change that identity even when dependents stay unexposed. Changed grounds can withdraw a conclusion. Use `research_get` to inspect the resulting state. Reaffirm with `research_revise` and a reason only after actually checking the claim against its present grounds. Leave outstanding exposure visible when that work remains.

## Relations have consequences

A contributor may relate their newly recorded work to what it uses or challenges. Give the direction correctly. If the counterexample defeats a claim, the counterexample `refutes` the claim. If its proof needs a lemma, the new result `depends_on` the lemma. Give `part` when only one section is needed. A similarity suggests a comparison. A claim of `same_claim_as` needs a reason covering scope.

Changing an existing card’s grounds, removing or retyping a relation, superseding a card, or completing a carry-over can change what stands. Treat each according to its effect, including relations supplied inside a new record or batch. Permission to contribute a result never authorizes indirect retirement or rewriting of its sources.

For carry-over, the **new** account names the old card, old `part`, new `into` section and `preserves` status. For `reformulated`, state the translation and its limits. Formal `as_stated` needs a checked Lean bridge deriving the old claim from the replacement without relying on the old declaration. Use `complete=true` only on the carry-over that finishes accounting for the old card. Verify that earlier addresses reach the intended sections.

For deletion use `research_maintain` with `reason` and `delete` explaining why. A false, redundant, unproductive or unwarranted account can go without a successor. Git retains the text. Inspect exposed dependents, reopened questions, removed relations and any retired accounts restored to currency. Keep the useful counterexample. Omit commemorative cards. A card that shows `maintained` waits for the accounting under [DIGEST](../agents/cascade-archivist.md#digest). Its disposition never authorizes removal.

## When two people reach the same card

Let one participant apply a particular change. Anyone else can examine the same mathematics. If another person is already reorganizing the account, use [direct contact](COLLABORATION.md#direct-contact) where available or put the evidence in your existing return. Avoid a second implementation.

Read the current target and relevant grounds before changing them. If another contribution has arrived, compare it with the intended change. If it already suffices, finish. If it changes the decision, return the difference and its consequence. Do not overwrite the other reading or repeatedly undo each other’s work. A newly discovered objection deserves attention even when no edit is made.

Use the safeguards the operation provides. A batch preview can supply an expected head. Individual writes do not collectively guarantee an atomic replacement. Verify the result and tell the lead exactly what changed if interrupted. In A and B, leave downstream repair open when it falls outside the inquiry. In C, the Archivist traces recorded uses and the Architect checks affected constructions. They identify which claims survive and which still need a bridge. C decides the mathematical response. The person applying the change verifies the resulting uses and leaves an unsupported part visibly blocked. A flagged dependency, a suggested link or an unfinished repair creates no automatic assignment.

## While a replacement is under review

The Archivist prepares the card comparison and the Architect prepares the structural comparison from one candidate. Put both in [jury materials](COLLABORATION.md#preparing-the-materials), outside the current theory. A proposed deletion, a juror’s preference and a peer message cannot retire a card. A PRESERVE pass keeps independently valuable discoveries and openings without implementing the proposal. For a subject revision the comparison is generated and the provisional passages wait in the revision. See [when the replacement is a subject revision](COLLABORATION.md#when-the-replacement-is-a-subject-revision).

Only after C identifies what should stand may the Archivist apply that decision under ENACT. The Archivist retrieves the reviewed version, checks the current records and reports any divergence that needs fresh mathematical judgment. C need not reconstruct the list of cards or revisions.
