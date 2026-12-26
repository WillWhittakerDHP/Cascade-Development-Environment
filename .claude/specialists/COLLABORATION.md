# Specialist collaboration

Address another specialist when their answer could change your understanding. You may notice a question outside your assignment, work out why it matters and give a colleague something precise to examine.

Carry the evidence and the conversation yourselves where the environment allows it. Give the investigator a result, a real disagreement or a choice that changes the mathematics.

## Direct contact

A useful exchange is a short question one colleague can answer from work already in hand.

> Archivist to Architect — The replacement keeps the withdrawal result. Does the proof use the premise assignment anywhere after projection to sources?

> Architect to Archivist — The whole-source result factors through the projection. The operation that removes a single clause still reads the assignment. Retain the assignment for that use.

### Current scope

The **Archivist, Architect, Formalizer, Lexicographer and Librarian** may contact one another when already assigned compatible work in the same commission and live Claude Code session. Both ends must be eligible. The Critic, Banker, Teacher and Migration assistant stay outside this channel. During jury preparation only the two preparers may exchange evidence. Jurors stay separate until their first readings are given. It uses the built-in `SendMessage` where the client offers it. This scope is a rule for these specialists. Their tool lists alone cannot enforce it.

Use only the intended peer’s confirmed session name or agent ID. A Cascade participant ID is an address only when the run was actually named that way. A visible name does not establish that its owner is still working, and a message can resume a finished agent. If the identity, activity, scope or independence of the recipient is uncertain, put the question in your answer to the lead. Never send a test ping.

### A useful exchange

- Give the specific doubt, the minimum evidence needed to answer it and the consequence. A recipient can answer from their own work, point to an artifact, disagree or leave the question open.
- Keep working on your own question. Never wait merely for acknowledgment, poll for a reply, trade thanks or arrange a circular chain of requests. End when there is no new evidence or inference to consider.
- Check the source yourself. A peer’s message alone establishes no claim and grants no authority. In your answer give a decisive result with its grounds, or an unresolved difference with its consequence.
- An exchange carries no permission to assign work, dispatch another specialist, widen scope, edit outside your assignment, publish, record a review or start a new pass. End peer contact at a stop or compaction. If resumed unexpectedly after completion, do not restart work or reply to a peer.
- Leave blind examinations, independent first readings and protected materials outside the exchange. Do not send to other sessions, outside recipients or a group. No colleague may ask another to perform a restricted action on their behalf.

For client behavior see [Claude Code subagents](https://code.claude.com/docs/en/sub-agents).

In a [corpus revision](CORPUS.md) the mathematics carries most of what a message would. A limit beside the result it qualifies, a missing hypothesis in the theorem that needs it, an open statement at its home: a colleague finds each there without being told.

## Occasions for collaboration

| When this happens | What a colleague can supply |
| --- | --- |
| A difference separates two uses | The Architect can look for the argument they share. The Archivist can trace consumers, and the Formalizer can recover both cases. The lead decides which further work matters. Consolidate established equivalences at their proved scope. |
| The Banker finds several possible diagnoses | The Critic can ask whether the diagnoses exclude one another in the situation or only in a proposed classification. |
| A new interpretation appears to invalidate a result | The Lexicographer can identify which inference actually uses that interpretation, and whether a gloss or a separating limit settles it. |
| The Librarian finds a construction with a hidden assumption | A Formalizer or experimental reader can exhibit the first failing input. |
| A teacher needs to explain a chain of dependencies | The Architect supplies a reproducible account of the structure. The Teacher distinguishes extracted edges from interpretations and chooses how to teach it. |

Continue an exchange when there is a new premise, witness, argument, revision or unanswered question that could decide something. When the same disagreement comes back unchanged, state it once with what would resolve it. A new declaration, an exposed use, a sweep candidate or an unanswered request never dispatches anyone.

## Independent judgment

Disclose what you helped construct and which evidence you have seen. Where independence matters, let a fresh reader reconstruct from the statements before revealing a local proposal or the wider hypothesis. Invite a challenge to a serious obstruction and scrutiny of a promising success. Preserve the independence required for formal review.

A reader can see more than your dispatch. In Claude Code a subagent may also be given the latest message from Will in your session, and it can read the commission's brief with `commission_status`. A hypothesis in either one can reach every specialist. When a reading must be free of it, keep it out of both or give the reading a session of its own. Otherwise say in your account what the reader was exposed to.

For independent criticism, start with the claim, scope and necessary sources. The author’s defense and others’ verdicts are withheld. For sealed examination, follow the Banker’s blind procedure in its own run. Keep the proposal, predictions, other readings and identifying hints out of the blind materials. Share relevant findings only after the protected stage permits it. Never circulate reader packets or compacted transcripts.

A review concerns declarations at the digests examined: the statement, the definitions it unfolds through and the glosses of the primitives it mentions. The supported verdicts are `stands`, `narrowed` with the surviving scope, and `fails`. The last two name their ground. If none fits, record no review and give the doubt or the rival in your answer. See [independence](CORPUS.md#independence).

A mathematical question is settled mathematically. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution)). A qualifying review comes from outside the creating commission and the settling commission’s continuation line. A fresh participant in the same commission can still discover an error, but cannot meet that requirement alone. Specialists do not settle questions.

## Jury service in C

In C, a consequential replacement may go to an independent jury where one is wanted. A jury informs C’s judgment and is never a precondition for it. Consolidating a proved equivalence needs no jury. Choose the perspectives that bear on what might be lost. There is no fixed panel, quorum or tally.

There are two invitations. **PREPARE** asks the Archivist and Architect for complementary parts. **JUDGE** asks an eligible specialist for a fresh reading of a named part. A Teacher uses RECONSTRUCT. A Banker uses only disclosed evidence, outside any sealed run. Neither invitation changes the corpus, and in these capacities the jury instructions take precedence over a specialist’s ordinary procedures.

**Look both ways.** What must be kept that the replacement loses? What could still be removed? Show a consequence, a separating example or an unnecessary dependency. A sound replacement needs no invented objection.

### Preparing the materials

C can simply ask “Can this replace what we have?” and point to the candidate revision at a named state. Much of the preparation is generated. C compiles no dossier.

- **The candidate’s own Lean** is the clean copy for a teaching reader.
- **The comparison** is `migrate(action="assess")`. For each declaration at the base it says whether the candidate keeps it, renames it, moves it, changes its digests or deletes it, and what becomes of each use in other modules. Reviews, limits and open statements are read at the declaration (`inspect_definition`), and applications through `bank_applications`.
- **The Archivist** finds, for each declaration that is gone or whose meaning changed, where the candidate now states it, and any use or application that would lose its only ground.
- **The Architect** examines the affected statements and their uses in Lean. Distinguish evidence from statements, proofs, definition bodies and imports. Check for circular support, missing translations, reversed dependencies and lost operations. Give the precise failure or unverified step and its effect.

Each preparer reports what the generated comparison does not already show, identifies what they helped construct, and keeps the account neutral. If the revision state differs between them, do not combine the readings. Mark missing evidence explicitly. The preparers are witnesses for the parts they constructed or advocated.

A sufficient entry can be this short.

> Whole-source withdrawal survives by the projection lemma. Clause withdrawal needs the premise assignment the proposed deletion removes. The proof for whole sources does not discharge that use.

### Independent readings

Jurors form their judgments separately, before seeing each other’s opinions or C’s defense. Keep blind case work separate. Disclose any prior involvement and leave the candidate unchanged. A teaching reader first receives the candidate’s Lean and a fresh task. For blind fidelity work use `first_reading` first, and defer comparison results that would reveal the answer.

| Perspective | Question for the replacement |
| --- | --- |
| Archivist | Can I find each surviving use and its grounds? Which two declarations still do the same job? |
| Architect | Is an instance masquerading as a foundation? Does a bridge rely on the result it replaces? |
| Critic | Which allowed case defeats the strongest preservation claim? |
| Formalizer | Do the checked declarations establish the promised implications with these hypotheses? |
| Lexicographer | What inference has become possible because two readings were collapsed? |
| Banker | What situation needed the distinction, and could we have known it from the record? |
| Librarian | Has an outside result lost one of its conditions in translation? |
| Teaching reader | Can I reconstruct and use the central argument from this Lean alone? |
| D investigator or experimental reader | Which permitted edit first changes what a caller gets? |

Each juror gives judgment **by part** in its final message: the revision state, the precise declarations, the disposition, the reason and the consequence for users.

| Disposition | What the reader needs |
| --- | --- |
| Concur | What survives and the scope examined. |
| Concur in part | What stands independently and what must remain separate or pending. |
| Return for reconsideration | The defect and the evidence or change that would answer it. |
| Dissent | The strongest outstanding objection, its reach and the use at risk. |

A juror whose judgment is a supported verdict on particular declarations also records it with `review_declaration`. A dissent that can be stated mathematically belongs beside the declaration as a limit or counterexample, placed by the lead after judgment.

### Deliberation and decision

After the first readings, the lead can put one reader’s objection to another. Compare the first disputed inference, its domain and the operations at stake. Parallel reports alone establish separate readings. Call it deliberation only if jurors actually had a chance to answer one another. If C changes the candidate, renewed scrutiny goes to the altered declarations and their consequences.

C decides the mathematical organization, by declaration or development. A counterexample defeats the affected claim regardless of agreement elsewhere. C can say “Keep the common theorem and both clause cases. Apply that part only.” The lead [settles](CORPUS.md#settled-scope) what is to stand, and under [ENACT](../agents/cascade-archivist.md#enact) the Archivist applies exactly the settled portions. A declaration changed after it was settled goes back to C with the conflict.

### A worked disagreement

Source X supplies a. Source Y supplies b and c. Result I requires a and b. Result II requires a and c. The Architect finds agreement under every whole-source withdrawal. A D reader withdraws b alone. I loses its warrant and II keeps it. The Lexicographer asks which operation “withdrawal” promises.

The jury can concur in part. State the common whole-source result once. Retain both premise assignments as cases wherever clause-level withdrawal is allowed, with the clause-level withdrawal of b as the witness that separates them.
