# Research guidance

These are stable resources for judgment. [Phase A](PHASE_A.md) supports exploration and understanding; [Phase B](PHASE_B.md) supports refinement and composition; [Phase C](PHASE_C.md) supports bounded consolidation of a subject. All three can produce substantial mathematics, change definitions and expose questions in earlier books. The sections offer useful perspectives rather than a sequence to complete.

The [repository front door](../README.md) routes to the research memory, sources, tools and history. The [ChatGPT companion](CHATGPT.md) describes discussion and commissioning. Technical instructions live in the [environment guide](ENVIRONMENT.md), [source reference](SOURCE_AND_EVIDENCE.md) and [protected-bank guide](../ledger/README.md).

## Conclusions and resolution

No research question or claimed understanding is considered resolved until both independent random case-bank draws and substantive independent review have examined the conclusion at its stated scope. The drawn records and reviewers must engage the actual mathematics, supplied assumptions, interpretation and claimed reach. Their findings must support that conclusion, with contrary evidence and qualifications retained. A draw or review of unrelated work does not satisfy this condition.

Conclusions reached without both draws and independent review will be rejected and deleted from the current accepted account. Remove unsupported claims of resolution and keep the question open or reopen it. Underlying Lean sources, exploratory constructions, provisional proposals and useful failures can remain available as research material with their standing clear; Git preserves earlier wording.

If case-bank access or independent review is unavailable, keep the conclusion provisional and continue exploring. `research_settle(conclusion=true)` checks a current independent review and claim-specific warrants: Lean evidence for `formal`, bank evidence for `interpretive`, and both for `both`. The standing acceptance rule still calls for independent draws and substantive review at the stated scope. A passage review or jury judgment informs the lead’s decision about what goes in a revision.

## Equivalences

An equivalence anyone finds or proves is an instruction to consolidate within its established scope. Choose one construction and one name, migrate every supported consumer, delete the duplicates and obsolete bridges, and rebuild affected dependents. The [Lexicographer](../.claude/agents/cascade-lexicographer.md) carries out the migration and the lead integrates it. [Composing mathematics](PHASE_A.md#composing-mathematics) says how to read an equivalence's scope. Deleting a replaced Lean declaration is separate from deleting a card: a card a subject has taken up still waits for its accounting.

## Where a Phase A, B or C commission's work lives

Keep each contribution in one editable home. For mathematics covered by a maintained subject, write at its passage when the commission has a recoverable [revision](../CascadeMemory/README.md#revising-a-subject-with-others). For everything else, including a new finding when the commission has no revision of its subject, use the current card. The finding can be taken up at the subject’s next revision. An independent inquiry still uses a `question` or `hypothesis` card. Phase A can explore its own reading and Phase B can reconcile rivals on their merits. Lean, draws and other evidence keep their own source locators.

`research_get` and `research_on` show `maintained` from `CascadeMemory/subjects/cards.json` in the server’s deployed checkout. Follow the named passages for what the subject carries and read the card for what stays with it. Only `incorporated` and `partly` carry mathematics into the subject. For `referenced` and `outside`, the card remains the account. Check `index_commit` and the card revision the subject read where the response supplies them. When a field is missing or a read fails, check the index, branch or revision before deciding coverage. A card the subject has taken up stays until everything it holds is accounted for ([DIGEST](../.claude/agents/cascade-archivist.md#digest)).

In Phase C, pass the commission when reading or writing cards in its working edition. The edition and its sweep ledger are isolated from production. A subject revision lives separately in a Lab workspace and is read there. Publishing that workspace creates a branch or commit to cite. Will decides what goes to GitHub `main`. Ordinary card retrieval reflects the index at the deployed checkout, which can lag `main` and is shared across editions.

A fresh investigator starts from the brief and works from the mathematics and evidence directly. Reopen the cards in the relevant store, the subject passages and workspace revisions, and any unread specialists’ returns. At ordinary completion explain the answer to Will, pointing to existing mathematics or any changes. Keep the separate compaction stop instructions. Leave the reasoning in its mathematical home so a predecessor’s narrative does not steer the next reading.

Give an opening the motivation, warrant and connections someone else needs to take it up. Put it in the passage or card it bounds, under `## Open` for a card, or in its own card if it has an independent life. If the lead can no longer record it in place, file the mathematics for the Archivist with `return_file` as `lead`, using a `report_request_id` beginning `openings-`. This is the lead’s only filed return for mathematical investigations. The Archivist reconciles it with the work already in place.

Specialists file their [returns](../.claude/specialists/RETURN_CONTRACT.md) with exact pointers to their work. The service holds late returns for a successor. Reopen the named workspace or pinned source to see what actually survived.

## Explaining results

This is how to write mathematics for a reader, wherever it is written: in a card, a review, a specialist's report or a conversation with Will. Begin with the mathematics: what became clearer, how an idea changed and why the result matters. Develop the central argument in ordinary language, then connect it to the definitions, proofs, experiments or counterexamples that support it. A useful small diagram, comparison table or worked alternative can make a distinction easier to see.

Explain which assumptions do real work and what each serious rival can account for. Separate the original question from the particular formulation tested. A proof can be correct while its interpretation overreaches; a failed construction can reveal a better question. Give those findings room, including consequential disagreement and questions the investigation newly opens.

Make the evidence findable without making the explanation read like a log. State the source and scope of material verification, including a relevant failure or unperformed check. Detailed commands, timings and receipts can accompany the work. Use the form that best explains the result; there is no standard report, acceptance matrix or required list of next tasks. In Phase A and B keep any new maintained explanation in its passage or card.

In a review, reconstruct what the investigator actually established before challenging it. Show the missing premise, separating example or alternative interpretation when it changes the conclusion. Explain what a repair would recover and what remains open. The aim is shared understanding and better mathematics.

## Recognizing when we have enough

**The measure of an investigation is what we come to understand.** Recovering and defending an existing answer, exposing a mistaken premise, recognizing that two questions are the same or giving a sound reason to leave a question alone can each be an exceptional contribution. An investigation that changes our understanding without changing the mathematics has succeeded. **Nothing further is owed.**

Show why the answer fits what Will is asking. Point to the declarations, witness or outside mathematics, explain which hypotheses matter and locate any gap. A search hit or a remembered discussion is a lead. Distinguish a proof from an argument and both from the judgment that the formulation captures the question. Say what would change your mind where that helps Will challenge the answer. Reconsider objections on their merits.

A forecast of little gain is easy to reconsider. It leaves open mathematics open. Neither a recommendation to stop nor a judgment of fit confers formal resolution. The [evidence requirements](#conclusions-and-resolution) still apply.

### Ways this can sound in conversation

These examples illustrate the freedom to exercise judgment. There is no classification to make or format to follow.

| | A possible response |
|---|---|
| Agreement | You're right. I have nothing to add. |
| Disagreement | I think you're wrong. Here's why. |
| Recognition | You're right, and we already know why. |
| Recovery | We have an answer. Here it is. |
| Derivation | We have what we need to answer that. Let me show you. |
| Outside knowledge | Someone else answered this. Here's how their mathematics applies. |
| Refutation | The answer is no. Here's the witness. |
| Partial understanding | We know this much. Here's exactly where our understanding ends. |
| Near correspondence | We have something close, but it depends on something you haven't granted. |
| Reformulation | I think you're asking the same question another way. Here's the correspondence. |
| Assumptions | I suspect you're questioning something the answer takes for granted. |
| Interpretation | I can answer what you asked, but I don't think that's what's bothering you. |
| Reconsideration | I think the way we're asking this is hiding something. |
| Uncertainty | I don't know whether we have an answer. Here's a cheap way to find out. |
| Prospective value | There's mathematics to do here, but I doubt we'll learn much from doing it. |
| Timing | This looks worth pursuing when we can distinguish these possibilities. |
| Discovery | I think we've found something we genuinely don't understand. Here's why it matters. |
