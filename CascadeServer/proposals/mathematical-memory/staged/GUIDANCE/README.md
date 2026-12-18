# Research guidance

These are stable resources for judgment. [Phase A](PHASE_A.md) (Accumulation) supports exploration and understanding; [Phase B](PHASE_B.md) (Batching) supports development, reconciliation and composition against the corpus; [Phase C](PHASE_C.md) (Consolidating) supports maintaining and compressing the corpus; [Phase D](PHASE_D.md) (Deploying) supports worked inquiry into an actual situation. All four can produce substantial mathematics, change definitions and expose questions in earlier work. The sections offer useful perspectives rather than a sequence to complete.

Lean is the sole maintained source of Cascade's mathematics. The adopted foundation and the maintained research corpus form one searchable environment, and each keeps its own standing. Readings, cards, the Atlas and other views are generated from the Lean, the case bank and the evidence stores. Nobody edits them, and nobody cites them as warrant.

The [repository front door](../README.md) routes to the sources, tools and history. The [ChatGPT companion](CHATGPT.md) describes discussion and commissioning. Technical instructions live in the [environment guide](ENVIRONMENT.md), [source reference](SOURCE_AND_EVIDENCE.md) and [protected-bank guide](../ledger/README.md).

## Conclusions and resolution

What settles a question depends on what kind of question it is. Let the objects, claims and evidence say what has been established. No classification step is asked of anyone.

| Question | What establishes it |
| --- | --- |
| A mathematical implication | A proof |
| Equivalence of formal definitions | A proof at the relevant scope |
| An impossibility or separation | The theorem and its witness |
| Whether a formal statement says what was intended | Fidelity: a reading of the statement against the intended claim, by someone other than its author where it matters |
| Whether a model adequately represents a class of situations | Independent random case-bank draws and substantive independent review, examining the conclusion at its stated scope. A concluded sealed examination supplies the draws, because its draws are tied to the sealed claim. |
| Whether a particular situation satisfies the modelling premises | Evidence about that situation |
| Whether an implementation executes the mathematics | Implementation verification in the Laboratory |

A purely mathematical question is resolved mathematically. Case-bank draws are not a prerequisite for a mathematical proposition, or for a question whose whole content is formal. The environment computes what is proved: a corpus declaration elaborates with no `sorry` and only the standard axioms.

Claims about the world keep every existing protection: independence, exposure, sealed examination, contrary evidence retained, stated scope and substantive review. The drawn records and reviewers must engage the actual mathematics, the premises supplied, the interpretation and the claimed reach. A draw or review of unrelated work does not count. A case used to build a witness or an application is never independent evidence for it.

A theorem about the consequences of modelling premises does not show that the premises hold in the world. A model's failure to represent a situation does not invalidate a valid theorem. Where a question mixes these concerns, settle each part on its own grounds and leave whatever remains unsettled visibly open. A claim about the world asserted without its grounds is withdrawn wherever it was made. The question stays open, and the application stays conditional, with its premises as hypotheses. If the case bank or independent review is unavailable, such a conclusion stays provisional and exploration continues. The record of a conclusion about the world is kept in the case bank's ledger, with the case entry that cites the declarations it concerns by name and digest.

## Equivalences

An equivalence anyone finds or proves is an instruction to consolidate within its established scope. Choose one construction and one name, migrate every supported consumer, delete the duplicates and obsolete bridges, and rebuild affected dependents. The investigator can carry out the migration directly or assign it to the [Lexicographer](../.claude/agents/cascade-lexicographer.md). The lead integrates it. [Composing mathematics](PHASE_A.md#composing-mathematics) says how to read an equivalence's scope.

<a id="where-a-phase-a-b-or-c-commissions-work-lives"></a>

## Where a commission's work lives

| Material | Home |
| --- | --- |
| Definitions, constructions (models included), theorems, conditional results, limits and their witnesses, glosses: mathematics only, with no reference to any case | The corpus, through the commission's revision of the affected modules |
| Empirical evidence, modelling correspondence, assessments of premises, applications and conclusions about the world | The case bank, whose entries cite the declarations by name and digest |
| Open statements the corpus should keep | A `Cascade.Wanted` constant in the corpus |
| Experiments, competing constructions, unfinished proofs, `proof_wanted`, `sorry` | The commission's workspaces, free to use and not maintained |
| Exploratory thinking someone wants kept: arguments, analogies, failed approaches, questions that cannot yet be stated | A return, if anywhere |
| Situations, their sealed claims, exposure and examinations | The case bank |
| Outside mathematics and its correspondence to ours | The Library, citing existing declarations by name and digest. A bridge in Lean only where it establishes a substantive relationship between distinct formulations. |
| Computational behaviour and implementation trials | The Laboratory, with receipts |
| Reviews and dissent | The review store, keyed to declaration digests |

A mathematical contribution reaches the corpus through a revision of the affected modules in a workspace of the commission. The contributor, lead or specialist, writes each declaration at its one home. No specialist is needed for an ordinary contribution. The revision machinery computes what a change reaches, shows broken consumers and checks the result. The lead settles choices within the revision, and bringing it into `main` follows the existing merge authority. Two arrangements keep their established scope: the Lexicographer can execute proved-equivalence consolidation, and in Phase C the Archivist's ENACT applies exactly the settled portions of a consequential replacement. <!-- needs: recording into corpus revisions of modules with base, contributors, settled portions and notes of unfinished work (DESIGN §5); Cascade.Wanted and its computed settlement (§9); conclusions recorded against declarations and the case ledger (§9); historical search over returns and commission materials (§4) -->

Only an exact proof or refutation settles a `Wanted`. A proof of it discharges a hypothesis that assumes it. A refutation leaves results conditional on it valid: they say what would have followed, and they stay. A proof under extra hypotheses is a conditional result, an equivalence between open statements answers neither, and a structural partial match is a lead.

"Not yet recordable" is a complete and successful result. A docstring glosses a world-facing primitive's reference, a modelling convention or misleading terminology, and only where needed. Readings of theorems are generated, never authored. A proof comment that helps someone follow a difficult proof is ordinary Lean craft.

A return may preserve exploratory thinking that has no place in the corpus. Nobody is obliged to make it exhaustive. It is never the established account of a subject, and it carries no maintenance, reconciliation or completeness requirement. The lead's openings return is optional, holds thinking only and is never shown to a successor. A fresh investigator starts from the brief and works from the mathematics and evidence directly: the corpus, the commission's revision and workspaces, and any unread specialists' returns.

Earlier thinking can be found by a historical search over returns and commission materials when someone asks for one. Its results are labelled history. It never answers a search for established mathematics and never runs into a fresh investigator's context by itself. Access is unchanged by the search: sealed material stays sealed and exposure is recorded. A successor investigation never receives its own predecessors' lead openings, whether it searches itself or asks a specialist to. Will, the commissioning companion where relevant, and authorized recovery and preservation work keep access to them. An unrelated inquiry may search history under the existing access, independence and exposure rules.

Specialists file their [returns](../.claude/specialists/RETURN_CONTRACT.md) with exact pointers to their work. The service holds late returns for a successor. Reopen the named workspace or pinned source to see what actually survived.

## Explaining results

This is how to write mathematics for a reader, wherever it is written: in a return, a review, a specialist's report or a conversation with Will. Begin with the mathematics: what became clearer, how an idea changed and why the result matters. Develop the central argument in ordinary language, then connect it to the declarations, experiments or counterexamples that support it. A useful small diagram, comparison table or worked alternative can make a distinction easier to see. Explain, illustrate, speculate and reason by analogy freely.

Explain which assumptions do real work and what each serious rival can account for. Separate the original question from the particular formulation tested. A proof can be correct while its interpretation overreaches; a failed construction can reveal a better question. Give those findings room, including consequential disagreement and questions the investigation newly opens.

Make the evidence findable without making the explanation read like a log. Name declarations so a reader can open them. State the source and scope of material verification, including a relevant failure or unperformed check. Use the form that best explains the result; there is no standard report, acceptance matrix or required list of next tasks.

An explanation is never a second source for the mathematics it explains. Reference views (declaration pages, development views, lists) are generated deterministically and exact. Generated teaching material makes its mathematical claims traceable to declarations, keeps interpretation and assumptions distinguishable from them, and lets a reader or reviewer discover a claim that lacks a formal ground. It is regenerated, never edited and never warrant.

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
