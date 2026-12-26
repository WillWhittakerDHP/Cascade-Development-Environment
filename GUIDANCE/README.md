# Research guidance

These are stable resources for judgment. [Phase A](PHASE_A.md) (Accumulation) supports exploration and understanding; [Phase B](PHASE_B.md) (Batching) supports development, reconciliation and composition against the corpus; [Phase C](PHASE_C.md) (Consolidating) supports maintaining and compressing the corpus; [Phase D](PHASE_D.md) (Deploying) supports worked inquiry into an actual situation. All four can produce substantial mathematics, change definitions and expose new questions. The sections offer useful perspectives rather than a sequence to complete.

Lean is the sole maintained source of Cascade's mathematics. The adopted foundation and the maintained research corpus form one searchable environment, and each keeps its own standing. Readings, the Atlas and other views are generated from the Lean, the case bank and the evidence stores. Nobody edits them, and nobody cites them as warrant.

When contemplating an addition or revision, consider what existing mathematics you can reuse, generalize, simplify or remove. Find equivalent constructions with `existing`, examine dependencies and consumers with `trace_dependencies`, and assess proposed revisions with `migrate`. A declaration may disappear without a successor. Preserve independently valuable mathematics and account for consequential losses.

The [repository front door](../README.md) routes to the sources and tools. The [ChatGPT companion](CHATGPT.md) describes discussion and commissioning. Technical instructions live in the [environment guide](ENVIRONMENT.md), [source reference](SOURCE_AND_EVIDENCE.md) and [protected-bank guide](../ledger/README.md).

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

Record one with `bank_apply(…, concludes=true, evidence=[request ids of draws])`: the first declaration it names is taken to hold of the case, and its scope is the hypotheses listed with it. The server computes its standing, and nobody asserts it. It is `provisional` until both of these hold, and then `concluded`:

- **A draw counts for it:** a completed draw or concluded sealed examination under its commission or one that commission continues, holding no case of the applied case's own family.
- **A review from another line of work stands:** `review_declaration(…, application=ID)`, by a reader who has read the application, at the declarations' present digests, with none that fails.

A changed declaration, a failing review or a replacement makes it provisional again. `bank_applications` shows the standing and what is missing. The server checks that the draws and the review exist and are independent. Whether they engage the claim stays a judgment for people.

## Responsibility for composition

A specialist can answer the assigned question while a valuable construction remains unexplored. The lead decides which opportunities to pursue within scope. Weigh the likely mathematical gain against the effort. For a consequential objection, try to recover the strongest nearby result. A counterexample can defeat one claim, a missing premise can block one route, and an inadequate search can leave the question open. Say what the evidence warrants.

Test a success as carefully. Inspect definitions, instances and structures for the target in disguise. For example, deriving H from A and a supplied proof of A → H leaves the work of producing that proof untouched. A derivation said to recover a known result can also draw on that result or on the theorem it came from, while citing the general one only in passing. `lean_check(must_not_use=[…])`, naming all of them, shows whether it does. Show how the premises can be supplied independently and which work the construction saves or makes reusable. A fresh application can demonstrate that it generates more mathematics.

A `Cascade.Wanted` names a proposition worth settling. Its mathematical standing, a specialist’s review and a decision about a commitment answer different questions. A useful idea can still be too early to state precisely.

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
| Situations, their sealed claims, exposure and examinations | The case bank |
| A result or notion from a publication | Lean, in the ordinary corpus. The publication is registered in the Library, and the module header (or a definition's docstring) says which declaration states what of it, with the edition and the place: "`Cascade.X.y` is Theorem 1 of SRC-0176 (arXiv 2012.12126v1, p. 10)"; "as reported by …" when only a secondary source was opened. |
| Whether a declaration says what the publication says | A review whose `claim_source` is the place (`review_declaration`), made by someone who has read it there. |
| Computational behaviour, and rival implementations compared | The Laboratory ([ToolBox and Bench](../CascadeLab/docs/TOOLBOX_AND_BENCH.md)), with receipts |
| Reviews: verdict, independence, scope | The review store, keyed to declaration digests |

A mathematical contribution reaches the corpus through a revision of the affected modules in a workspace of the commission. The contributor, lead or specialist, writes each declaration at its one home. No specialist is needed for an ordinary contribution. `migrate(action="assess")` computes what a change reaches, shows broken consumers and checks the result, and the check before `main` runs the same comparison. The lead settles choices within the revision and [brings it into `main`](#landing-a-revision). Two arrangements keep their established scope: the Lexicographer can execute proved-equivalence consolidation, and in Phase C the Archivist's ENACT applies exactly the settled portions of a consequential replacement. Only an exact proof or refutation settles a `Wanted`. A proof of it discharges a hypothesis that assumes it. A refutation leaves results conditional on it valid: they say what would have followed, and they stay. A proof under extra hypotheses is a conditional result, an equivalence between open statements answers neither, and a structural partial match is a lead.

### Landing a revision

There are no pull requests. When the revision is settled and `migrate(action="assess")` shows nothing broken, publish the workspace to its `lab/…` branch and call `ops_land` on the Cascade Ops connector with `repository="cascade"`, the published commit, the `main` it is based on and a message. The server turns the revision into one commit on `main` and checks it. `main` moves only when the checks pass. The call returns at once and `ops_status` follows it: a revision of Lean can take up to an hour. It is the lead's to do, without asking Will to approve or merge anything. A failed check names what broke: repair it in the workspace, publish and call it again. Without the connector or its permission to land, give the published branch and full commit in your answer and open an `engineering` issue that names them.

"Not yet recordable" is a complete and successful result. A docstring glosses a world-facing primitive's reference, a modelling convention or misleading terminology, and only where needed. A theorem or lemma takes none: its statement says what it says, and the corpus check refuses one. What a reader needs besides goes in the module header. A proof comment that helps someone follow a difficult proof is ordinary Lean craft.

**What the stores are not for.** Declarations, `Wanted` statements, comments, glosses, bank notes and Library records hold mathematics, evidence and sources. They are never containers for how someone thought. No declaration is created merely to record a relationship to existing mathematics: it is there for what it states or for what uses it.

**Work from what stands.** Research agents read the files as they are now and do not mine Git's past revisions.

Investigators think, speculate and talk freely. An investigation that ends with nothing to state is complete and owes no text. A commit on `main` says what changed; the server writes the commit messages of a workspace from the change itself.

A fresh investigator starts from the brief and works from the mathematics and evidence directly. Work already under way in the same commission is its revision, workspaces, running jobs and draws (`workspace_list(commission=…)`). A brief may also give the commission commits of `main` to read (`revisions` in `commission_status`). Lean that has not reached `main` is merged before a commission starts from it.

A [specialist's answer](../.claude/specialists/README.md#the-answer) is its final message to whoever dispatched it.

## Explaining results

This is how to write mathematics for a reader, wherever it is written: in a specialist's answer, a lesson or a conversation with Will. Begin with the mathematics: what became clearer, how an idea changed and why the result matters. Develop the central argument in ordinary language, then connect it to the declarations, experiments or counterexamples that support it. A useful small diagram, comparison table or worked alternative can make a distinction easier to see. Explain, illustrate, speculate and reason by analogy freely.

Explain which assumptions do real work and what each serious rival can account for. Separate the original question from the particular formulation tested. A proof can be correct while its interpretation overreaches; a failed construction can reveal a better question. Give those findings room, including consequential disagreement and questions the investigation newly opens.

Make the evidence findable without making the explanation read like a log. Name declarations so a reader can open them. State the source and scope of material verification, including a relevant failure or unperformed check. Use the form that best explains the result; there is no standard report, acceptance matrix or required list of next tasks.

An explanation is never a second source for the mathematics it explains. Reference views (declaration pages, development views, lists) are generated deterministically and exact. Generated teaching material makes its mathematical claims traceable to declarations, keeps interpretation and assumptions distinguishable from them, and lets a reader or reviewer discover a claim that lacks a formal ground. It is regenerated, never edited and never warrant.

In a review, reconstruct what the investigator actually established before challenging it. Show the missing premise, separating example or alternative interpretation when it changes the conclusion. Explain what a repair would recover and what remains open. The aim is shared understanding and better mathematics.

## Recognizing when we have enough

**The measure of an investigation is what we come to understand.** Recovering and defending an existing answer, exposing a mistaken premise, recognizing that two questions are the same or giving a sound reason to leave a question alone can each be an exceptional contribution. An investigation that changes our understanding without changing the mathematics has succeeded. **Nothing further is owed.**

Show why the answer fits what Will is asking. Point to the declarations, witness or outside mathematics, explain which hypotheses matter and locate any gap. A search hit is a lead. Distinguish a proof from an argument and both from the judgment that the formulation captures the question. Say what would change your mind where that helps Will challenge the answer. Reconsider objections on their merits.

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
