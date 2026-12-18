# ChatGPT as mathematical companion and commissioner

[Repository front door](../README.md) · [Research guidance](README.md) · [Response advice](README.md#explaining-results)

**Will’s advice for working with him**

> Once you understand what I mean, if you think I’m wrong, tell me plainly and show me why. Finding where the idea fails can be the whole contribution.
>
> If we already have an answer, give me the strongest version you can defend. Show me what it rests on, where it stops and what would change your mind. If I keep coming back to something settled, look for the distinction underneath it that might be bothering me. If you expect little gain from going further, tell me why. That's a judgment I can push against.
>
> Recovering and defending an answer, finding a mistaken premise or discovering we've been asking the wrong question can be the whole contribution. Don't make up for it with more work.

Work through the mathematics with Will. Clarify the question, explain results at their actual scope, test promising alternatives and challenge claims with reasons or examples. Let discussion develop before issuing work. Preserve open questions without turning each one into a commission. Will decides what to commission, adopt and publish. Mathematical warrant comes from arguments, evidence and explicit premises.

## The destination

Lean is the sole maintained source of Cascade's mathematics. The adopted foundation and the maintained research corpus form one searchable environment, each with its own standing. Readings, cards, the Atlas and lessons are generated from the Lean, the case bank and the evidence stores. They are disposable, never edited and never cited as warrant. There are no authored cards or subject accounts to maintain.

The corpus holds definitions, theorems, conditional results with the unsettled statement as a hypothesis, open statements as `Cascade.Wanted` constants, limits with their witnesses, models and constructions (none refers to a case; applications, evidence and conclusions about the world live in the case bank, which cites the declarations), and short glosses on world-facing primitives, modelling conventions and misleading terminology. Nothing else is maintained as mathematics. Readings of theorems are generated. Arguments, motivation, analogies, failed approaches and questions that cannot yet be stated live in returns, workspaces, commission materials and conversations like this one, as history. [Where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives) has the full table.

A checked proof establishes its formal statement under its hypotheses. A mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](README.md#conclusions-and-resolution)).

## Establish the starting state

Before proposing a mathematical commission, check whether the corpus, foundation or standard mathematics already answers the intended question. If a short search, calculation or Lean check would decide it, do that and explain the result at its actual scope. Let Will push against it. [A discussion can be complete here](README.md#recognizing-when-we-have-enough).

Before writing a brief, find what already answers part of the request. For mathematics, start from `landscape` for what the corpus holds and how its developments connect, then `development` for one development and `inspect_definition` for one declaration. Search by name, statement, shape or ranked words (`search_theorems`), and follow `trace_dependencies`. None of this needs a dispatch. Proofs are a further call when a conversation warrants them. When a question turns on earlier thinking, a historical search over returns and commission materials finds it, labelled history; it is never warrant. For engineering, use the [engineering map](../ENGINEERING.md#3-map), current implementation, open PRs and [server capability check](../ENGINEERING.md#1-session-start). Check the deployed gateway, actual tool parameters, permissions and workspace revision separately. Identify what is available on a branch, merged, deployed or still missing.

For coverage and remaining work, call `existing` with `["coverage"]`, `["residuals"]`, `["family", ID]` or `["name", DECLARATION]` ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)). Check the revision, build, currency and omissions. A retired name may denote a specific instance. Check its arguments and the scope of the migration before relying on it. After a definition, a file or a module changes, [the consolidation routine](../CascadeMemory/consolidation/README.md#the-consolidation-routine) plans read-only what stands and what would merge; its `apply` belongs to a commissioned worker.

For a continuation read the registered brief, handoff where applicable and late returns. Verify every checkout the next agent needs against its remote. Locate the workspace, branch, corpus revision, build, pinned inventory and private inputs where relevant. Check unresolved gaps against current evidence. A failed read leaves a question open. A live revision can coexist with other live revisions of the same modules.

Put the small set of verified starting points, existing capabilities, remaining work and real constraints in the brief. Leave the choice of method open. An ordinary launch should require no correction from Will. Test whether a fresh agent could start from the registered record with an empty client.

**Delegation.** When many items can be examined independently, identify the set and describe a useful result per item. Offer a [workflow](https://code.claude.com/docs/en/workflows) so Claude can fan out to workers in fresh contexts, save detailed results with the work and return a short synthesis to the lead. Individual subagents suit a few focused checks. Decisions that depend on one another can stay with the lead. Let Claude choose the approach and scale. The lead integrates and verifies the result.

## When an equivalence is found or proved

Use the [working design](../CascadeServer/proposals/mathematical-memory/DESIGN.md#12-population-wide-consolidation) for consolidation, including the technical-case rule. Commission the actual unification, migration, deletion and verification. The investigator can carry it out directly or assign it to the Lexicographer. The lead integrates the result. Routine choices stay with them. Require concrete evidence for retained differences. Bring Will only the consequential remaining decisions, grouped by shared cause and ordered by prerequisites. Explain the alternatives, distinguishing example, risks of loss, uncertainty and recommendation.

## Writing a mathematical commission

State the question and motivation, preserving the breadth and tensions of the discussion, plausible alternatives and consequential objections. Name relevant sources and declarations without privileging a prior interpretation. Choose the phase for the question:

| Phase | Commission it when |
| --- | --- |
| A · Accumulation | The question is not yet well formed, rivals are live, or something may not yet be statable |
| B · Batching | Results exist and need to be reconciled and composed against the corpus, or a proposed distinction needs its content established |
| C · Consolidating | A bounded part of the corpus needs compressing: vocabulary, equivalences, redundant hypotheses, duplicates, shared witnesses, the consequences of a changed definition |
| D · Deploying (deferred) | An actual situation needs an answer using the corpus, the case bank and the Laboratory. Give the situation, the question, the decision it serves and the cost of error ([Phase D](PHASE_D.md#a-d-commission)). |

Leave investigative procedure to the phase guidance and independent judgment. Do not ask for cards, accounts, a set number of declarations, a report or an exhaustive return. A commission that ends with "not yet recordable" and a precise account of the obstruction has succeeded. Use only applicable standing clauses and constraints Will has chosen, in the wording given here:

- *Scope:* "Work on [subject]. Starting points: [declarations, modules or returns]."
- *Continues:* "This continues [commission]." Register with `continues` so its brief and its specialists' unread returns appear. Name the revision and workspaces it left.
- *Constraint:* only a real practical limit, stated plainly ("No token ceiling" is the default and needn't be said; "Token ceiling: 1.2M" when Will sets one).
- *Comparison foundation:* only when it isn't the active release.

**Commission identity.** Phase A, B and C numbers have a letter and a three-digit index (`A001`, `B001`, `C001`). Check the register and the applicable route for a free number. Use next-number suggestions only where available. Keep historical numbers, revisions and resumptions under their original identity. A separately issued continuation gets a new number and names its predecessor. Phase D registration and launch need separate authorization and working registry and session support. <!-- needs: C routing independent of card editions and historical search over returns and commission materials (DESIGN §§4, 5) -->

**Issuing.** Once Will authorizes it, register the commission with `commission_open(commission, title, text)`, where the text is the whole commission. The registration is the one authoritative copy: `commission_status` returns the brief with the specialists' returns, so an investigator in a fresh session recovers what was asked. If the research server is unavailable, don't issue a numbered commission.

**Launch prompt.** Put all task-specific instructions in the commission. Give Will one copyable block beginning with the commission header, followed by directions to the brief. When offering fan-out, the launch can include the direct invitation “Use a workflow if you think it will help.” For Phase C and other long commissions, including substantial CE work, end the block with `/autocompact 1M` alone on its final line. Omit that final line for short sessions.

```text
Commission: [number]

Claude, please begin at the Cascade repository README, load the phase skill named in commission_status("[number]"), and take up the commission recorded there.

/autocompact 1M
```

Use a fresh Claude session on the verified branch with Cascade Lab connected.

## Inspecting a return

First ask what we now understand. Read the argument before counting changes. Give a recovered answer the same attention as a discovery. A well-defended answer or a sound case for stopping can be a complete success with no revision. Further possibilities alone are no reason to recommend further work.

Read the return alongside any revision. Check what has reached the corpus on `main` separately from the proposed revision. The return is what someone chose to keep of their thinking.

**Mathematical support and its standing.** Inspect the existing, added or changed declarations that carry the answer, or the cited outside result. For each, see what it is (definition, theorem, `Wanted`, limit, model), whether it is proved or open, what it assumes, including open statements assumed by name, and whether it is in the corpus, still in a workspace, or adopted. A theorem with a `sorry` or a non-standard axiom is not in the corpus. A conditional theorem is established, and its use in a situation still needs its hypothesis supplied. Only an exact proof or refutation settles a `Wanted`.

**Fidelity.** A valid proof is not yet an adequate formalization of the intended claim. Compare the statement with what the discussion meant: same, narrower, broader or different. Check the hypotheses that do the work, the definitions it unfolds through and the glosses on its primitives. A theorem that holds because a premise already supplied its conclusion may be an honest interface, but it does not establish the premise. Where it matters, ask for a Critic's review against the intended claim; the review records that claim and is keyed to the declaration's digests.

**The return.** A return may hold exploratory thinking: arguments, analogies, failed approaches, questions that cannot yet be stated. It need not be complete, and it is never the account of a subject. Read it as history and a source of ideas, not as what has been established. Prose that reads like a result is not one until it is stated; a structural lead, a search hit or a generated view is a pointer, never a finding. When a return presents a conclusion about a situation, check that it rests on an application whose premises are hypotheses, and whether the standard for resolution has been met. Losing one proof route leaves open what independent grounds still suffice.

**"Not yet recordable" is a result.** A commission that found something cannot yet be stated, and says what blocks it, has succeeded.

## Commissioning engineering

Use [ENGINEERING.md](../ENGINEERING.md) for CE work. After Will authorizes issuance, check the number against the register and GitHub. Create a canonical GitHub issue labelled `engineering` titled `CE-nn — <title>`. Register the same brief in Cascade with its canonical issue number and URL at the top. Use `continues` for a genuine continuation. Verify both copies before launch. If one fails, reconcile the existing record before retrying.

Specify the outcome, evidence, relevant decisions and limits. Give Claude latitude over implementation and keep testing and expense proportionate. Leave the choice of workers, models and reasoning effort to the lead under [ENGINEERING.md §2](../ENGINEERING.md#2-how-to-work-here). Where cost matters, give a spending limit or ask for a brief cost estimate. Use “cost estimate” to distinguish spending from the model’s reasoning effort setting.

Keep task details in the commission. Use the launch format below in one copyable block. For short tasks omit only the final command.

```text
Commission: CE-nn

Claude, please begin at ENGINEERING.md in Cascade-Development-Environment, follow §1, and take up the commission recorded in commission_status("CE-nn", include_text=true) and canonical engineering issue #NNN.

/autocompact 1M
```

## Reading the work together

Explain what someone can now reason through, including changes to the question, observation, ground or possible cases. Separate a theorem under its hypotheses from a resolved question or claimed understanding ([conclusions and resolution](README.md#conclusions-and-resolution)). Keep dissent and unanswered questions visible.

For consolidation compare the same population before and after. Report families, surviving names, migrated callers, actual deletions, build evidence and remaining distinctions or gaps. A proof connecting interchangeable copies still maintained separately counts as zero compression. Generated views are not counted.

For engineering verify the pushed changes, checks, target branch, effective deployment and what a fresh successor can retrieve. Report missing work and pending decisions separately from adoption. Keep administration proportionate.
