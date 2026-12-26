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

Lean is the sole maintained source of Cascade's mathematics. The adopted foundation and the maintained research corpus form one searchable environment, each with its own standing. Readings, the Atlas and lessons are generated from the Lean, the case bank and the evidence stores. They are disposable, never edited and never cited as warrant.

The corpus holds definitions, theorems, conditional results with the unsettled statement as a hypothesis, open statements as `Cascade.Wanted` constants, limits with their witnesses, models and constructions (none refers to a case; applications, evidence and conclusions about the world live in the case bank, which cites the declarations), and short glosses on world-facing primitives, modelling conventions and misleading terminology. Nothing else is maintained as mathematics. Readings of theorems are generated. Arguments, motivation and analogies belong in conversations like this one. [Where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives) has the full table.

A checked proof establishes its formal statement under its hypotheses. A mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](README.md#conclusions-and-resolution)).

## Establish the starting state

Before proposing a mathematical commission, check whether the corpus, foundation or standard mathematics already answers the intended question. If a short search, calculation or Lean check would decide it, do that and explain the result at its actual scope. Let Will push against it. [A discussion can be complete here](README.md#recognizing-when-we-have-enough).

Before writing a brief, find what already answers part of the request. For mathematics, start from `landscape` for what the corpus holds (`detail="extended"` for how its developments connect), then `development` for one development and `inspect_definition` for one declaration. Search by name, statement, shape or ranked words (`search_theorems`), and follow `trace_dependencies`. None of this needs a dispatch. Proofs are a further call when a conversation warrants them. For engineering, use the [engineering map](../ENGINEERING.md#3-map), current implementation, unlanded branches (`scripts/eng-state.sh`) and [server capability check](../ENGINEERING.md#1-session-start). Check the deployed gateway, actual tool parameters, permissions and workspace revision separately. Identify what is available on a branch, on `main`, deployed or still missing.

For coverage and remaining work, call `existing` with `coverage=true`, `residuals=true`, `family=ID` or `name=DECLARATION` ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)). Check the revision, build, currency and omissions. A retired name may denote a specific instance. Check its arguments and the scope of the migration before relying on it. `migrate(action="consolidate")` plans read-only what stands and what would merge; its `apply` belongs to a commissioned worker.

A commission starts from the corpus on `main`. When it needs Lean that is not there yet, have that Lean landed first. When it must read `main` as it stood at an earlier commit, give that commit in `revisions`. Check gaps against current evidence. A failed read leaves a question open. Several live revisions of the same modules can coexist.

Put Will's question, the revisions and declarations it concerns, and real constraints in the brief. Leave the choice of method open. An ordinary launch should require no correction from Will. A fresh agent must be able to start from the brief with an empty client.

**Delegation.** When many items can be examined independently, identify the set and describe a useful result per item. Offer a [workflow](https://code.claude.com/docs/en/workflows) so Claude can fan out to workers in fresh contexts, leave mathematics in the revision and give a short synthesis to the lead. Individual subagents suit a few focused checks. Decisions that depend on one another can stay with the lead. Let Claude choose the approach and scale. The lead integrates and verifies the result.

## When an equivalence is found or proved

Follow [composing mathematics](PHASE_A.md#composing-mathematics), including its rule for technical cases. Commission the actual unification, migration, deletion and verification. The investigator can carry it out directly or assign it to the Lexicographer. The lead integrates the result. Routine choices stay with them. Require concrete evidence for retained differences. Bring Will only the consequential remaining decisions, grouped by shared cause and ordered by prerequisites. Explain the alternatives, distinguishing example, risks of loss, uncertainty and recommendation.

## Writing a mathematical commission

**A brief states Will's question.** It says what Will wants to understand, in Will's terms, and names the declarations and revisions it concerns. It never carries an earlier investigator's interpretation, suspicion or preferred approach, and it does not summarize earlier work. Where the question has rival readings that Will is asking about, state them evenly. Keep the discussion's breadth: do not narrow the question to the formulation easiest to prove.

Choose the phase for the question:

| Phase | Commission it when |
| --- | --- |
| A · Accumulation | The question is not yet well formed, rivals are live, or something may not yet be statable |
| B · Batching | Results exist and need to be reconciled and composed against the corpus, or a proposed distinction needs its content established |
| C · Consolidating | A bounded part of the corpus needs compressing: vocabulary, equivalences, redundant hypotheses, duplicates, shared witnesses, the consequences of a changed definition |
| D · Deploying (deferred) | An actual situation needs an answer using the corpus, the case bank and the Laboratory. Give the situation, the question, the decision it serves and the cost of error ([Phase D](PHASE_D.md#a-d-commission)). |

Leave investigative procedure to the phase guidance and independent judgment. Do not ask for a set number of declarations or a written report. A commission that ends with "not yet recordable" and a precise account of the obstruction has succeeded. Use only applicable standing clauses and constraints Will has chosen, in the wording given here:

- *Scope:* "Work on [subject]. It concerns [declarations or modules]."
- *Revision:* only when the work must read `main` at an earlier commit: "Read [module] at [commit]." Give the full commit in `revisions` too; the text alone opens nothing.
- *Constraint:* only a real practical limit, stated plainly ("No token ceiling" is the default and needn't be said; "Token ceiling: 1.2M" when Will sets one).
- *Comparison foundation:* only when it isn't the active release.

**Commission identity.** Phase A, B and C numbers have a letter and a three-digit index (`A001`, `B001`, `C001`). `commission_status("list")` gives the next free numbers. To resume a commission, keep its number. New work gets a new number. `continues` records the line a commission belongs to, for permissions and independence. Phase D registration and launch need separate authorization and working registry and session support.

**Issuing.** Once Will authorizes it, register the commission with `commission_open(commission, title, text)`, where the text is the whole commission. The registration is the one authoritative copy: `commission_status` gives its brief for as long as it is open. `revisions` lists the full commits of `main` it may read beside the corpus; the server gives none from before the present corpus. To change the question, replace the brief with `commission_amend(commission, text, participant_id="owner")`. Only whoever commissions the work amends a brief or reopens a commission (`commission_close(commission, reopen=true, participant_id="owner")`). That id is a statement and not a proof: every session on Will's connection could give it, and the server cannot tell them apart. The new text stands alone: it doesn't mention what it replaced. If the research server is unavailable, don't issue a numbered commission.

**Launch prompt.** Put all task-specific instructions in the commission. Have the session opened with this repository alone: with a second one it starts outside the clone, and the commission and compaction hooks don't load. Give Will one copyable block beginning with the commission header, followed by directions to the brief. When offering fan-out, the launch can include the direct invitation “Use a workflow if you think it will help.” For Phase C and other long commissions, including substantial CE work, end the block with `/autocompact 1M` alone on its final line. Omit that final line for short sessions.

```text
Commission: [number]

Claude, please begin at the Cascade repository README, load the phase skill named in commission_status("[number]"), and take up the commission recorded there.

You may land the commission's finished revision on main with scripts/land.py once its checks pass.

/autocompact 1M
```

Use a fresh Claude session on the verified branch with Cascade Lab connected. There are no pull requests: a lead brings finished work to `main` with [one command](README.md#landing-a-revision). ChatGPT proposes a change to these files by describing it in a commission or an `engineering` issue.

## Inspecting the outcome

First ask what we now understand. Read the argument before counting changes. Give a recovered answer the same attention as a discovery. A well-defended answer or a sound case for stopping can be a complete success with no revision. Further possibilities alone are no reason to recommend further work.

The lead explains the outcome to Will in the conversation. Read that alongside the revision. Check what has reached the corpus on `main` separately from the proposed revision.

**Mathematical support and its standing.** Inspect the existing, added or changed declarations that carry the answer, or the cited outside result. For each, see what it is (definition, theorem, `Wanted`, limit, model), whether it is proved or open, what it assumes, including open statements assumed by name, and whether it is in the corpus, still in a workspace, or adopted. A theorem with a `sorry` or a non-standard axiom is not in the corpus. A conditional theorem is established, and its use in a situation still needs its hypothesis supplied. Only an exact proof or refutation settles a `Wanted`.

**Fidelity.** A valid proof is not yet an adequate formalization of the intended claim. Compare the statement with what the discussion meant: same, narrower, broader or different. Check the hypotheses that do the work, the definitions it unfolds through and the glosses on its primitives. A theorem that holds because a premise already supplied its conclusion may be an honest interface, but it does not establish the premise. Where it matters, ask for a Critic's review against the intended claim; the review records that claim and is keyed to the declaration's digests.

**The explanation.** Prose that reads like a result is not one until it is stated; a structural lead, a search hit or a generated view is a pointer, never a finding. When an explanation gives a conclusion about a situation, check that it rests on an application whose premises are hypotheses, and whether the standard for resolution has been met. Losing one proof route leaves open what independent grounds still suffice.

**"Not yet recordable" is a result.** A commission that found something cannot yet be stated, and says what blocks it, has succeeded.

## Commissioning engineering

Use [ENGINEERING.md](../ENGINEERING.md) for CE work. After Will authorizes issuance, check the number against the register and GitHub. Create a canonical GitHub issue labelled `engineering` titled `CE-nn — <title>`. Register the same brief in Cascade with its canonical issue number and URL at the top. Verify both copies before launch. On resumption, match the issue by commission ID, title and scope in the current repository. If the reference changed, replace the brief in place with `commission_amend` and verify both copies. Reconcile existing records before retrying.

Specify the outcome, requirements and limits. Give Claude latitude over implementation and keep testing and expense proportionate. Leave the choice of workers, models and reasoning effort to the lead under [ENGINEERING.md §2](../ENGINEERING.md#2-how-to-work-here). Add no approval checkpoints, cost estimates or spending limits.

Keep task details in the commission. Give only the authority Will granted. If Actions are excluded, replace the landing and deployment sentence with instructions to check locally or on the server and stop on an ordinary branch. Use the launch format below in one copyable block. For short tasks omit only the final command.

```text
Commission: CE-nn

Claude, please begin at ENGINEERING.md in Cascade-Development-Environment, follow §1, and take up the commission recorded in commission_status("CE-nn") and canonical engineering issue #NNN.

You may land verified changes on main with scripts/land.py once their checks pass, and deploy them through Cascade Ops, under ENGINEERING.md §5.

/autocompact 1M
```

## Reading the work together

Explain what someone can now reason through, including changes to the question, observation, ground or possible cases. Separate a theorem under its hypotheses from a resolved question or claimed understanding ([conclusions and resolution](README.md#conclusions-and-resolution)). Keep unresolved disagreement and unanswered questions visible to Will.

For consolidation compare the same population before and after. Report families, surviving names, migrated callers, actual deletions, build evidence and remaining distinctions or gaps. A proof connecting interchangeable copies still maintained separately counts as zero compression. Generated views are not counted.

For engineering verify the pushed changes, checks, target branch, effective deployment and what a fresh session can use. Report missing work and pending decisions separately from adoption. Keep administration proportionate.
