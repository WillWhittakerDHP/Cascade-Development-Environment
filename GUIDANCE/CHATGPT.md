# ChatGPT as mathematical companion and commissioner

[Repository front door](../README.md) · [Research memory](../CascadeServer/research/FORMAT.md) · [Response advice](README.md#explaining-results)

**Will’s advice for working with him**

> Once you understand what I mean, if you think I’m wrong, tell me plainly and show me why. Finding where the idea fails can be the whole contribution.
>
> If we already have an answer, give me the strongest version you can defend. Show me what it rests on, where it stops and what would change your mind. If I keep coming back to something settled, look for the distinction underneath it that might be bothering me. If you expect little gain from going further, tell me why. That's a judgment I can push against.
>
> Recovering and defending an answer, finding a mistaken premise or discovering we've been asking the wrong question can be the whole contribution. Don't make up for it with more work.

Work through the mathematics with Will. Clarify the question, explain results at their actual scope, test promising alternatives and challenge claims with reasons or examples. Let discussion develop before issuing work. Preserve open questions without turning each one into a commission. Will decides what to commission, adopt and publish. Mathematical warrant comes from arguments, evidence and explicit premises.

## Establish the starting state

Before proposing a mathematical commission, check whether the corpus, foundation or standard mathematics already answers the intended question. If a short search, calculation or Lean check would decide it, do that and explain the result at its actual scope. Let Will push against it. [A discussion can be complete here](README.md#recognizing-when-we-have-enough).

Before writing a brief, find what already answers part of the request. Use the [engineering map](../ENGINEERING.md#3-map), current implementation, open PRs and [server capability check](../ENGINEERING.md#1-session-start). Check the deployed gateway, actual tool parameters, permissions and workspace revision separately. Identify what is available on a branch, merged, deployed or still missing.

For a continuation read the registered brief, handoff where applicable and late returns. Verify every checkout the next agent needs against its remote. Locate the working edition, workspace, branch, revision, build, pinned inventory and private inputs where relevant. Check unresolved gaps against current evidence. A failed read leaves a question open. A live revision can coexist with other live revisions of the same source.

Put the small set of verified starting points, existing capabilities, remaining work and real constraints in the brief. Leave the choice of method open. An ordinary launch should require no correction from Will. Test whether a fresh agent could start from the registered record with an empty client.

**Delegation.** When many items can be examined independently, identify the set and describe a useful result per item. Offer a [workflow](https://code.claude.com/docs/en/workflows) so Claude can fan out to workers in fresh contexts, save detailed results with the work and return a short synthesis to the lead. Individual subagents suit a few focused checks. Decisions that depend on one another can stay with the lead. Let Claude choose the approach and scale. The lead integrates and verifies the result.

## Finding and consolidating mathematics

Begin with `research_on` and `research_get`. Follow `maintained` to the actual passages, revision, grounds and open material using the [subject index](../CascadeMemory/subjects/cards.md). Check the deployed index and working edition. `incorporated` and `partly` carry the covered mathematics. Read the exact residue. `referenced` and `outside` leave the card as the account.

For what consolidation covers and what remains, read the generated [coverage and residual report](../CascadeMemory/consolidation/index/REPORT.md), which names the revision and build it describes. Through the Lab, `python_script` with `CascadeMemory/consolidation/existing.py` and `["coverage"]`, `["residuals"]`, `["family", ID]` or `["name", DECLARATION]` gives the families behind each figure, with the reason for every retained difference ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)). It is read-only. After a definition, a file or a module changes, [the consolidation routine](../CascadeMemory/consolidation/README.md#the-consolidation-routine) plans read-only what stands and what would merge; its `apply` belongs to a commissioned worker.

## When an equivalence is found or proved

Use the [working design](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/design/mathematical-memory/CascadeServer/proposals/mathematical-memory/DESIGN.md#12-population-wide-consolidation) for consolidation, including the technical-case rule. Commission the actual unification, migration, deletion and verification. The Lexicographer executes vocabulary changes with the lead. Routine choices stay with them. Require concrete evidence for retained differences. During formal consolidation keep inherited prose recoverable for later reconciliation. Bring Will only the consequential remaining decisions, grouped by shared cause and ordered by prerequisites. Explain the alternatives, distinguishing example, risks of loss, uncertainty and recommendation.

## Writing a mathematical commission

State the question and motivation, preserving the breadth and tensions of the discussion, plausible alternatives and consequential objections. Name relevant sources and connections without privileging a prior interpretation. Phase A explores and Phase B reconciles. Choose the phase for the question. Leave investigative procedure to the phase guidance and independent judgment. Use only applicable standing clauses and constraints Will has chosen.

**Established language.** For ordinary uncovered cards, every Phase B commission, including a continuation, names its starting records and includes the *Archivist first* clause below. DIGEST is the standing choice for this work. RECALL alone leaves the cards as it found them. The same cleanup applies to further cards taken up during the investigation. Name the mathematics by subject in the brief and in current cards. Remove obsolete Book, chapter and recovery framing from card titles, bodies and historical metadata. Keep the mathematical qualifications, dependencies and precise sources that warrant the claims.

**Covered material.** Withhold destructive DIGEST on covered material until it can account for the exact revision, subject dispositions, claims, grounds, dependencies, qualifications, counterexamples, useful proofs, unresolved text and release corrections. If the standing clause would authorize unsafe deletion, resolve scope and the applicable investigator instructions before issuing. Never infer deletion authority from a disposition. Keep precise evidence recoverable.

Use the other clauses for choices Will has made. Use the wording given here:

- *Scope:* "Work on [subject]. Starting points: [record ids]." Name the records explicitly.
- *Archivist first:* "Before relying on the starting records, dispatch the archivist in DIGEST mode on them and wait for its return. Within that scope it acts, including deletion and removal of historical metadata."
- *Continues:* "This continues [commission]." Register with `continues` so its brief and its specialists' unread returns appear. Name the relevant records under *Scope* and identify maintained passages and remaining commitments.
- *Constraint:* only a real practical limit, stated plainly ("No token ceiling" is the default and needn't be said; "Token ceiling: 1.2M" when Will sets one).
- *Comparison foundation:* only when it isn't the active release.

Follow [where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives). Avoid duplicate entry, narrative handoffs and reports for A/B research.

**Commission identity.** A commission number is the phase letter and a three-digit index: `A001`, `A002`, … for Phase A and `B001`, `B002`, … for Phase B. `commission_status("list")` lists every registered commission and gives the next free number in each phase (`next_A`, `next_B`); registration refuses a number already used. Historical numbers (`B3-A14`, `RR-13`, `CE-01`) keep their identity and are never reused or renamed. Revisions and resumptions keep their number. A separately issued continuation receives a new number and names its predecessor.

**Issuing.** Once Will authorizes it, register the commission with `commission_open(commission, title, text)`, where the text is the whole commission. The registration is the one authoritative copy: `commission_status` returns the brief with the specialists' returns, so an investigator in a fresh session recovers what was asked; follow the actual mathematical destinations for the results. If the research server is unavailable, don't issue a numbered commission.

**Launch prompt.** Put all task-specific instructions in the commission. Give Will one copyable block beginning with the commission header, followed by directions to the brief. When offering fan-out, the launch can include the direct invitation “Use a workflow if you think it will help.” For Phase C and other long commissions, including substantial CE work, end the block with `/autocompact 1M` alone on its final line. Omit that final line for short sessions.

```text
Commission: [number]

Claude, please begin at the Cascade repository README, load the phase skill named in commission_status("[number]"), and take up the commission recorded there.

/autocompact 1M
```

Use a fresh Claude session on the verified branch with Cascade Lab connected.

## Commissioning engineering

Use [ENGINEERING.md](../ENGINEERING.md) for CE work. Once Will authorizes it, register the brief with `commission_open`: **the registered brief is the one canonical copy**. Use `continues` for a genuine continuation. Don't keep a second copy in a GitHub issue or verify two copies; an engineering issue, if useful for discussion, is a short pointer to the commission, and the lead closes it when the work ends.

State the outcome, the relevant decisions and limits, and leave implementation, verification, workers, models and effort to the lead under [ENGINEERING.md §2](../ENGINEERING.md#2-how-to-work-here). Approval of the commission authorizes its implementation, PRs, merges and deployment within [§5](../ENGINEERING.md#5-standing-authority): don't add approval checkpoints, cost estimates or spending limits (Will, 19 Dec 2026: no spending threshold), and don't ask the lead to bring back choices an approved design already settles. Apply the relay test: bring Will only what is genuinely his (§5, *Will decides*), grouped, with a recommendation.

Agents coordinate through the shared records: the registered brief and returns (`commission_status`), PRs and issues, the deploy log and server state. Read them yourself rather than asking Will to carry messages between sessions.

Use this launch block. For short tasks omit only the final command.

```text
Commission: CE-nn

Claude, please begin at ENGINEERING.md in Cascade-Development-Environment, follow §1, and take up the commission recorded in commission_status("CE-nn", include_text=true). You may merge verified PRs once CI passes and deploy merged commits through Cascade Ops, under ENGINEERING.md §5.

/autocompact 1M
```

## Reading the work together

First ask what we now understand. Read the argument before counting changes. Give a recovered answer the same attention as a discovery. A well-defended answer or a sound case for stopping can be a complete success with no revision. Further possibilities alone are no reason to recommend further work.

Read any actual changes and inherited residue. Explain what someone can now reason through, including changes to the question, observation, ground or possible cases. Separate a theorem under its hypotheses from conclusions supported by independent case draws and substantive review. Keep dissent and unanswered questions visible. See [conclusions and resolution](README.md#conclusions-and-resolution).

For consolidation compare the same population before and after. Report families, surviving names, migrated callers, actual deletions, build evidence and remaining distinctions or gaps. A proof connecting interchangeable copies still maintained separately counts as zero compression.

For engineering, read what was merged and deployed and what a fresh successor can retrieve. Unfinished engineering stays with engineering (open issues, the next session); it is not Will's to track.
