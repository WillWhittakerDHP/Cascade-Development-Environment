# Cascade · Destination for mathematical memory and research

**Shared design for Will, Claude and ChatGPT · 16 December 2026 · Reviewed proposal · Stage I ready to scope**

This is the working master for the reconstruction. Revise this file in place. The earlier master and mathematical memory notes in Will’s Library are reference copies. Use the draft pull request for disagreements and proposed changes. Once merged, follow this path on `main`. Keep one live specification.

**Design only.** This document grants no engineering authority. Each stage requires its own commission. Existing operating rules remain in force.

## 1. The decision in brief

Will wants a working reasoning system. An investigator should be able to take an actual situation, identify what the evidence warrants, discover what remains open, choose a useful next inquiry and revise an answer when its grounds change. A later investigator should be able to repeat that reasoning and explain its limits.

**Rebuild the mathematical memory alongside the existing deck. Adapt the surrounding environment.** Retain the working server, Lean tooling, structural instruments, case bank, Laboratory, Library, workspaces, history and recovery facilities wherever they serve. Change the representation, retrieval and editing of mathematics. Adapt the Atlas, investigator guidance and deployment work to that representation. Avoid paying for an interim renovation of the old card format if the replacement is proceeding.

| Will’s direction | Consequence |
| --- | --- |
| Keep close to reality | Judge the result by a worked inquiry, including what a mistaken answer would cost. |
| The cards should be mathematics | Established assertions need precise Lean grounds. Preserve unfinished inquiry without presenting it as established. |
| Reduce what must be independently maintained | Incorporate discoveries into coherent treatments. Generate lists and views. Remove obsolete documents from current use. |
| Minimize LLM work on the first pass | Inspect the formal population before imposing the old deck’s boundaries. Spend judgment where the machinery cannot decide. |
| Keep it reversible and affordable | Maintain a verified recovery copy on Will’s Mac, protect subsequent work, use bounded checks and learn from ordinary research. |

**Proposed defaults, open to challenge.** A maintained research corpus, one principal explanatory home per substantive declaration, shared provisional editing and three separately authorized stages. Claude has discretion over storage, packaging, APIs, indexes and algorithms. Explain material changes in cost, recoverability, mathematical meaning or everyday use before committing to them.

**Unsettled.** How much organization can be discovered automatically, which edits need independent scrutiny, and where human judgment remains essential. We can proceed with structural discovery while these questions remain open. No automatic composition of finished accounts is assumed.

[Worked inquiry](#2-a-worked-inquiry) · [Mathematical memory](#3-the-maintained-mathematics) · [Collaboration](#5-how-an-investigation-should-feel) · [Reconstruction](#6-reconstruct-from-the-mathematics) · [Recovery](#7-recovery-and-transition) · [Cost and testing](#8-cost-and-testing-limits) · [Stages](#9-three-separately-authorized-stages) · [Stage I limits](#10-stage-i-limits)

## 2. A worked inquiry

A buyer asks whether a shower can be ruled out as the source of a ceiling stain. It ran briefly with no one standing in it. The observer reported no fresh moisture below. The buyer is deciding whether it is worth arranging a follow-up.

> We saw no fresh moisture in the area we watched during the brief unloaded test. If we watched throughout and would have detected fresh moisture, we can rule out an explanation that requires us to see fresh moisture there during that test. A leak that needs weight on the base or takes longer to show up remains possible. A comparison under ordinary use could help decide what to investigate next. It would take further evidence to attribute the old stain to a particular source.

For the strict exclusion, the model must actually guarantee detection under the stated conditions. If detection is merely likely, a categorical exclusion is unwarranted. Preserve the observed report separately from the stronger claims about visibility, the presence of water and its cause.

### Six questions for a useful answer

1. What decision does the answer serve, and what are the consequences of being wrong?
2. What precisely are we asking, about which thing and at what time?
3. What was given or observed, by what means and under which conditions?
4. What connects that evidence to the proposed conclusion? Which premises have independent grounds?
5. What still fits, and which further observation could discriminate between the remaining possibilities?
6. Which conclusions must change if a ground disappears, and which remain supported independently?

These questions guide reasoning. They need no separate cards or compulsory form. The decision influences what information is sufficient for action. With unchanged evidence, question and model, a more expensive decision cannot change the logical truth of the answer.

### The practical check for Phase D and worked inquiries

Vary one thing at a time from a stated starting point. Check what moves, what survives and what becomes undecidable. Use these variations where they discriminate. Skip irrelevant or redundant runs. They can be a few rows in one example.

| Variation | Expected change | What survives |
| --- | --- | --- |
| Ask about the observation instead of the old stain | The observer can answer the narrower question. | The old cause remains unsettled. |
| Add fresh moisture during a comparable loaded test | A wholly inactive explanation cannot by itself account for the new moisture. | The first report stands. Neither the failed component nor the old cause follows. |
| Withdraw visibility during the first test | Reopen any exclusion that has lost its last sufficient support. | The report of seeing nothing remains. An independently grounded conclusion can stand. |
| Admit another possible source or simultaneous sources | Revisit uniqueness and any inference requiring an exhaustive list. | A valid local exclusion need not change. |
| Change the interpretation of the reading | If the instrument responds only above a threshold, a negative reading may permit smaller quantities. | Preserve the raw reading and recompute its implications. |
| Change the decision from arranging a follow-up to removing tile | Reassess whether the available localization is adequate and what error would cost. | The same evidence still warrants the same factual conclusions. |

Keep time explicit. The original stain, initial test, later moisture and arrival of a report may belong to different times. Examine existing support and withdrawal work, including `a27vemxb` and `pmhb26r4`, as leads. Verify scope before relying on either.

### Three distinct failures

- **Inference.** Check in Lean that a conclusion follows under its actual assumptions. Preserve counterexamples and the boundary of applicability.
- **Interpretation.** Identify the premises connecting the formal objects to the situation. In this example they include visibility, duration, detection, loading and any assumption of a single source. Seek field judgment on consequential or uncertain premises, using Will’s experience where relevant. Keep unsupported applications conditional. A disputed premise can itself become the next inquiry.
- **Implementation.** Exercise the operation in the Laboratory. Compare the result against a small case with a known answer. A correct theorem and a faithful reading can still be implemented incorrectly.

## 3. The maintained mathematics

### Three statuses

| Status | Treatment |
| --- | --- |
| Experiment | Competing constructions, temporary checks, pinned research files and unfinished work can coexist. Preserve the exact context of a result. |
| Corpus | Selected research Lean maintained in a coherent build against the adopted foundation. Available to use before adoption. Check affected material when dependencies change. |
| Foundation | Will’s deliberately adopted, versioned mathematics. Moving a result into the corpus confers no adoption. |

Start with the existing research-memory Git repository, account files in a new directory in an isolated edition, and a Lake package in a pinned, published research workspace for the corpus. Reuse the existing edition machinery, experimental index, sweep and dependency tools. Confirm isolation and durability before relying on them in Stage II. No separate repository or service is presumed.

Seed the candidate corpus with experimental declarations cited by current formal records plus their transitive dependencies. Preserve the exact cited revision and build. Group comparable revisions by repository and path, preferring the latest cited descendant that preserves the required declarations and their meaning. Keep unresolved pins visible when ancestry, names, statements or definitions conflict. A path or timestamp alone cannot establish equivalence. Distinguish the candidate inventory from successful admission to a joint build.

Test whether existing tooling can provide these statuses cheaply. A set of files that compile individually may have collisions or inconsistent assumptions when built together. A pinned old proof establishes something about its original build. Show that status until its current applicability is established.

### One home, many uses

Require exactly one principal explanatory home for each substantive public corpus declaration and every declaration embedded in the maintained accounts, including embedded foundation results. Show other foundation declarations in a generated coverage view. Missing exposition for those declarations does not block migration. Secondary uses refer to the primary home. Classify helpers, generated declarations, imported results, temporary verification and implementation infrastructure separately. Expose unowned and disputed declarations in the working edition. Never publish two competing primary homes. Transfer ownership and affected references in a single coherent change.

A result can be rendered or applied in many places. One home gives no individual exclusive authority over it. Two declarations can express the same mathematics, so statement comparisons and substantive examination still matter. Check definitions, hypotheses and callers before eliminating either.

**A home is a development.** Begin with the objects and question. Develop the construction, results, applications and demonstrated limits together. Keep a useful characterization, necessary substitution, witness, counterexample or alternative proof beside the result it clarifies. A general theorem can replace many special cases when their recovery remains clear. Remove accidental duplication, expired verification lemmas and obsolete wrappers after relevant uses are repaired.

An independent account earns its place through a distinct construction, method, coherent family or consequential mathematical distinction. A new declaration alone cannot justify creating a card. If a reader needs five accounts to work through one ordinary inference, examine whether to combine them. If a large treatment contributes no useful joint reasoning and obstructs retrieval, examine whether to split it. Neither length nor a numerical quota decides.

### Warrant and readings

Resolve formal references against the exact build, declaration, statement and relevant dependencies. Render actual Lean statements on demand. Compute formal status from checked evidence at the point of use. Allow adopted and maintained research declarations to appear together with their respective status. Avoid a single immutable grade or build for a whole document.

A changed definition can alter the meaning of an unchanged statement. Expose affected readings, results, reviews and uses. Retain the last coherent edition. Provide a route to repair or remove unsupported current claims without erasing their history.

An explanatory reading interprets its grounds and carries no automatic proof badge. The interpretation of a theorem and the warrant for applying it to a house are both examinable. When a proof covers only part of a proposed claim, incorporate that part and keep the precise residue visible. Do not give every sentence an independent identity. Use local anchors and revision information where evidence, review or a dependency requires precision.

### Example of incorporation

The existing lifts treatment `t28hjgfy`, the argument `dc49m9zp`, the formal matching work `rdkntp38` and the wording defect `sh79jsfg` illustrate different reasons material scattered. For finite selections, Hall’s condition characterizes an injection respecting the relation. A bijection also requires equal sizes. One source and two permitted targets separate them. Put the distinction, actual statements and witness together. Correct the reading that confused the two.

The test for a possible pair removes its endpoints and checks the remainder. The nonvacuous necessity test requires at least one matching and asks whether removing the edge destroys them all. Preserve any restrictions on allowed families. Check separately whether these tests have been formalized. The existence criterion alone does not certify their exposition. Keep unfinished arguments close to their subject in the investigative view. A defect in locked release prose follows its release process.

## 4. What users retrieve

| View | What belongs there |
| --- | --- |
| Mathematics | A readable development with grounded interpretations, actual results, useful examples and limits. No procedural history. |
| Investigation | The same passages with local open questions, arguments awaiting formalization, alternatives, missing premises and affected uses. A precise new problem can survive before it has a natural home. |
| Evidence and recovery | Source pins, proof checks, reviews tied to the version examined, disagreements, changes and deleted material searchable by text or declaration. |
| Generated lists | Open problems, pending formalization, uncovered declarations, changed grounds, results available for adoption and structural leads. Edit the underlying material once. |

A resolved question disappears from the live list to the extent answered. Preserve open residue. Avoid standalone summaries, tombstones, manual redirects, commissioning narratives and repeated registers. Prior art belongs in the Library, reusable cases in the case bank, instruments and implementation evidence in the Laboratory. Return mathematical discoveries to the account.

Distinguish logical dependencies, conceptual membership and reading order. Subjects may overlap. Generate the Atlas and longer readings from these structures. Add deliberate ordering or teaching where it helps. Aggregating Lean dependencies can create cycles between accounts even if declarations are acyclic. Inspect sections before inferring a circular argument. A unifying theorem deserves exposition of its own. A navigation page can be generated.

## 5. How an investigation should feel

Will chooses the phenomenon, intended use, resource limits and consequential tradeoffs. The lead keeps the original question alive, follows productive surprises and decides when more effort is worthwhile. Anyone may discover the decisive result. A specialist’s remit says what to look for, while leaving room to pursue a discovery beyond the initial assignment.

**Ordinary interaction.** Ask a question. Retrieve the relevant development at the needed resolution, its grounds and outstanding difficulties. Search by subject, declaration, statement or application. Offer a change at the passage where it belongs. Make improvement cheaper than starting another record. Show likely homes before creating a new account. For a free inquiry, show the nearest candidate homes automatically. Default to a local open item when an existing treatment suffices. Refuse an exact duplicate open item and return its location. Allow a distinct problem spanning established results even when all the declarations it mentions already have homes. Preserve the reason for a separate inquiry without requiring a survey of rejected destinations. Allow competing experiments and reviewed transfers of ownership.

| Phase | What should be easy |
| --- | --- |
| A · Accumulation | Preserve a revealing observation, new distinction or precise problem before there is any Lean or obvious home. |
| B · Batching | Work through related questions across developments, incorporate answers locally and retain meaningful rivals. |
| C · Consolidating | Begin a bounded proposed treatment empty, with full access to inherited mathematics. Reconstruct economically. Examine loss and unnecessary residue before replacing the inherited treatment. |
| D · Deploying | Use verified results and explicit interpretive premises in a concrete operation. Exercise relevant changes and withdrawals. Return newly discovered mathematical boundaries to their home. |

### Collaboration without routine transcription

Try direct contributions in a shared provisional treatment. A Critic can propose a repair and a witness. A Formalizer can generalize a construction. A Teacher can discover a simpler proof. An Architect can identify a common construction or a lost dependency. A Lexicographer can distinguish “not observed” from “absent.” The Banker and Librarian supply discriminating cases and external knowledge. The Archivist can recognize earlier mathematics that changes the answer. Invite only the perspectives a particular problem needs.

Separate contribution, judgment and enactment. Preserve independent dissent tied to what was examined. A critic who authors a repair cannot also supply its independent review where that is required. Routine editorial disagreements default to the lead. Keep the last coherent version current and the alternative recoverable. Bring Will decisions about purpose, costs, acceptable limitations and adoption. Mathematical disagreements stay explicit until the evidence resolves them.

Keep ordinary edits lightweight. Preserve the current distinction between Archivist RECORD, PRESERVE, DIGEST and ENACT while adapting their objects. At compaction, detect missing discoveries, dissent and unfinished work. For a reviewed C change, apply only the portions C settled, reconcile concurrent edits and return new conflicts for judgment. Verify the resulting destinations and uses. Ask whether any passage can disappear without loss before adding a permanent Redactor role. No standing new role is assumed.

Use the common specialist guidance when revising instructions. Keep invitations short, expose procedures only when needed and automate bookkeeping. A contributor should be able to leave the actual improvement in place without writing a second account of the work.

## 6. Reconstruct from the mathematics

**The first pass should be predominantly mechanical.** Legacy records contain valuable mathematics and demonstrate conventions we want to leave behind. Keep them available for recovery. First discover a candidate organization without using their boundaries as the answer.

1. **Inventory.** Run deterministic scripts over an authorized, pinned memory clone and read-only index snapshots. Read compact outputs instead of paging through card bodies via MCP. Pin versions, enumerate declarations, exact evidence and source locations. Distinguish adopted, experimental, unindexed, private, generated, failing and missing material. Reuse cached results. Check a useful combined slice for collisions before assuming a common build. Report scope honestly.
2. **Discover.** Count distinct source revisions separately from distinct mathematical candidates. Report repeated file revisions, ambiguous pins and unresolved citations. Preserve raw counts alongside reconciled counts. Examine objects appearing in statements separately from proof dependencies. Compare shared users, nontrivial definitions, substitutions, candidate equivalences and witnesses. Reuse existing structural tools and available search. Discount ubiquitous helpers and accidental commission namespaces.
3. **Show Will the shape.** Produce one simple Markdown or static HTML artifact at three resolutions, from an overview to candidate developments to representative declarations. Compare one structural grouping with namespace and citation groupings side by side. Show representative groupings, uncertainty, material missed and how inherited accounts agree or cut across them. No replacement accounts yet.
4. **Assemble after direction.** Generate provisional accounts from checked declarations, dependency order, suitable existing docstrings and verified links. Show missing and contested ownership. Keep history and unresolved work recoverable.
5. **Recover selectively.** Compare the old material against this structure. Recover surviving explanations, applications, arguments, separating cases, hypotheses and open questions. Prioritize material that cannot be derived from Lean. Group exceptions for review. No LLM call per declaration, card or provisional account by default.
6. **Make good work easy to imitate.** Give investigators a substantial body of consistently shaped material and some complete, varied examples. Ordinary retrieval should reinforce the new treatment. Keep legacy search explicit. Let actual use expose where further editorial work is needed.

Distinguish exact transformations from constrained candidates, heuristic groupings and genuine mathematical decisions. A shared citation, identical statement, unused declaration, carry flag or failed build cannot alone justify deletion. A record may contain several contributions with different destinations.

Check coverage mechanically where cheap. Track unresolved interpretation, unsupported conclusions, live questions and intentional losses separately. A deletion explanation is no proof of preservation. A reader must be able to recover distinctions and use the result, including across developments. Count maintained accounts, free inquiries and duplicate material together so clutter cannot disappear merely by changing its name.

## 7. Recovery and transition

**Preferred recovery.** Keep the existing production system usable while its successor is built beside it. Use isolated editions where they suffice. Check boundaries for code, databases, jobs, indexes, tools, published views and credentials. An isolated memory branch alone does not isolate the server.

**Stage I reads available recovery evidence only.** Check what the latest drill inventory covers, including retired workspaces, old `archive:sha256` vocabularies, unpublished work and the sources needed to rebuild the index. Distinguish verified coverage from assumptions. Record omissions and unavailable evidence. Do not run a new drill or require Mac access to begin discovery.

**Before risking production data**, use [the Owner’s copy and key drill](../../RECOVERY.md#the-owners-copy-and-key-drill) and the [existing Mac script](../../../scripts/owner-recovery-check.sh) on an encrypted volume. Require a `RESULT ok` within the preceding week with the expected research HEAD, atlas and retired entries. Check archive timestamps and intervening writes against the intended recovery point. Review the latest inventory and seal uncovered unique work or obtain Will’s explicit acceptance of any loss. Preserve the relevant archive stamps, refs and check output for the baseline. Avoid separate ZIP engineering.

The Mac copy accumulates archives, refreshes Git mirrors and verifies the latest archives with Will’s offline key. It holds data, not a running server. Refreshing it needs private GitHub access. Keep the offline key separate. Restoring service requires a compatible Linux host, currently Ubuntu 24.04, and the rebuild steps in the recovery guide. A successful drill only covers the material actually checked.

- Identify what changed after the snapshot. Before cutover, preserve and reconcile the intervening work, including any new work in the successor. Keep one clear destination for live edits. Avoid unnecessary dual writing.
- If the trial fails, keep using the untouched original. After cutover, preserve intervening writes before switching back or restoring affected data. Document the compatible code and data versions. Reverting a software commit alone cannot undo every migration. No destructive cleanup or retirement of production follows automatically from a successful trial.

## 8. Cost and testing limits

**Will pays for time and model use. Treat both as scarce.** The goal is a working improvement with enough evidence to use it. These limits apply to the feedback round and to future work if commissioned.

- For feedback, read this proposal and inspect only the existing facts that materially affect a recommendation. Give one concise reply. No engineering, new agents, paid investigations, test runs or elaborate estimates.
- Before a future stage, estimate the range of model effort and server work. Identify the expensive uncertainty, the cheapest useful route and any added recurring resource costs. Give dollars only when the assumptions support them. No budget has been granted here. Agree a practical spending boundary with Will when the stage is commissioned. Flag an expected overrun or major expansion **before** incurring it.
- Prefer deterministic scripts, incremental builds, existing instruments and concise exception lists. Reuse verified results. Avoid repeated context loading and unnecessary parallel sessions. No automatic per-item LLM reviews, standing panels for routine work, new test framework, double-blind pilots or comparisons of several complete implementations.
- Run cheap invariants across the whole affected population where practical. Exercise changed behavior directly. Follow applicable repository checks for actual deployments. Expand testing only for a concrete failure, uncovered high-consequence risk or explicit requirement. A failed check warrants a focused repair and recheck.
- Use the first ordinary research commissions to discover friction. Additional formal experiments need a specific decision they can change. Stop once the mechanism works at the claimed scope, material exceptions are visible and the next decision can be made. No separate retrospective report or summary cards.

| Mechanism | Sufficient initial evidence |
| --- | --- |
| Recovery | Stage I reviews available evidence. Before production risk, verify coverage and the Mac copy under §7. |
| Inventory | Reconciled counts, visible exclusions and a bounded joint-build check |
| Accounts and views | One representative edit that changes what a reader sees, a partial answer, and a check that withdrawal reaches the right dependent material |
| Migration | Cheap coverage checks plus direct inspection of consequential exceptions. Use matching for mixed evidence and relevance closure (`dkff8c3t`) for harder interpretation if useful. |
| Shared editing | An ordinary contribution and a real or small representative conflict without lost work |
| Practical use | A worked inquiry with the relevant variations from §2. Use existing cases where they suffice. |

## 9. Three separately authorized stages

| Future commission | Deliverable and stop point |
| --- | --- |
| I · Recovery review and discovery | Review existing recovery evidence and gaps. Inventory the formal material. Show proposed mathematical organization, uncertainties and costs. **Stop for Will to examine the shape before reconstruction.** |
| II · Memory reconstruction | Build the successor alongside production, incorporate the mathematics, provide useful retrieval, editing, views and Atlas access. **Stop for Will to inspect the resulting environment before transition.** |
| III · Research practice and transition | Adapt specialist guidance, shared work, Phase D and Laboratory interfaces. Reconcile new work and confirm rollback. Switch ordinary work only with Will’s authorization. Resume useful research. |

If a cheaper route achieves the same result, recommend it. Avoid unrelated infrastructure changes, renames, a general Lean cleanup or a wholesale rewrite of the Laboratory. A problem discovered in one stage does not silently enlarge the commission.

## 10. Stage I limits

- Read production only. Keep scripts, intermediate data and the generated view in an authorized workspace or private artifact. No changes to live stores, services, shared indexes, tools, published views or guidance. No card migration. Do not expose protected case material, secrets or private repository contents in public output.
- Use one lead and no subagents. The review estimate was one to three working sessions, not a spending authorization. Aim for one. Report progress, cost where available and remaining effort before expanding the agreed allowance.
- Reuse cached results. One grouping method and two simple comparisons suffice. No tuning loop, new index, Atlas engineering or model pass over the individual records.
- Try at most one small joint-build slice from a relevant subject. Report failures, incompatible pins and coverage limits. No repairs or full joint build. Where access is unavailable, state the exact gap and finish the independent work.
- Return the view and a short decision for Will. Explain which apparent structure survives removal of repeat revisions, where the groupings disagree and which uncertainty would materially change Stage II. Stop.
