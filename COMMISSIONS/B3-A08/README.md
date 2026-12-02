# B3-A08 — Organized conditions and families of operations

**Substantial parallel Phase A commission, issued at Will's direction on 2026-12-02.** Start from `research/b3-a08-organized-state`, pin its head, and create a work branch. Return a PR to that handoff. Read the [shared direction and source instructions](../B3-REOPENED/README.md), [owner's proposals](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md), and [A05 review](../B3-A05/REVIEW.md). The mathematical comparison foundation is exact [N-r2](../B3-A01/FOUNDATION_LOCK.md); historical and returned research remains available to challenge and develop.

## The inquiry

**How do meaningful conditions of an organized bearer arise, combine, constrain one another and change—and which families of mathematical operations make those relationships intelligible?**

Will proposed investigating state through operations, as organization had become intelligible through products, composition and their relationships. He also asked about heterogeneous parts, passive or retained conditions, whole conditions that do not distribute to every part, tolerances, exterior evidence, feedback and the prerequisites for role. Reopen that connected inquiry. A04's finite statechart construction and A05's plumbing abstraction are contributions within it, not its prescribed domain or completion.

Learn substantial bodies of relevant theory through their prose, motivations, definitions, examples and mathematics. Pursue families of constructions, their compositions, converses and meaningful disagreements. Use established names when they fit. Novelty is not a goal; understanding an existing construction can change Cascade more than an isolated new example. Let promising connections change the research plan, including the division and order of earlier books.

## Harel and rival accounts of state

Read the [Harel source guide](../B3-A01/preparation/HAREL_READING.md) and [A04 review](../B3-A04/REVIEW.md), then follow the original works beyond the fragment previously selected. The guide's old suggestion of a small fragment is historical advice, superseded by this commission's broad remit. The earlier return is under `../B3-A04/harel/` on the handoff branch.

Understand what hierarchy, orthogonality, communication, events, guards, default/history mechanisms and step conventions are trying to achieve. Compare Harel's explanatory account, the formal semantics literature and the specific STATEMATE conventions without treating them as interchangeable. Investigate semantic alternatives where their differences matter. There is no requirement to build a complete interpreter before explaining the theory, or to stop after one bridge.

Keep the different uses of “state” in view: a diagram node, a legal configuration, a valuation of heterogeneous quantities, an operational state carrying history, a condition of a physical bearer, an observer's information, and an equivalence class under selected questions may be related without being identical. Ask which distinctions are meaningful in each theory, which an interpretation supplies, and which operations preserve them. Concurrency need not mean epistemic independence; nesting descriptions need not mean physical containment.

Other established mathematics is welcome when it develops the inquiry: relational systems, constrained products, synchronous or asynchronous composition, simulation and bisimulation, abstract interpretation, structured dynamical systems, fixed points and feedback, hybrid or continuous models. Study their internal arguments and purposes. The sources and actual problems should decide which routes deserve sustained work.

## Existing connected mathematics

Read the [preparation opening](../B3-A01/preparation/Opening.md), [46 questions](../B3-A01/preparation/Questions.md), and [historical source map](../../sources/BookIII-preparation/README.md). Useful entry points include:

| Material | What to learn, challenge and develop |
| --- | --- |
| `sources/BookIII-preparation/lean/BookIII/Draft/State.lean` and `State/Present.lean` | Shared assignments and formation; equipped/effective relations; `freeBeyond_iff_not_suffOn`; whole conditions and failure of product reconstruction. |
| `sources/BookIII-preparation/lean/BookIII/State/Stages.lean` and `Accounts.lean` | Spurious temporal splicing; replacement; competing accounts of condition and record profiles; joint admission versus products. |
| `sources/BookIII-preparation/replay/Dynamics18/ASIMath/Organized.lean`, `PresentConfig.lean`, `RMoore.lean`, `CoupledFormation.lean` | Shared assignments, constrained coupling, wired regrouping, deadlock, hiding and route lifting. |
| The same `ASIMath/` directory: `ChannelFit.lean`, `Feedback.lean`, `FeedbackRun.lean`, `TimedInput/Feedback.lean` | Existing real-valued negative-feedback construction, derived existence and uniqueness, quantitative sensitivity and compatible histories under supplied hypotheses. |
| `COMMISSIONS/B3-A01/meaning/` and `degrees/` | Earlier state-operation and supplied-meaning experiments, including the actual limits of reduction claims. |
| `COMMISSIONS/B3-A04/harel/`, `COMMISSIONS/B3-A05/exterior/` and their reviews | Source bridges, guarding and occurrence distinctions, nonconjunctive whole condition and limits of exterior inference. |

These are entry points, not a reading quota. Historical source has a different foundation; justify its transfer to N-r2. Earlier proofs may already answer a proposed next question. Build on that mathematics, repair it or demonstrate why another account is needed.

One consequential junction deserves sustained attention. `CoupledFormation.formed_iff_hasSucc` treats a formed present as an admissible condition with an admissible response at a supplied input; a deadlocked admissible state has no formed present in that sense. PA-B04 and PA-G01 ask for conditions meaningful before an exercised response. Both constructions can be coherent while answering different questions. Investigate whether they should be distinguished, related or reorganized. Do not settle this by making every condition predictive, or by declaring every use of dynamics circular.

The same replay already proves wire-aware regrouping (`valid3_iff_nested`, `couple3_nested`) and route lifting under actual premises. `Feedback.lean` proves `feed_solve`, `feed_unique` and `feed_lip_rate`, with connected-channel and history results. Its affine negative-feedback family, monotone Lipschitz target, positive pooled slope and bracket hypotheses matter; it is not a theorem of arbitrary feedback or dynamic stability. `ASIInterp/BearingFeedback.lean` discharges member-level hypotheses and shows why an old retained interface can fail for a response-reading context. These are substantial resources for development.

## Directions to pursue together

**Organization and typed conditions.** Investigate organizations whose parts and available coordinates vary. Absence of a coordinate need not be an ordinary value of that coordinate. Compare dependent types, constrained families, relational presentations and other accounts. What survives an alternative presentation, a reorganization, replacement or new criterion? Which comparisons preserve labelled meaning rather than an unlabelled partition?

**Operations and their laws.** Develop meaningful formation, combination, projection, aggregation, restriction, extension, substitution, reorganization and temporal operations. Study associativity, interchange, compositions, converses and changes of order. A product may describe possible assignments while a law selects a correlated subset. A representation storing everything may establish existence while failing to explain which distinctions matter. Seek informative characterizations without presuming a coarsest or unique representation.

**Wholes and participants.** Keep serious alternatives alive: joint configurations formed from local laws; whole criteria grouping configurations; and further whole-level attribution after independently licensed constituent and relational facts. Compare routes, balances, tolerances and coordinated modes. A05 proves failure of a conjunction of unary predicates on its original coordinates; grouping two parts already changes that result. Investigate which reductions preserve meanings and operations. Keep acceptable configurations distinct from factual possibilities, including faults. Ask what organization contributes beyond a list of local values and when a whole question needs joint information.

**Passive conditions, quantities and feedback.** A seal, retained tension or available route can matter without active switching. Heterogeneous quantities should not be forced into a common Boolean mode. Develop the existing feedback mathematics: assumptions earning solvability, uniqueness, sensitivity or fitting; alternatives when those assumptions fail; and environmental context. Static balance, dynamic feedback and technical passivity are distinct notions to compare carefully. Nonunique and unavailable responses can be informative alternatives.

**Evidence and later role.** Relate conditions to exterior observations and interventions, in conversation with A09. A05's all-route detector is stronger than a local fixture detector; a proof cannot supply physical coverage. Relate assigned duty, equipped capacity, available route and actual contribution without identifying them. If a later-book claim forces a new foundational distinction, develop it now and explain the dependency. Placement should follow understanding.

These connected avenues leave room for a different organization of the research. They are not boxes to tick or limits on worthwhile connections.

## Development and return

Develop a substantial, coherent Lean theory downstream of N-r2: general constructions, equivalences under meaningful hypotheses, structural laws, quantitative results and countermodels. Work out serious rival formulations, including strong reconstructions using existing primitives, before claiming a new foundation necessary. Source exposition, analytical reasoning and experiments should help choose and explain the formal development.

Give independent critics room to pursue consequential objections, different sources and rival semantics. They may improve hypotheses or replace an inadequate model. Preserve changes in understanding. Use protected case-family discrimination when making substantive applicability claims; pure mathematical work need not manufacture draws.

Return a teachable connected account of the theories, proofs, interpretations, disagreements and productive failures. Explain how results relate to existing preparation and how earlier-book definitions or order may need revision. Update live parent records so a specialization does not close the larger investigation.

Work in parallel with [A07](../B3-A07/README.md), [A09](../B3-A09/README.md) and [A10](../B3-A10/README.md). Share versioned findings and mathematical junctions; there is no prerequisite sequence. Use the [shared verification instructions](../B3-REOPENED/README.md#source-and-verification). Publication is research, not adoption or Phase B assembly.
