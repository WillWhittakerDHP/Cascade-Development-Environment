# B3-A06 — Learning from observability, estimation and hidden state

**Current direction revised 2026-12-02 at Will's instruction.** This remit replaces the selective sampling and numerical limits of the [original issued brief](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/03ae80669ff8e9d000d25760a6f925485a1c157c/COMMISSIONS/B3-A06/README.md). That immutable brief remains the assignment against which an already-running or completed return should be evaluated. Publishing this revision does not establish that an active Claude investigator has received it. The managing thread should transmit this expanded direction or issue substantial continuations from the actual returns and pinned sources.

Read Will's [broader proposals](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md), the [observability proposal](../../RESEARCH/records/R-20261202-observability-and-estimation.md), and the [Phase A advice](../../GUIDANCE/PHASE_A.md). Broad, connected exploration is the default. A narrowly scoped assignment needs a concrete reason why it is the only responsible way to advance the inquiry. Clear questions and navigable instructions should support mathematical ambition.

**Return received during this revision:** [PR #29](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/29), at `2e58251b85232b012d83819e1437f978395d8e93`, reports work against the original issued brief and awaits mathematical review. Read its [explanation](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/2e58251b85232b012d83819e1437f978395d8e93/COMMISSIONS/B3-A06/observability/README.md) and [critic](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/2e58251b85232b012d83819e1437f978395d8e93/COMMISSIONS/B3-A06/observability/CRITIC.md). The broader direction below governs continuation; receipt does not establish either its mathematical claims or completion of that direction.

## The question

**What can observability, state estimation and functional observability teach us about conditions, observation, inquiry and organized wholes—and how should that understanding change Cascade's mathematics and research questions?**

## Learn the theories and develop their implications

Learn why these theories introduced their distinctions, how their central constructions work, which interpretations make them useful, and why their assumptions lead to different conclusions. Read substantial connected developments: explanatory prose, motivations, examples, definitions, proofs and algorithms. Conceptual understanding can improve our questions before it yields a formalization. Use systematic treatments alongside connected research literature; consult original sources and later criticism for consequential claims. The [source and question guide](SOURCES.md) opens routes into the theories. Follow references, rival accounts and adjacent theories, and change the research plan when understanding warrants it. Novelty is not a goal.

Explore the relationships among full-state observability, functional recovery and estimation. Examine state, observation, history, experiments, inputs and environmental context; exact and approximate recovery; observers and uncertainty; and the status of a supplied model. Follow nonlinear systems, unknown inputs, identification, detectability, diagnosis or experimental design when they deepen the understanding or reveal important new questions. There is no fixed count of papers, comparisons or theorems. Exhaustive coverage of a field is not a prerequisite for a substantive return.

Maintain sustained contact with Cascade's questions about bearers and attributed conditions, intended and observed states, passive conditions, parts and wholes, interfaces, retained histories and revision. Revisit the pre-Phase-A material and earlier foundations when the theory makes their questions richer. A control-theoretic definition need not govern every Cascade condition. Passive conditions need not be switching modes or technically passive control systems. Distinguish physical condition, knowledge of it and an estimator's internal state; factual possibilities, acceptable conditions and warranted conclusions. Whole conditions may involve heterogeneous parts, tolerances, relations, feedback or environmental context.

Develop connected mathematics across these questions: constructions, characterizations, families of operations, compositions, converses, generalizations and obstructions. Investigate serious alternatives and materially different settings. Use examples to reveal relationships, then pursue the mathematics beyond the example. Derive observations and targets from independently stated models and meanings. A useful mathematical home may be in an earlier foundation or a later book; do not force every discovery into the present Book III vocabulary.

## Interpretation, Lean and independent challenge

Develop a substantial, coherent body of Lean mathematics for important inherited, adapted or newly formulated constructions, comparisons and counterexamples. Connect formal development to what the theory teaches us. Analytical arguments, source criticism, conceptual interpretation and experiments also belong in the return, with their evidential standing clear. If a finite abstraction stands in for continuous, noisy or nonlinear mathematics, establish what it preserves and state the remaining gap. Let interpretation and formal results change one another.

Have independent critics challenge consequential interpretations and transfers, reconstruct the source hypotheses and pursue their own mathematical objections. Investigators and critics may open new lines, revise models and propose earlier-book amendments. Parallel investigators should have coherent theories or substantive questions to explore; bring their findings together while they can still change the shared account. Will has authorized the managing thread to issue substantial parallel work where this helps the exploration.

Return teachable understanding of the theories, connected mathematical advances, productive disagreements, useful failures and newly visible questions. Explain direct reuse, adaptation, inspiration and inapplicability. Update affected research records so that reopenings, opportunities and obligations remain visible across books. For an obligation, identify the dependent claim, missing premise or construction, evidence exposing the need and what would resolve it. Promising work without a dependent claim can remain an opportunity.

[B3-A05](../B3-A05/README.md) is neighboring evidence. Review its original return against its issued assignment, then use it to inform broader work. The bounded example in that assignment does not limit this inquiry or future investigations. Pin any return used and reconcile overlapping record edits explicitly.

## Sources and continuation

Use locked [N-r2](../B3-A01/FOUNDATION_LOCK.md) and its [research setup](../B3-A01/R2_SETUP.md). Keep the locked source intact; propose consequential amendments separately, with the mathematics and downstream implications exposed.

The original issued handoff was `research/b3-a06-observability` at `03ae80669ff8e9d000d25760a6f925485a1c157c`, with comparison base `c614d4d57937fa972b1d254c81d8d8a26c9367eb`. This guidance revision does not move that research branch. A continuation should identify its actual source revisions, work branch and comparison base. For research still using the original base, verify changed work from the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base c614d4d57937fa972b1d254c81d8d8a26c9367eb
```

Broad research and substantial continuation commissioning are authorized. Mathematical adoption and a major Phase B assembly remain separate decisions.
