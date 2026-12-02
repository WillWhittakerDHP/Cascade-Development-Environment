# B3-A06 — Observability, estimation and questions about hidden state

**Issued 2026-12-02 at Will's request, in parallel with B3-A05.** Start from `research/b3-a06-observability`, pin its commit, and create a work branch; return a PR targeting that handoff. Shared research base: `c614d4d57937fa972b1d254c81d8d8a26c9367eb`. Use locked [N-r2](../B3-A01/FOUNDATION_LOCK.md), its [research setup](../B3-A01/R2_SETUP.md), and the [Phase A advice](../../GUIDANCE/PHASE_A.md).

## The question

**What can established observability, state-estimation and functional-observability mathematics contribute to Cascade's questions about hidden conditions and organized wholes—and what further questions or obligations does that comparison reveal?**

Will requests a real mathematical dive: results we can use directly, constructions we can adapt, productive inspiration, and questions whose answers later books may need. Read his [proposal](../../RESEARCH/records/R-20261202-observability-and-estimation.md). Novelty is not a goal.

## Investigate the mathematics

Build a selective map from primary sources, then pursue two or three consequential comparisons in depth. The [source and question guide](SOURCES.md) provides starting points, including later challenges to published criteria; follow stronger leads when warranted. Reconstruct the definitions, hypotheses, operations and conclusions of results you actually use. Pin source versions and distinguish competing meanings. A bibliography or a vocabulary crosswalk alone is not a sufficient return.

Give full-state observability, functional recovery and state estimation their own mathematical jobs. Examine what changes between a snapshot and an observation history; a known model and uncertain laws or parameters; exact recovery, convergent estimation, bounded uncertainty and probabilistic estimation. Investigate a nonlinear or other boundary of the linear setting far enough to establish what cannot simply be transferred. Depth should follow mathematical relevance, not equal coverage of every method.

Compare actual capabilities with existing inquiry, sufficiency and interface results. What does the external theory construct, decide, preserve or bound that our general statements do not themselves provide? A checkable recovery criterion, a recursive update of possible answers, a justified compressed record, or a separating example could be substantial. Derive observations and targets from independently stated models and meanings. Explore compositions and failed converses where they expose the needed supply. A selected whole criterion may be settled while constituent values remain open.

Preserve the differences between physical condition, knowledge of it, and an estimator's internal state; between factual possibilities and acceptable conditions; and between exact identifiability and reliable inference under imperfect observations. A control-theoretic state model is available for investigation, not a definition imposed on every Cascade state. Passive conditions need not be switching modes or technically passive control systems. Whole questions may involve heterogeneous parts, tolerances, relations or environmental context.

## Evidence and useful return

Return an intelligible mathematical map and a few worked comparisons, explaining direct reuse, required adaptation, useful inspiration, and inapplicability separately. Give at least one substantive Lean-checked bridge or scoped obstruction against N-r2, with decisive positive or adverse examples as appropriate. State what an executable finite model establishes and what remains to justify a continuous, noisy or nonlinear claim; a surrogate does not automatically verify the source theorem. Analytical and source-based results can accompany the formal core. A failed transfer is valuable.

Have an independent critic reconstruct and challenge a consequential translation and its source hypotheses. Investigator and critic may revise the model, follow unexpected mathematics and propose earlier-book foundations. Keep locked sources unchanged.

Update the few affected research records. For each proposed later-book obligation, identify the dependent claim, missing premise or construction, evidence exposing the need, and what would resolve it. Keep promising optional work as opportunities. Suggest its mathematical home without forcing it into Book III or assigning an unsupported book number.

[B3-A05](../B3-A05/README.md) remains an independent focused experiment. Neither commission waits for the other. Identify findings useful to it; pin any later return you use and reconcile overlapping record edits explicitly. This commission authorizes research, not mathematical adoption or a major Phase B assembly.

Verify changed research from the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base c614d4d57937fa972b1d254c81d8d8a26c9367eb
```
