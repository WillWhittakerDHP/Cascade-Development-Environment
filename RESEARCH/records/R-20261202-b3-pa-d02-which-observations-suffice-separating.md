+++
id = "R-20261202-b3-pa-d02-which-observations-suffice-separating"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III preparation OPPORTUNITIES_AND_OBLIGATIONS.md, SHA-256 7cfe5b1c…100a, PA-D02; COMMISSIONS/B3-A01/preparation/Questions.md#pa-d02", "B3-A09 return 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd, COMMISSIONS/B3-A09/inquiry; COMMISSIONS/B3-A09/REVIEW.md"]
aliases = ["BookIII:PA-D02"]
requires = ["R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Which observations suffice, and how can they be obtained?

Given feasible observations, which collections separate all live cases with different answers? Are any observations indispensable, or do different sufficient collections exist? What should count as progress among still-open referent, organization or state questions? These [original questions](../../COMMISSIONS/B3-A01/preparation/Questions.md#pa-d02) concern both informational separation and the means of obtaining it.

## Sufficient sets and informational order

For a finite catalogue, a sought characterization represents sufficient sets as transversals of the observation sets separating answer-disagreeing case pairs. Indispensable observations would occur in every minimal sufficient set. The organization-indexed formulation remains open.

A three-case discriminator has answers yes, no, yes. One observation splits `{1} | {2,3}`, another `{1,2} | {3}`; neither suffices alone, but both do. A third observation splitting `{2} | {1,3}` suffices alone, so neither earlier observation is indispensable.

[A09's `Experiments.more_informative_iff`](../../COMMISSIONS/B3-A09/REVIEW.md) characterizes deterministic comparison through N-r2's Resolves: one record settles every question another settles exactly when it resolves that record. This gives an order of informational capability. It does not supply an objective incorporating cost, risk, time or feasibility. An indicator reading concerns the display; relating it to an internal condition remains interpretation and supply.

## Adaptive information and finite access

For repeatable deterministic experiments, every adaptive transcript factors through the ideal joint record of all available experiments. That informational upper bound need not be finitely obtainable.

The review's analytical counterexample uses cases `(n,b)`. One test reads index `n`; test `k` reads `b` when `n=k` and otherwise returns false. Tests leave the case unchanged. Reading the index and then its named test resolves `b` in two stages, while every finite fixed sequence misses some index. The strategy type permits infinitely many outcome branches at fixed depth. A finite menu, or finitely many experiments across all strategy branches, permits a fixed ordering with the same capability. Thus repeatability alone does not make adaptivity merely economical. Fresh noise under repeated trials also needs an observation-process model; it is not represented automatically by a fixed outcome per test.

Destructive effects give a different advantage. Test 0 reads `a`; test 1 reads `b` and destroys `c`; test 2 reads `c` and destroys `b`. For “if `a` then `b` else `c`,” an adaptive two-stage plan succeeds. The proved `fixed_blind` invariant shows every finite fixed sequence, however long, loses one required original value. This is a general theorem over finite plans, not a bounded search.

## Model knowledge, excitation and remaining feasibility

The known-input linear theorem fixes the model, initial family, channel, horizon and initial-condition target. The known forced response cancels, so input choice does not change exact distinguishability at that scope. Bilinear, unknown-input and pulse-identification examples show where model knowledge and excitation matter. They are not a complete parameter-identification or persistent-excitation theory; connect them to [regimes](R-20261202-b3-pa-c04-regime-scope-given-condition.md) and [organization alternatives](R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry.md).

Still open are the finite-catalogue transversal and minimality results on the dependent family, a meaningful class of obtainable observations and its closure, forced precedence when one observation destroys another, and criteria for choosing useful progress. An instance where no available observation can fill a residual distinction is as important as successful recovery. The ideal joint record, real access, noisy repetitions and supplied display-to-condition meaning must remain distinguishable. The reviewed results are provisional evidence for this broader observation problem.
