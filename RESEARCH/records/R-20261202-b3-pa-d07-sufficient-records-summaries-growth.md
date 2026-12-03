+++
id = "R-20261202-b3-pa-d07-sufficient-records-summaries-growth"
kind = "obligation"
status = "open"
targets = ["Book III", "Book I", "cross-book"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D07", "B3-A06 return 2e58251b85232b012d83819e1437f978395d8e93 (provisional, N-r2); COMMISSIONS/B3-A06/REVIEW.md", "B3-A08 return 5527db8e96987a98d45e7d52a043065be5180bd2 (provisional, N-r2); COMMISSIONS/B3-A08/REVIEW.md", "B3-A09 return 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd (provisional, N-r2); COMMISSIONS/B3-A09/REVIEW.md", "B3-A10 return 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b (provisional, N-r2); COMMISSIONS/B3-A10/REVIEW.md", "B3-A11 return d35708a54e2d68453a311f4512c5138531eaf393 (provisional, N-r2); COMMISSIONS/B3-A11/REVIEW.md"]
aliases = ["BookIII:PA-D07"]
requires = ["R-20261202-b3-pa-c03-temporal-scope-instant-side", "R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Sufficient records and summaries; growth (Book III PA-D07)

What information answers a stated class of questions, what must survive further operations, and when is an exact summary smaller or computationally useful? Duration, joint-duration, future-answer and historical-warrant questions can demand different records. The carrier, admitted domain, observations and operations determine the comparison; there is no presumed universal smallest stored record.

## Future answers, agreement and exact updating

For supplied total deterministic operations and a present observation, A10's `Fut` identifies states left observationally indistinguishable by every permitted finite operation sequence. It is the coarsest operation-stable observational equivalence. A summary answers all those future questions exactly when its kernel is contained in `Fut`; a nonempty answer type permits a decoder on unattained summary values. More operations can require finer distinctions. [Retention theorem and scope](../../COMMISSIONS/B3-A10/REVIEW.md)

The connection to earlier inquiry mathematics is now formal. A11's `Retention.answers` is N-r2's `Agreement.view`; `agree_words_iff_fut` identifies agreement for the word-closed language with A10's relation. Allowed operations descend through N-r2's actual `respects_iff_descends` (`futMap_descends`). Equality of A09's future-answer maps is equivalent to A10 future equivalence at matching data, while the map and relation remain different objects. `refines_futMap` reuses A10's `le_fut` on an operation-closed family. These are provisional N-r2 research results. [Formal bridge](../../COMMISSIONS/B3-A11/REVIEW.md)

The canonical function assigns to a state the answer after each future word. Its update is the prefix shift `(Ψ_o r)(w) = r(o::w)`, with the present answer at the empty word; this total shift also makes sense on unrealizable functions. The explicit shift and greatest-fixed-point characterization of `Fut` are analytical consequences of the definitions. They supply no finite representation, executable minimizer, index bound or growth estimate. Partial operations, relational responses, divergence and infinite-history consumers need their own account; the critic's determinized may/must example only illustrates one semantic choice.

Answering every future question differs from updating all the extra information in a finer summary (`Critic.fut_not_self_of_refines`). The canonical future map does both; an arbitrary refinement need not. A06's one-step result is exact conditioned lumpability: separate transition lumpability and recognition suffice but are not necessary for the composite. A09's criterion applies N-r2 `resolves_iff_factor`, with `image_update_iff` already providing a central instance. [One-step and richer summaries](../../COMMISSIONS/B3-A09/REVIEW.md)

An update-closed collection can support an exact reduced update without pointwise lumpability over every subfamily of its physical domain. In the returned example, `{0}` and `{0,1}` have the same view and both update to `{2,3}`, while the excluded singleton `{1}` would have another successor view. The collection is declared, or viewed as a union of reachability sets from two initial families; reachability from one initial inquiry is not constructed. The admissible collection is part of the theorem's scope.

## Mixed operations and meaningful retention

Separate operation classes can each miss a distinction that their mixed sequences expose. `fut_union_iff` characterizes when the intersection of the separate future equivalences survives all mixtures. A useful sufficient condition, `fut_union_of_commute`, requires the second class to commute with the first and preserve equality of the present observation; then the first class's future equivalence already suffices for interleavings. Both hypotheses do work.

The precise counterexample matters. A11's returned summary has classes `{0,1}`, `{2,3}`, `{4}`. Contrary to its docstring, it is not sufficient for both classes: one `false` operation separates 2 and 3. `Mixed.summary_separate_not_joint` correctly proves sufficiency for the `true` class and failure for the union; the state-level `separate_not_joint` is also correct. The review's **analytical, unformalized repair** uses `{0,1,3}`, `{2}`, `{4}` to answer each single-class language while failing on `[true,false]`.

Even that repair cannot update its complete summary: 0 and 1 share a label but their `true` successors do not. If one common summary answers the present question and supports exact updates for every operation in each class, those updates already compose for mixtures. The failed interpretation concerns future-answer sufficiency, not a failure of composable exact self-updates.

Concrete consumers keep this distinction meaningful. Equal active configurations can have different next steps when pending events differ (`Step.Chain.config_insufficient`), and retained entry history can affect history entry while default entry ignores it (`History.retained_matters`, `default_ignores`). Equal present families can have different withdrawal results. The withdrawal-profile theorem covers its original fixed-base/content/dependence model; law revision may need content it forgets. Persistent justification, re-admission, correction, objection and prior-warrant queries still need coherent common instances. [Operational state](R-20261202-state-formation-operations.md) · [Withdrawal](R-20261202-b3-pa-e02-withdrawal.md) · [As-of answers](R-20261202-b3-pa-e08-answers-recoverability-which-partition.md)

Continuation words and possible-context-blocking observations are incomparable; failures refine both, and key simulation supplies a finer sufficient account. This is a refinement diagram, not a proof that failures are their least common refinement or that all named notions form a sublattice. The historical [transport questions](R-20261202-b3-pa-d08-joining-histories-known-part.md) remain relevant to what a reached prefix may reuse.

## Durations, costs and growth

The original duration question remains broader than the established finite occupation-profile theorem. Two histories can have equal whole-span totals in every condition yet differ on a sub-window. Whole-span totals then lose a question the sufficient timed record must answer. Still open are the coarsest timed value profile off stamps for all duration questions, partial duration menus, joint quantities beyond independent Boolean channels, lower bounds for unordered same-instant records, and a minimal change-point representation of piecewise-constant readings. A law coupling consecutive times may put all times into one constraint component; its effect on locality and cost remains part of the inquiry. The first-draft strength-table item also remains unexamined at its source.

A09's cost-to-arrive construction retains more than a compatible set. Dynamic programming computes an infimum for additive nonnegative costs; strict sublevels exactly describe strict-budget histories. Nonstrict budgets need attainment, proved for finite carriers and refuted without that premise. The 0/∞ instance recovers A06's exact set filter; continuous tracking and Riccati formulas are not transferred.

A nonempty sublevel of a fixed positive-definite, degree-two homogeneous shape determines its center, and determines its offset in a nontrivial real vector space. Neither quadraticity nor finite dimension is required. Empty sublevels lose both; zero-dimensional nonempty sets can lose the offset. Thus a position set can lose a residual budget, but not when these hypotheses let the budget be recovered. Retention questions should respect that distinction.

The main open connection is between semantic sufficiency and a record that can actually be obtained, stored, updated and used economically. Physical-past recovery, provenance, former interpretations and mixed physical/inquiry operations can demand additional distinctions. A11's real Book I reuse has not yet extracted a common earlier dependency: its `Retention` still imports A10. Natural earlier-book placement, finite access, effective minimization and growth bounds remain substantive questions.

Historical references: O6, O7; Gen 9 queue 37 and intake D; Q37a–Q37d; D22; G57; DEF-II.7-II.9-components. The original PA-D07 source retains its evidence list and qualifications.
