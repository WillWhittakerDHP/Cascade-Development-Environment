# B3-A05 · Mathematical managing review

**Reviewed December 2, 2026. Provisional Phase A research; no mathematical adoption.** This review concerns [PR #27](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/27) at exact return `3559da1cc73d3a95e9812e4c0c7be7614f429560`, against the [brief actually issued](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/c614d4d57937fa972b1d254c81d8d8a26c9367eb/COMMISSIONS/B3-A05/README.md). It retains a useful mathematical success within that brief, with an important correction to the observation's interpretation and qualifications on the temporal and compositional conclusions.

The return's [explanation](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3559da1cc73d3a95e9812e4c0c7be7614f429560/COMMISSIONS/B3-A05/exterior/README.md), [critic](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3559da1cc73d3a95e9812e4c0c7be7614f429560/COMMISSIONS/B3-A05/exterior/CRITIC.md) and revised [Redundant.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3559da1cc73d3a95e9812e4c0c7be7614f429560/COMMISSIONS/B3-A05/exterior/Redundant.lean) should be read together. `Drain.lean` preserves the first construction and the reasons it was replaced.

## What the return establishes

The revised model has a trap and check valve in series, a parallel cleanout route, and a vent whose destination can change. The trap carries a finite quantity; the other parts carry differently typed modes. Local passage meanings, routes, detection, charging and later loss laws are supplied explicitly. Faulty part combinations remain admitted; acceptable configurations are not imposed as factual possibilities.

For the outdoor-vent organization, the whole condition is

\[
\operatorname{isolates}
\iff
(\operatorname{trapSealed}\lor\operatorname{valveCloses})
\land\operatorname{plugSeated}.
\]

This makes the central comparison substantive. Under a successful test and the return's exact readout, no detected gas determines isolation while leaving both the trap seal and the valve mode open. Either member can interrupt their shared route. The plug is settled. Seeing a stuck valve then determines the seal; seeing a closing valve does not. Settling isolation also leaves the trap's separately supplied tolerance open. These are genuine distinctions among a whole fact, participant facts, conformance and warranted answers (`tested_quiet`, `valve_observation_resolves`).

| Admitted evidence | Whole isolation | Trap seal |
| --- | --- | --- |
| No test, negative readout | Open | Open |
| Successful test, exact negative readout | Yes | Open |
| Same evidence, valve observed stuck | Yes | Yes |
| Successful test, positive readout | No | Open |

The qualification on “exact readout” is essential and is strengthened below. These are model-relative results, not validated diagnostic rules for a physical drain assembly.

The original brief expressly requested one focused experiment, one intelligible interpretation, a checked bridge or scoped obstruction, and a decisive inquiry comparison. The revised return supplies those. It should not be judged unsuccessful for omitting the broad investigations that the brief did not commission. Equally, satisfying that brief does not complete Will's larger proposal about passive conditions, organized wholes, tolerance, feedback and role.

## The observation needs coverage as well as detection

The return correctly identifies the asymmetry between positive and negative evidence. Under sound but incomplete detection, detected gas still establishes failure of isolation; a negative reading no longer establishes isolation (`limit_asymmetry`). Successful charging is also supplied: the model excludes a test that fails to charge the relevant context.

There is a further interpretation issue. Although the prose describes a perception “at the fixture,” the actual definition is

\[
\operatorname{gasAtFixture}(x)
=\operatorname{charged}(x)\land\neg\operatorname{isolates}(x).
\]

Consequently, that value includes gas through the parallel cleanout route, and through the vent when it terminates indoors. The formal readout covers failure along every route counted by the whole criterion. Its name does not establish that a detector confined to the fixture route would have that coverage.

The independent [review probe](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/a55503a78af2507dab09d974972ab513afb0ce70/COMMISSIONS/B3-A05/exterior/A05Review.lean) changes only this scope: detection remains perfect for the trap/check route, and the successful-charge law remains. With depth 2 and a closing valve, a seated plug and a loose plug give the same negative local reading but opposite whole answers (`exact_local_negative_whole_open`). The original readout distinguishes them (`original_readout_includes_cleanout`).

**Required interpretive correction:** describe the returned sensor as covering all relevant room-entry routes, or supply a justified transport/detection relation that makes a fixture observation have that reach. Perfect detection within a limited observation region does not establish whole coverage. This does not invalidate the returned theorem; it identifies a stronger premise hidden by its ordinary-language description.

On tested occasions, exact detection, successful charging and this coverage make the reading the negation of the whole answer. That is useful conditional mathematics, but the inference does not independently establish those physical premises. The sound/incomplete variant and the coverage counterexample explain which premises do the work.

## What “not partwise” proves

The critic correctly rejected the initial non-conjunction claim: the first model used singleton routes, so its whole condition was a conjunction over participants. The revised series route repairs that discriminator. `isolates_not_partwise` proves that no conjunction of separately chosen unary predicates on the original depth, valve, plug, vent and context coordinates expresses the revised criterion.

This is a precise obstruction to that factorization. It does not prove whole-level irreducibility. The displayed formula computes the whole from the supplied organization and part values; grouping trap and valve into a route predicate makes the disjunction explicit. Richer grouped predicates and other representations are not excluded. The result supports Will's observation that a whole condition need not distribute as the same condition to every part, while leaving the broader reduction question open.

The organization comparison also earns its stated point: locally acceptable modes can isolate under one routing and fail under another. Acceptability, participation and contribution to the selected whole condition must remain distinct.

## The interface bridge is real; its obstruction depends on the split

With the test act included in the inside coordinate and odor outside, `amalg_actInside` proves amalgamation on the full admitted family for every supplied organization. `whole_family_field` then genuinely applies N-r2's `Assembly.field_of_amalg`; the test is inside evidence and the readout supplies interface information. Amalgamation is proved rather than assumed.

Keeping the act on the exterior side instead produces a different factorization problem. `no_single_valued_interface_actOutside` rules out every single-valued interface type **under its fixed inside/outside maps**. The charge relation straddles that cut and exhibits the native `NonDifunctional.K` pattern. This does not make the question unanswerable: the direct field answers it, and the alternative split supports the interface theorem.

The returned repair is therefore accepted at its stated scope. Neither successful amalgamation nor its failure establishes physical observation coverage. The bridge addresses information recombination under supplied maps and laws. The test also functions here by fixing context; the model does not distinguish causal intervention from an observation establishing the same context.

## Present isolation does not preserve every later answer

The later model allows trap depth to fall by at most one unit, with no gain, while valve and plug persist. `later_needs_tolerance` correctly proves that the aligned negative test settles isolation now but leaves later isolation open; adding current depth at least 2 settles the later question.

The theorem's name must not be read as necessity of the trap tolerance. The review proves `closing_valve_without_tolerance`: with the same tested negative record, a known closing valve preserves isolation even with a completely dry trap. More precisely, `robust_future_iff` gives, for this finite model and supplied persistence/loss laws,

\[
\begin{aligned}
&\left[\forall d'\le d,\quad d\le d'+1
\;\Longrightarrow\;\operatorname{isolates}(d')\right]\\
&\qquad\iff\operatorname{plugSeated}
\land(\operatorname{valveCloses}\lor d\ge2).
\end{aligned}
\]

Thus the tolerance has a proved sufficient consequence, with an alternative protective configuration. It is not a universal account of tolerance or future performance.

The review also proves that depth 1 and depth 2 with a stuck valve and seated plug both isolate now, while their later answer fields are respectively open and determined true (`same_current_whole_different_future_fields`). A summary sufficient for the present whole question can discard a distinction needed for a later whole question. This is a substantive connection to estimation, history and the operations a summary must support.

## Verification and standing

The managing review independently freshly elaborated the exact return's `Drain.lean`, `Redundant.lean` and `CriticProbe.lean` against verified locked N-r2, comparing with `cdd8feedc98d55d19aca43a5e00d18849afc6432`. The independent review module also freshly elaborated, importing the exact returned `Redundant.lean`. Its source SHA-256 is `84f103f9b355b88e49fe5835a084d35c33708f56376819dc02d403b341c10a4d`; the [verification receipt](review/A05Review_Verification.json) records that scope.

The foundation build was verified and reused, not freshly replayed. The returned modules' persisted declarations and the printed review theorems use only `propext`, `Classical.choice` and `Quot.sound`. Compiler controls behaved as expected. This is source-bound research verification, not a claim about a new CI run or mathematical adoption.

## Reopen the full question

Carry the established results and these qualifications into the [reopened research program](../B3-REOPENED/README.md). [A08](../B3-A08/README.md) develops organized conditions and operation families across materially different structures, passive conditions, coordination and feedback. [A09](../B3-A09/README.md) develops observation, estimation, coverage, uncertainty and choosing experiments through substantial theory. [A10](../B3-A10/README.md) develops temporal evidence, persistence, records and revision. These inquiries should also use the original proposals and full preparation rather than treating this fixture as their boundary.

The strongest next question is larger than another drain example: which representations and operations let us compose organized conditions, observation arrangements and histories while preserving the particular questions we mean? The return supplies useful mathematics for that inquiry and leaves ample room for its assumptions, foundations and organization to change.
