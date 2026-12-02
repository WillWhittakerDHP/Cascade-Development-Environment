# B3-A04 — mathematical review and the next questions

**Review for discussion with Will, 2026-12-02.** This reviews the [return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/README.md) at `8914598a2a5cd3e448e9df1b2705dffe07111e6a` against the [issued commission](README.md) and locked [N-r2](../B3-A01/FOUNDATION_LOCK.md). The original return and proofs remain unedited. The [source-bound GitHub check](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46966897471) passed; its logs confirm fresh elaboration of all four A04 modules and axiom audits containing only `propext`, `Classical.choice` and `Quot.sound`. An independent local run of `check.py` also passed. This review inspected definitions, proofs, interpretation and primary sources. The mathematics remains provisional; this review is not an adoption.

## Judgment

B3-A04 is a successful, bounded Phase A investigation. It makes an established state construction do mathematical work with the existing Cascade foundation. The central correspondence is genuine, the operation bridge improved materially after criticism, and the information-loss results have explicit witnesses.

The gain is an interpreted example connecting **simultaneous configurations**, **an operation that reads their context**, and **an inquiry's retained information**. It also exposes a further question: what licenses separately supplied local conditions to belong to the same joint situation? A common situation index supplies that connection in the critic's model. Its necessity in every adequate account is not proved.

## What is established

| Finding | Evidence and scope |
| --- | --- |
| Three configuration representations agree | `legal_iff`, `means_root_iff`, `setMeans_root_iff` and `entries_injective` establish the correspondences for this finite presentation under the singleton tag model. The Harel meaning result directly reuses N-r2's `setMeans_iff_exists_ordMeans`. |
| The guarded operation survives the representation change | `Generic.opT_fire` covers every distinct sibling basic-state transition, every node guard or absent guard, and every configuration of this presentation. `inState_iff_atomsBelow` supplies compound-node guards through existing constituency. |
| A local view can fail for a specified use | `viewA_not_sufficient_after` separates configurations with the same A-view and different results. `viewAG_sufficient_after` repairs the loss by retaining the guard condition. The repaired view is neither the full configuration nor merely the answer bit. |
| Inquiry can expose and resolve the missing distinction | The observed-A family leaves the result open; guard evidence settles it. `Event.config_determined_result_open` separately exhibits a fixed configuration with an open event input and result. |
| A product of local occurrences can exceed the supplied joint family | The critic's `occ_mixed_value` exhibits a mixed-situation pair. `occ_diagonal` recovers the supplied pairs by matching situation indices in that model. |

The main declarations are in [Config.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/Config.lean), [Generic.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/Generic.lean), [Event.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/Event.lean) and [CriticProbe.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/CriticProbe.lean).

## What the critic changed

The [independent critique](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/CRITIC.md) exposed three consequential overstatements. Their repairs should remain visible.

First, the tag model is syntactic. Its elements identify atomic condition values; it does not itself identify a bearer or a shared situation. The occurrence construction makes the additional matching supply explicit. Empty or duplicated atomic meanings also show why the three-carrier bijection must be qualified by its model.

Second, the original `opV` was a transcription of the selected transition. The repaired `opT` is constructed from transition data and compared uniformly with the source-side operation. The investigator also improved on the critic's proposed lift: constituency correctly reads guards on compound nodes, which membership among atomic entries alone misses. The operation is still supplied here; static higraph edges do not determine it.

Third, the original comparison did not separate all present answers from result answers. The two families agree on questions factoring through the A-view, but disagree on the present G question. For the deterministic configuration step, the result question is a composed configuration question. `Event.lean` supplies a different, correctly scoped example by making event occurrence an additional open input.

## Qualifications that should travel with the return

**The bearer interpretation is supplied.** The bearer-facing results quantify over an arbitrary `cond : W → Cfg`. `bearer_results_field` correctly transports an answer calculation along that map. It does not recover the meaning of a bearer's condition from the tags, a physical organization, or independently encountered reports. Calling all situations situations of one bearer is an interpretation of the model. This is acceptable supply for the present experiment, but remains work for a broader account.

**The diagonal is one successful matching construction.** The critic supplies two situations, with conditions `(B,E)` and `(C,G)`. The free product of their local occurrences admits `(B,G)`, although no supplied situation realizes it. Matching situation indices removes that combination. This proves the failure of freely combining those marginal occurrences and the sufficiency of that matching rule. It does not require literal situation identifiers in every implementation. Compatibility relations, shared witnesses, interfaces or adequate summaries may retain the necessary information. Even “same bearer” does not by itself establish “same occasion or admitted case of that bearer.”

**Restriction and physical transition are different operations.** `no_update_from_viewA` applies `image_update_iff` to `viewA '' restrict Γ fired`: retain the original cases in which the transition fires, then project. It is not itself a theorem about computing the physically advanced family. The separate `viewA_not_sufficient_after` and `results_field_is_image` address the result question and the image under the step. Their relationship is useful precisely because the operations stay distinct.

**The ordering caveat concerns a compound operation.** For β alone, D does not change, so its guard cannot become false merely through performing β. The critic's `start_vs_sequential` adds a D-transition and compares two meanings of that compound operation. Executing the D-transition first removes G before β can fire; this explains the sufficiency of the A-view for that particular sequential program. It does not make the original β-alone insufficiency depend on an ordering choice that is idle for it.

**The event extension is a supplied-input result.** It establishes that an outcome can depend on event information omitted by the configuration. The outcome is still a composed question of the fuller supplied status. This does not require defining state by predictive sufficiency, incorporating every external input into the bearer, or postulating an irreducible whole-level degree of freedom.

**The repaired view is sufficient, not coarsest for the tested questions.** `sufficient_view_separates` forces a sufficient view to distinguish `(C,G)` from `(C,E)` and `(C,F)`. It does not require the guard distinction everywhere. For example, all configurations with A already in B can be merged while preserving A's present mode and the after-β answer; `viewAG` still distinguishes whether G holds among those cases.

**The uniform bridge has a specific boundary.** It covers one finite hierarchy, its tag-model values and single sibling transitions. Its outcome label is a Boolean recording whether the attempted transition fired; it is not a general event trace or output alphabet. Arbitrary nesting, transitions across levels, conflicts, priorities and concurrent steps remain outside the theorem. “No new primitive was needed” is justified for this experiment, not established for every state inquiry.

## Primary-source check

The review closes the return's stated source-access gap. The original [Harel 1987 paper](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/Statecharts.pdf#page=12), Figures 19–20, confirms the guarded β transition and also the δ arrow from G to F. Treating δ as absent from the source figure is therefore unnecessary. The combined-event experiment and its competing execution conventions remain supplied comparisons; the diagram alone does not establish their joint occurrence.

The original [Harel–Naamad 1996 paper, pp. 298–300](https://bears.ece.ucsb.edu/class/ece253/papers/harel96.pdf#page=6), confirms the configuration rules, the distinction between configuration and fuller status, and the stated start-of-step convention. This validates those attributions at the tested scope. It does not turn the small construction into an implementation of the complete semantics. The [1988 appendix](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/VisualFormalisms.pdf#page=15) and N-r2's qualified prior-art correspondence remain the static inheritance.

## Ranked next questions

**1. What can exterior observations establish about hidden and whole conditions?** Will's subsequent [state-through-interfaces proposal](../../RESEARCH/records/R-20261202-state-through-interfaces.md), 2026-12-02, gives the initially proposed state-assembly inquiry a more consequential use. Construct one interpreted joint family from local conditions, organizational relations and their supply. Give an exterior observation and independently meaningful questions about a hidden condition and the whole. Allow passive or retained conditions and differently typed local values; a whole condition need not mean that every part has the same named state. Investigate when exterior evidence settles a whole criterion while leaving interior values open, and when the same observations leave a hidden question unsettled. A further observation or justified relation can supply a discriminator. An acceptable/tolerance criterion must remain distinct from the admitted possibilities, which may include failures.

The earlier occurrence-alignment question remains relevant wherever readings must concern compatible situations. It is one possible premise of this richer experiment. Inspect native `Cascade.Assembly.field_of_amalg`, sufficiency, and the existing route-summary limits: their hypotheses must be established for the constructed family. Avoid stipulating the desired final `K` or `cond`, making the observation a renamed answer, or merely repeating marginal-loss and withdrawal algebra. One meaningful case and an adverse comparison can be enough. Feedback histories and later role remain opportunities when the chosen question needs them, rather than compulsory additions to this bounded inquiry.

**2. Preserve a whole-state question across organization alternatives.** Can the same interpreted whole condition be compared when organization or decomposition varies? This could connect A03's relational-attribution residual with A04's fixed-organization state construction. The question must preserve its subject and meaning across the alternatives; adding a desired whole-answer coordinate or omitting a relevant component cannot settle irreducibility.

**3. Compare laws for concurrent operations.** Use a source-faithful compound example to determine when evaluation order, shared events or simultaneous updates change labelled outcomes, and which retained views remain sufficient. This is a live next question when the operation itself is the concern. A04 does not establish it as a prerequisite for investigating simultaneous-state meaning.

A general tag-model/legal-configuration theorem is a further opportunity. Pursue it when a consumer needs additional hierarchy or when nesting exposes a consequential distinction. Will approved the first direction, as refined by his state-through-interfaces proposal, on 2026-12-02. The bounded [B3-A05 brief](../B3-A05/README.md) is now issued. The other directions remain live opportunities.
