# B3-A11 — Managing review and connected questions

**Reviewed December 2, 2026 (America/New_York); provisional research, not adoption.** A11 makes substantial connections among exterior traversal, composition of parts, information retained for future operations, and formation. It develops useful general Lean, directly uses earlier-book mathematics, and incorporates an independent critic who changes consequential claims. It earns a positive reception as a **substantial partial synthesis** of the [broad issued commission](README.md). It does not yet complete the requested encounter with all Phase A and the preparation, establish a universal meaning of state, or finish reorganizing the mathematical dependencies of the earlier books.

The distinction is substantive, not a coverage quota. The most relevant historical predecessors and richer attributed/stateful alternatives remain largely unexamined in the return, while its architectural recommendations reach beyond the constructions actually compared. Preserve the results, correct the overstatements below, and keep the larger inquiry open. This review issues no automatic successor commission.

## Exact source and verification

| Source | Identity |
| --- | --- |
| Return | [PR #41](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/41), head `d35708a54e2d68453a311f4512c5138531eaf393` |
| Issued base | `11eba4180c9d2d1c4231b75cdbf6bac83b917c4e`, `research/b3-a11-integrative-synthesis` |
| Returned account and mathematics | [Synthesis directory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/d35708a54e2d68453a311f4512c5138531eaf393/COMMISSIONS/B3-A11/synthesis), seven investigator modules and one critic module |
| Proposed earlier-book changes | [PROPOSALS.md](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/d35708a54e2d68453a311f4512c5138531eaf393/COMMISSIONS/B3-A11/PROPOSALS.md) |
| Reuse and source account | [PORTS.md](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/d35708a54e2d68453a311f4512c5138531eaf393/COMMISSIONS/B3-A11/PORTS.md), synthesis §11 |
| Internal criticism | [Critic account](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/d35708a54e2d68453a311f4512c5138531eaf393/COMMISSIONS/B3-A11/synthesis/critic/CRITIC.md) and actual `Critic.lean` |
| Comparison foundation | Exact [locked N-r2](../B3-A01/FOUNDATION_LOCK.md); preparation retains its separately identified historical foundations |

**Fresh source-bound verification passed in [GitHub Actions run 47036049576](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/47036049576).** The complete [verification report](review/SOURCE_BOUND_VERIFICATION.json) is preserved here, with an [independent managing source-hash comparison](review/SOURCE_BINDING.json) and [receipt](review/README.md). All eight changed A11 modules and five reused A08/A10 modules were freshly elaborated: thirteen distinct modules, forty-four elaborations including repeated dependency builds. The persisted-declaration audits cover 458 A11 declarations and 981 across all thirteen modules, including generated declarations, and report only `propext`, `Classical.choice` and `Quot.sound`. No new A11 warnings were reported; existing imported-module lint/deprecation warnings are recorded. The four compiler controls had their expected outcomes.

CI checked the PR merge commit `0eb76c1fefe2ee56d4f2b93b88d4bdff266a586f` and records the submitted head above. Every compiled source hash was independently compared with the clean exact-head checkout: thirteen matches, no mismatches, and coverage of all eight changed Lean files. The report identifies locked N-r2 and records a fresh foundation build plus a successful final identity recheck. A separate local replay was stopped once this complete passing evidence and source binding were obtained; it is not claimed as a completed local check.

The author's submitted report names the issued base as its checked-out/submitted commit because the new files were checked before the return commits. Its recorded source hashes also match every corresponding file at the reviewed head. That makes the report useful source evidence; the CI evidence and independent comparison above bind completed verification to the returned files. Reading the mathematics, kernel elaboration and establishing an interpretation remain different forms of evidence. Additional examples and repairs proposed below are managing analysis, not new Lean results.

## 1. The strongest connection: replace an interior through its port behavior

`Passage.sealed_dual` makes the orientation change precise: N-r2's outside-excursion theorem can be used at a complementary split to hide an interior from exterior endpoints. `exterior_steps_iff` and `exterior_route_congr` genuinely apply the earlier theorem. The weighted generalization `wsteps_iff_summary` also earns its purpose: the output of a summary can itself be an input to further weighted summarization. `steps_iff_summary_via_weighted` recovers the original unit-step statement.

The parts/context construction adds a useful organizational account. A part's `Trav` is defined from that part alone. `plug` preserves exterior walks when the part is replaced by its port traversals; `plug_congr` supports substitution; `plug_two` supports successive substitutions under explicit interior/interface separation. This is real compositional mathematics with a meaningful consumer in `Whole.trap_substitution`.

Keep the dependency account exact. `plug` has its own induction, rather than being derived from the weighted excursion theorem; `PORTS.md` acknowledges this. Both useful developments coexist. A single common implementation subsuming both has not been established.

The organizational interpretation and proposed Book II placement are substantive, but the implemented foundation bridge currently runs through native Book I excursion and field mathematics. A11 supplies its own part/context predicates and finite organization graph; it has not yet connected those constructions to N-r2's native organization and assembly structures. This is a candidate Book II extension with useful general mathematics, not a completed normalization of that book's existing structures.

The interpretation is **fixed, stateless passage**. Traversal does not change the part, compete for a resource, consume a budget, or choose a response from a changing internal state. Weights are supplied natural-number costs or lengths; no physical duration or flow law follows automatically. Sealing excludes unrepresented connections across the chosen interior boundary. These hypotheses delimit a substantial result; they are also the places a richer state theory must engage.

## 2. What an interface preserves differs from what an experimenter can obtain

The three full-abstraction theorems give exact equivalences for their declared exterior question classes:

| Questions | Sufficient port information | What distinguishes the rows |
| --- | --- | --- |
| Exact total weight | All possible port-to-port walk weights | An additional longer route can matter even when the shortest route is unchanged |
| Weight at most a bound | The bounded port record, equivalently least positive weights | Short and long passages differ at a suitable bound |
| Some nonempty route | Boolean port connectivity | Weights are forgotten |

The implications are strict in the supplied examples. These full-abstraction statements require positive passage weights, although the general weighted excursion theorem permits zero weights. The distinction matters: a zero-weight loop can change the nonempty traversal relation without changing exact walk answers already supplied by the empty walk. Soundness uses substitution; completeness uses an empty context with direct access to interface vertices. Thus these are bench-test characterizations, not universal statements about observation around an assembled object. The final account correctly acknowledges this after criticism.

The critic's extension is consequential. When every allowed context contains a fixed surrounding relation `C₀`, `restricted_bounded_full_abstraction` characterizes the information by the least-weight walks of `C₀ ∪ P` between ports. A bypass can make a passing part and an empty part indistinguishable for those bounded questions. Restricting access further can conceal the drain trap's wet/dry distinction behind a closing valve. The general theorem simultaneously parameterized by arbitrary context class and accessible endpoints remains open; one counterexample does not supply it.

The phrase **exact, constructive answer** in synthesis §4 needs qualification. `port_recoverable` is a `Resolves` statement about the ideal record of all experiments. It supplies no finite menu, executable decoder, search bound or uniformly feasible experiment. For an analytical separator, take a part consisting of one port-to-port edge of unknown positive weight `n`. Any fixed finite set of bounded-route experiments has a largest bound `L`; distinct weights greater than `L` cannot be separated by those experiments. The full bounded record distinguishes them. This is the ideal-record versus obtainable-record issue already important in [A09](../B3-A09/REVIEW.md).

The comparison to N-r2 `Combined.summary_exact` also needs its exact scope. That implementation produces a finite, bound-truncated edge table with hidden-only intermediate vertices. `Trav` permits intermediate ports. Two graphs can have equal closed port-distance behavior but different raw summary edge tables: add a hidden two-step detour from visible `a` to visible `c` alongside an existing visible `a → b → c` route. The closed distance record is unchanged, while the hidden-intermediate summary gains a direct summarized entry. Calling the returned construction an abstract counterpart is reasonable; identifying its quotient with the raw listed construction requires a closure/truncation bridge, which is not proved here.

## 3. The whole criterion is derived within a supplied model

`Whole.isolates_iff` proves, for its graph and local meanings,

\[
\mathrm{Isolates}(c)\iff
(\mathrm{wet}(c)\lor\mathrm{closes}(c))
\land\mathrm{seated}(c)\land\mathrm{outdoor}(c).
\]

The target is independently stated as absence of a sewer-to-room route. The proof accounts for every walk in the supplied graph. `not_partwise` refutes unary conjunctive factorization over those four Boolean coordinates; it does not establish universal irreducibility. The inquiry examples correctly show that whole isolation can be settled while the trap condition remains open, and that another fact can settle it. `trap_substitution` actually invokes the general interface theorem.

Correct the remaining predecessor description in `PORTS.md`. A05 also proved a criterion, over a supplied route list. A11 replaces that organization description with a graph and proves its route criterion. The critic manually defines an A05-style list and proves equivalence; it does not import A05 or prove a transport theorem from A05's full carrier. A11 drops numeric depth, charge, detection and the vent clear/blocked coordinate. This is a useful reconstruction at stated scope, not a formal equivalence with the entire A05 model or an automatic route-extraction algorithm. No route of the supplied graph is omitted by the reachability definition; the physical adequacy of that graph is still supply. A05's observation-coverage correction remains applicable.

The temporal junction is also useful. Depths 1 and 2 have equal current exterior records in the supplied trap model, but differ after the declared decrement operation. The critic proves that equality under **all finite horizons** is equality of depth. Under the exact unit-loss and exact-observation model, the first dry reading can identify the initial depth. This does not establish recovery under uncertain loss, missing observations or arbitrary physical traps. For any fixed horizon, sufficiently large depths remain indistinguishable. The consumer and its horizon determine the information required.

## 4. Preserve joint uncertainty without overstating what must be retained

The correlated-family example proves a genuine loss when a joint family is replaced by the product of its separate marginals. N-r2's correlated-excursion example likewise refutes pooling individually available passages into one relation when they need different witnesses.

The synthesis and proposed correlated-route record go too far when they say sets of possible port records are not exact. A **set of complete jointly possible summary records** can be exact for the declared consumers. If `q = q̄ ∘ σ` on `Γ`, Book I's image law gives

\[
\operatorname{Field}(\Gamma,q)
=\operatorname{Field}(\sigma[\Gamma],\bar q).
\]

Taking the image of the whole correlated family is different from independently pooling component marginals or unioning their passage edges. The former preserves every question factoring through the joint summary. This is an analytical consequence of the existing family algebra, not a new theorem claimed by this review.

The remaining substantive question is an economical general composition of uncertain, correlated component conditions with common witnesses and later operations. The fixed-configuration substitution theorems and finite marginal counterexample do not yet supply that construction. The preparation's shared-witness and coupled-history mathematics is directly relevant here.

## 5. Retention now visibly uses Book I; distinguish the kinds of sufficiency

The central bridge is sound and useful. `Retention.answers` is literally N-r2 `Agreement.view`. Agreement for the word-closed question language is A10 `Fut`; allowed operations respect it and descend by N-r2's actual `respects_iff_descends`. Equality of A09 future-answer maps is proved equivalent to A10 future equivalence at matching data. A09's two definitions are ported with their bodies preserved; A10 is imported. The map and the relation are not identical mathematical objects.

`refines_futMap` reuses A10's `le_fut` to prove the minimality statement for a family closed under the operations. This adds a worthwhile formal connection to an already understood analytical correspondence. It gives no finite representation, effective minimizer or numerical reliability theorem.

The positive commutation theorem is informative: if the second operation class commutes with the first and respects the kernel of the present observation, the first class's future equivalence suffices for their interleavings. Both premises matter. The rhetorical converse that an operation consulting hidden distinctions necessarily adds retention is unproved and generally false: the first future quotient may already retain those distinctions.

### Correct the retained-summary example

`Mixed.separate_not_joint` correctly exhibits two states that agree under every word of either single class and differ under a mixed word. But the subsequent summary `κ` groups

\[
\{0,1\},\quad\{2,3\},\quad\{4\}.
\]

Its docstring says it suffices for both classes separately. It does not: the `false` operation sends 2 to 4 and leaves 3 at 3; their resulting observations differ despite equal `κ`. The actual theorem only proves sufficiency for the `true` class and failure for the union. That weaker statement is sound. The false claim is in the interpretation, not a Lean proof of a contradiction.

An analytical repair uses classes `{0,1,3}`, `{2}`, `{4}`, labelled 0, 1, 2. For `true`-only words the answer is true exactly at label 2; for `false`-only words it is true at label 2 or at label 1 with a nonempty word. The mixed word `[true,false]` still distinguishes 0 and 1. This repair has not been added to the returned Lean.

Crucially, this is **future-answer sufficiency**, not exact self-update of the entire summary. The repaired summary identifies 0 and 1, but their `true` successors have different summary labels. If one common summary answers the present question and has exact summary updates for every operation in each class, those updates already compose for every mixture. This distinction should survive any simplification of the narrative; A09 had already exposed it.

The nondeterministic critic example correctly demonstrates different may/must observations after determinization. It does not complete relational retention. Remove the residual claim that A10's `Ladder` proves a lattice of linear-time, failures and bisimulation semantics: the earlier review records the actual implications and separations, not those broader universal properties.

## 6. Formation: a useful common operator, with predecessors restored

`formedTo K x` makes the target restriction explicit. The projection of an admitted-start enabled edge uses `K = univ`; an admitted-successor condition uses `K = adm`. Their equality requires that whenever an input is enabled at an admitted state, **some** admitted successor exists. It does not require every successor to be admitted. The common operator and exact weak premise are useful.

A10 already contains both enabled `formed` and repaired `formedAdm`; its review already compares the latter with A08. A07's `field_formed_eq_iff` already proves selected-answer coverage at a fixed input. A11 adapts that principle to A10's all-input formed carrier, and recovers all-case coverage by taking the identity question. It should be credited as a uniform formulation and checked rederivation, not the first discovery of the distinction or refinement.

The critic adds worthwhile robust viability: choose an enabled input such that every possible response remains in the retained domain. Its enabledness guard prevents a disabled input from satisfying the universal condition vacuously. Inclusion in existential viability and separating examples against A08's every-input/some-response kernel are proved. Preserve this new evidence in the formation record even though a connected control/response theory remains open.

## 7. The architecture is promising; its necessity is not proved

The return proposes an attributed carrier with consumer-relative state views derived from it. That is a serious design candidate. The parity/reset examples show that a retained view need not be a coordinate subtuple, and that enlarging the operation language can require more distinctions. The full-pair conclusion in that example is `reset_full`, not merely the separating witness `reset_refines`.

The critic does **not** establish that an attributed carrier must be the universal organizing primitive, or that every original coordinate must always be retained. Recutting, withdrawal and replacement may be included in a declared operation language from the outset. Identity and provenance can be observations preserved by an appropriate quotient. Correlation can survive in a joint family of summaries. Branching requires transition structure; a bare carrier does not provide it by itself.

What is established is conditional: a view cannot answer a new consumer that distinguishes cases it has already identified, unless further information is supplied. That does not choose a unique richer representation, require all original data, or settle every meaning of physical state. The requirement in proposal R to keep enough for every later consumer needs a declared range of consumers; otherwise it risks demanding unbounded information.

Retain carrier-plus-derived-views as a provisional architecture to compare with substantive rivals. `State.lean` uses `Bool × Bool`; it contains no operational bridge to A07's attributed carriers, recutting or revision. Calling the critic's architectural argument decisive, or treating it as proof of Will's full bearer hypothesis, overstates the result.

## 8. What the broad commission has and has not accomplished

The development is substantial: eight modules, meaningful general constructions, real earlier-book applications, and actual cross-module consumers. `Interfaces.bounded_restates`, its resolution consequences, the trap/future junction and `Whole.trap_substitution` provide integration beyond a collection of similar names. The combined entry point establishes co-importability. Its two large conjunctions do not themselves prove a further interaction among all subjects; the meaningful connections are in their underlying constructions.

Some dependency normalization remains prospective. `Passage` has only earlier-book imports, but the proposed Book I `Retention` still imports A10's core machinery. The return has not yet extracted an earlier common layer and rebuilt A09/A10 from it. This is a valid research arrangement, with the difference between proposed mathematical placement and current module dependency kept visible.

The source account explicitly says A01–A04 and the preparation were read as context through reviews and the source guide, with detailed comparison of preparation transport, hidden witnesses and coupled formation deferred. No exhaustive corpus audit or transfer of 531 files was required. Nevertheless, a substantive encounter with relevant existing constructions was central to this commission. Those sources should be able to change the proposed architecture, rather than appear only as later work. A07's richer attribution is likewise a named rival rather than a developed operational comparison here.

There is a concrete predecessor to bring into that encounter. Source inspection of the preparation's [CoupledFormation](../../sources/BookIII-preparation/replay/Dynamics18/ASIMath/CoupledFormation.lean) shows an organized whole of two stateful relational components, sharing the pair of their readouts. `valid_iff` identifies a valid organized present with an admitted coupled start, a synchronous step and an admitted successor. `hidden_route_exact` lifts every unlabelled admissible route of the visible component when it ignores the partner's readout, every permitted visible step can be accompanied from every compatible joint state, and every admitted visible state has a compatible partner. This is stronger than merely finding some compatible hidden state separately at each instant. The companion [RMoore](../../sources/BookIII-preparation/replay/Dynamics18/ASIMath/RMoore.lean) proves `abstrB_strict_loss`: hiding a feedback limit switch permits abstract position 3 although the coupled system remains at position at most 2. These are source-inspected historical Dynamics18/ASI results on its Cascade 3.0.0 baseline, not results freshly replayed or transferred to N-r2 by this review. They supply an actual stateful rival and an exactness premise with which A11's static substitution, formation and retention should be compared.

The external-theory account lists authors and theory names without particular works, passages or developed source comparisons. It supports the statement that established ideas oriented the work. It does not evidence the requested deep learning of bodies of theory or make the suggested stateful/branching alternatives teachable. This is a substantive continuation of the existing broad question, not a bibliography quota.

## Live research memory

Seven existing parent records receive the reviewed findings and qualifications: exterior state, interface adequacy, correlated route summaries, whole/part reach, sufficient retained information, formation operations, and bearer degrees of freedom. Original proposals and open status remain. The source return stays separately identifiable and unadopted.

| Existing research home | Evidence and question retained |
| --- | --- |
| [Exterior evidence and composed conditions](../../RESEARCH/records/R-20261202-state-through-interfaces.md) | General traversal/substitution, current versus future distinctions, and the broader stateful inquiry |
| [Interface adequacy](../../RESEARCH/records/R-20261201-interface-adequacy.md) | Declared consumers, permitted contexts, accessible endpoints and obtainable records |
| [Correlated route summaries](../../RESEARCH/records/R-20261201-correlated-route-summaries.md) | Complete joint images versus marginal/edge pooling; economical sufficient representations |
| [Whole/part reach](../../RESEARCH/records/R-20261202-b3-pa-b05-reach-between-whole-parts.md) | Derived whole criteria, actual predecessor scope and the remaining open-whole obligations |
| [Sufficient records and growth](../../RESEARCH/records/R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md) | Agreement/retention, mixed languages, self-update and feasible access |
| [Formation and operations](../../RESEARCH/records/R-20261202-state-formation-operations.md) | Target-sensitive formation, enabled robust viability, histories and consequential operations |
| [Bearer and degrees of freedom](../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md) | Carrier-plus-views as a live architectural candidate alongside substantive rivals |

The most consequential unresolved connection is now clearer: **how do attributed, uncertain and changing component conditions support compositional views that remain adequate for observations, interventions and revision?** Static port substitution and deterministic retention illuminate that question from different sides. The richer preparation, actual A07 operations, correlated families and stateful behavior need to meet them in the mathematics. This review preserves that broad inquiry without automatically turning it into another commission.
