# B3-A08 — managing review and live questions

**Reviewed December 2, 2026 (America/New_York); provisional research, not adoption.** The return substantially answers the broad [issued brief](README.md): it learns connected theories, develops general Lean mathematics and allows criticism to change both definitions and results. It earns a serious discussion of state, formation and operations. It does not settle a universal ontology of state, the irreducibility of whole-level attribution or the organization of the books.

Will's [current direction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#live-questions-without-permanent-tracks) asks us to keep mathematical questions available in the research register instead of automatically replacing a returned commission. This review reconciles the return with that working memory. **No successor commission is issued.**

## Sources and verification

| Source | Identity |
| --- | --- |
| Return | [PR #32](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/32), head `5527db8e96987a98d45e7d52a043065be5180bd2` |
| Research base | `a55503a78af2507dab09d974972ab513afb0ce70`, branch `research/b3-a08-organized-state` |
| Actual files | [Explanation, six investigator modules and critic probe](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/5527db8e96987a98d45e7d52a043065be5180bd2/COMMISSIONS/B3-A08/organized) |
| Internal critique | [CRITIC.md at the returned head](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/5527db8e96987a98d45e7d52a043065be5180bd2/COMMISSIONS/B3-A08/organized/CRITIC.md), including consequential repairs incorporated by the investigator |
| Mathematical comparison | Exact [N-r2 foundation receipt](../B3-A01/FOUNDATION_LOCK.md); historical Second Assembly preparation remains a separately identified source |

**Independent source-bound verification passed:** all seven returned Lean modules were freshly elaborated at that exact head against the verified N-r2 foundation. All four compiler controls passed. The persisted-declaration audits covered 450 declarations, found no `sorryAx`, and reported only `Quot.sound`, `Classical.choice` and `propext`. The [full verification record](review/SOURCE_BOUND_VERIFICATION.json) distinguishes fresh research elaboration from the reused, identity-checked foundation build; this run did not rebuild the foundation. The checker uses `hasSorry` diagnostics as well as the persisted-declaration audit; explicitly suppressed anonymous examples fall outside the latter's scope.

The command was `python3 -I -B scripts/research-lean.py check --base a55503a78af2507dab09d974972ab513afb0ce70 --json-out …`, using an existing correctly pinned dependency cache. Reading a proof, checking its elaboration and validating its interpretation are different evidence. The additional algebraic examples in this review are analytical arguments; they are not represented as new Lean theorems.

## What advances the inquiry

| Development | Result worth carrying forward |
| --- | --- |
| Whole criteria | `conj_iff_splits` identifies group-local conjunction with closure under gluing. `splits_meet` and finite-coordinate `exists_finest` give a general factorization theory; `splits_two_iff_rect` connects it directly to N-r2 rectangularity. |
| Correlated families | `Correlated.no_meet` shows that relative factorization can have incomparable answers. Positive meet results return for groupings respecting the admitted family's correlations. The critic's hull theorem characterizes the relative problem exactly. |
| Formation and continuation | `formedN`, `viab_fixed`, `viab_greatest_fixed`, `viab_eq_of_stable` and finite-state `viab_eq_iInter` distinguish admission, finite continuation and a viability kernel. They supply a useful account of the preparation's formation/response junction. |
| Operational state | `Chain.config_insufficient` and `History.retained_matters` show why pending events or retained history matter for selected operations, even with the same active configuration. Constraint deadlock and an instantaneous causality cycle are distinguished. |
| Feedback | The historical real-analysis core is freshly transferred to N-r2 and extended. `unified_exists_unique`, `unified_rate` and `unified_tolerance` cover a nonlinear pooled response under a uniform incremental-slope bound, including some positive-feedback loops. |
| Capacity and contribution | The redundant-barrier example separates but-for influence, equipped capacity, value-level capacity and a minimal joint but-for cause. This is useful preparation for an actual contribution theory. |

The internal critic did real mathematical work: restoring a positive relative meet theorem, exposing the difference between conjunctive and disjunctive decomposition, distinguishing capacity from actual causation, unifying the feedback routes and correcting the account of step semantics. The managing review finds further qualifications, including one remaining mismatch with the cited constructive semantics.

## 1. Factorization is relative to coordinates and operations

The strongest proved canonical result is a **finest conjunctive splitting of a nonempty criterion over finitely many supplied coordinates**. The coordinate value types need not be finite. The result removes arbitrariness in grouping those coordinates; it does not establish a preferred physical decomposition or identify a whole's natural parts independently of its presentation.

For a small illustration, the Boolean criterion `x ≠ y` does not split into a conjunction of one predicate on `x` and one on `y`. Under the invertible coordinate change `u = x XOR y`, `v = y`, it becomes simply `u = true`. The underlying cases and criterion are unchanged. The new coordinate mixes the original meanings, so this algebra does not establish that the change is acceptable for a physical attribution. It exposes the live question: **which changes of presentation preserve the meanings, local operations, interventions and observations that matter?**

The critic's parity example proves failure of unary conjunctive and disjunctive decomposition. Calling it prime interaction in the established disjoint-support theory is too strong. Standard maximal disjoint-support decomposition distinguishes AND, XOR and PRIME nodes, with canonicity qualified by complementation; see Mishchenko, Brayton and Chatterjee, [Boolean Factoring and Decomposition of Logic Networks](https://people.eecs.berkeley.edu/~alanmi/publications/2008/iccad08_lp.pdf), §2, Theorem 2.1. A narrower AND/OR-based notion is possible, but must be named as such. `Route.isolates_tree` correctly displays A05's particular read-once expression; it proves no general tree-existence or uniqueness theorem.

Two smaller scope repairs matter. `Critic.Infinite.no_finest` shows that a finest splitting need not exist with infinitely many coordinates, not that none ever exists. `relSplits_iff_hull` is an exact semantic characterization for arbitrary sets and types, not an effective decision procedure. Groupings respecting the family's correlations form a useful restricted problem; choosing that problem itself needs an interpretation.

## 2. Formation is not one chain containing every notion of invariance

Write `A` for admission. The actual existential-continuation chain is `A ⊇ formedN 1 ⊇ formedN 2 ⊇ …`. The set `formedAt x` uses a fixed input; the union of those slices is `formedN 1`. The historical formed-present carrier also contains response data, so its connection with this condition set is through projection and the existence-of-successor characterization, not literal equality of carriers.

`Viab` is the greatest admissible set permitting some input and some successor within itself. The equality with the intersection of the finite-depth chain is proved for **finite state type**; the critic supplies an infinite countdown counterexample. Finitely deep possible continuations do not always assemble into one indefinitely continuing behavior.

`Inv` uses “for every input, there exists a response” and `inv_sub_viab` requires a nonempty input type. `AInv` uses “every actual successor remains inside,” which can hold vacuously at a deadlock. These are different quantifier patterns, not consecutive members of one descending chain. Choice, nondeterminism and the availability of a successor must be stated before assigning a kernel its intended meaning. The return discusses four input/response quantifier patterns but does not develop all four into equally complete theories.

`passive_viable` correctly models persistence by a stutter. Passive conditions are not thereby excluded by viability; the remaining docstring listing passive conditions among those removed should be corrected. `response_not_function` gives a nondeterministic example where a formed condition does not determine the realized response. It does not prove that every system needs an additional irreducible response primitive.

## 3. A least emission set is not automatically an Esterel constructive step

The formal fixed-point mathematics is valid: a monotone map on event sets has a least fixed point. But `Step.Selfish.causal_empty` selects the empty emission set for the self-triggering rule `f / f`, while the prose calls this the constructive step.

Berry's [The Constructive Semantics of Pure Esterel](https://www.college-de-france.fr/media/gerard-berry/UPL1145408506344059076_Berry_EsterelConstructiveBook.pdf), draft version 3, gives the corresponding program P4 on printed p. 30 and explicitly rejects it constructively in §4.2.2, p. 40. Both presence and absence are logically consistent, but neither has the required constructive justification. Esterel's partial-information analysis establishes must/cannot facts; choosing the least set under inclusion is a different semantics.

Retain `lfp_consistent` and `lfp_least` as **least-consistent emission semantics**. Either develop a correspondence with a precisely stated fragment of constructive semantics, or keep the two accounts distinct. The current return does not establish that correspondence, even for all its negation-free examples. The useful broader question concerns what selects an operationally justified response from the mathematically consistent ones.

## 4. The feedback theorem is a strong sufficient guarantee

For the supplied equation

`pool(s) = target(u − h s)`,

the theorem assumes a continuous pooled response with lower slope `m > 0`, a continuous target with downward-slope bound `c` (a real parameter, not required to be nonnegative), gain `h ≥ 0`, and `c h < m`. The residual is then uniformly increasing with lower slope `m − c h`. On the whole real line this earns existence and uniqueness. With a target Lipschitz bound `Λ`, it also earns

`(m − c h) |s − s′| ≤ Λ |u − u′|`.

The rate inequality itself is proved without assuming a positive margin; dividing it into a useful inverse bound requires that positivity. This is substantial progress, especially the transfer of environmental tolerance into a whole-condition tolerance. It is not a necessary characterization of all well-posed loops. Two analytical counterexamples make the distinction precise:

| Loop | Outside the strict guarantee | Actual behavior |
| --- | --- | --- |
| `pool(s)=s+s³`, `target(y)=−y`, `m=c=h=1` | Boundary `c h=m` | The equation reduces to `s³=−u`: one solution for every drive. The inverse fails any local Lipschitz bound at zero. |
| `pool(s)=s`, `target(y)=−2y`, `m=h=1`, `c=2` | `c h>m` | The equation reduces to `s=2u`: one solution with a global Lipschitz bound. |

For the first, `pool(t)−pool(s)=(t−s)(1+t²+ts+s²) ≥ t−s` when `s≤t`; the claimed lower slope really is available. At drives `u=ε³` and zero the response difference is `|ε|`, which rules out a uniform Lipschitz ratio near zero. Thus the return's boundary examples of no solution and many solutions describe possible failures of the guarantee, not a complete boundary classification.

Strong monotonicity applies to the residual as a function of `s` at fixed `u`. An incremental-passivity interpretation needs explicitly chosen ports and supply pairing. It does not imply passivity of `u ↦ s`: the return's own small positive-feedback example has `s=−u`. Nor does a unique balance establish temporal stability. For instance, `s=2(u−s)` has one equilibrium; the iteration `s[n+1]=2(u−s[n])` has error multiplier `−2`, while the relaxation equation `ds/dt=2u−3s` converges for constant drive. A temporal law changes the question.

The return correctly says that its Lean feedback theory does not prove energy or trajectory statements. Preserve that restriction when using its stronger descriptive language. The historical organized-channel and history wrappers are not all transferred by re-proving their real-analysis core.

## 5. Encodings and causal readings retain supplied structure

`Sections.sigma_equiv_padded` faithfully encodes varying membership even when a coordinate already has an absence-like value: outer `none` can mean nonmember and `some none` a member with no reading. It is **flattening these two tags**, as in `Flatten.flat`, that loses the distinction. The theorem assumes a fixed ambient member type and a fixed family of coordinate types. `regroup` is a free-product equivalence, not a theorem about changing meanings, wired composition or preservation of admitted subfamilies. Raw compatible assignments can glue; admission laws may obstruct that gluing.

`Contribution.CanMatterAt` retains a participant's actual value but may change the rest of the actual configuration. It is value-level capacity to matter, not proof of actual contribution under a causally legitimate contingency. `Over.pair_minimal` has the advertised shape of a minimal joint but-for cause in a flat model. Structural equations, admissible interventions and historical or physical interpretation are not supplied by the configuration-set definition. `duty_free` reflects a freely supplied duty predicate. Some docstrings and the returned G01 record still use the superseded contribution terminology; the live register uses the corrected reading.

## What remains available for discussion

The return improves several connected questions:

- How do meaningful conditions, enabled responses, realized responses and inquiry states relate without silently identifying their carriers?
- What changes of coordinates, organization or level preserve attributional meaning and the operations we want to perform?
- Which compatibility laws survive composition, hiding, regrouping and passage to histories? When does projection lose a common witness?
- What turns a consistent balance or event assignment into a selected, causally justified or dynamically stable response?
- Which summaries preserve current answers, future operations, intervention questions and later evidence revision? These can demand different retained information.

These belong in existing research memory, where A07, A09, A10 or a later discussion can use them. They do not establish a mandatory next project. The general splitting/rectangularity relationship may ultimately have a Book I or II home; the admission/continuation distinction may improve the opening of Book III. Those are research opportunities, not adopted changes of architecture.

## Register reconciliation

The returned four record additions contain stale overstatements: a single chain including invariance, a fixed-input formed present identified with the whole first stage, contingency capacity called actual contribution, and decomposition blocks called natural parts. The managing update preserves their positive evidence with the corrections above, pins the return and links this review.

The existing state-formation, state-through-interfaces, PA-B04, PA-B06, PA-G01, PA-G02 and PA-D07 records carry the connected findings. PA-G01 and PA-G02 are reopened from their historical deferral because broad research has now actually studied them; this creates no release requirement or compulsory sequence. Historical sources and unmet questions remain. Nothing in this review closes a parent inquiry or adopts the provisional mathematics.
