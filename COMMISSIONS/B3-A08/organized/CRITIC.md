# B3-A08 `organized/`: independent critic's report

**Scope.** I reviewed `Sections.lean`, `Grouping.lean`, `Formation.lean`, `Step.lean`, `Feedback.lean` and `Contribution.lean` against the A08 commission, the B3-REOPENED findings and the A04/A05 reviews. I also read the historical sources the modules cite: `CoupledFormation.lean` (`formed_iff_hasSucc`, `RMoore.couple`) and the N-r2 `Cascade/Assembly.lean` (`Rect`, `Difunctional`, `join`). This is provisional Phase A criticism; nothing is adopted.

**Probe.** `CriticProbe.lean` is in this directory. It restates the needed definitions verbatim from the investigator's modules, contains no `sorry`, and `/tmp/chk.sh CriticProbe.lean` elaborates it against N-r2 with no errors or warnings. Theorem names below refer to that file unless they are prefixed with an investigator module name.

Severity scale: **consequential** means the framing, a definition or a claimed interpretation should change. **Qualification** means a claim is true but stated more broadly than it is proved, or its source attribution needs narrowing. **Minor** covers presentation issues.

---

## Findings

### 1. Relative splitting has a canonical test and a positive meet theorem. The "no canonical answer" conclusion is overstated. (consequential)

**Claim challenged.** `Grouping.lean`'s docstring says: "On a correlated admitted family the canonical answer is lost… Which participants a whole criterion 'concerns' then depends on how the correlation is represented."

**Argument.** `Correlated.no_meet` is correct. Its two incomparable answers, however, share one feature: each grouping cuts the correlation that defines Γ itself (`Correlated.Γ_not_splits_g₁`, `Correlated.Γ_not_splits_g₂`). The probe proves three positive results.

- `relSplits_iff_hull` gives a canonical test for any Γ. Let the *product hull* `hull blk D` be the product of the block projections of D; it is the least splitting superset (`hull_min`). Then `RelSplits blk Γ C` holds iff `hull blk (C ∩ Γ) ∩ Γ ⊆ C`. Relative splitting is therefore decided by a single canonical object. The local conditions are never arbitrary; the hull projections can always be taken.
- `relSplits_iff_splits_inter`: if Γ splits along `blk`, then relative splitting is exactly ordinary splitting of `C ∩ Γ`.
- `relSplits_meet_of_splits`: among groupings along which Γ itself splits, the meet theorem returns. A finest relative splitting therefore exists inside that class: with finitely many coordinates, apply the investigator's `exists_finest` argument to `C ∩ Γ` above Γ's own finest splitting.

The non-canonicity is real only for groupings that cut Γ's correlated blocks. That matches the commission's distinction: once an admitted family correlates two coordinates, a grouping that separates them is no longer a grouping of independent participants.

**Recommendation.** Replace "the canonical answer is lost" with this theorem: canonical relative to groupings compatible with Γ's own finest splitting, and possibly non-canonical, though decidable by the hull test, for groupings that cut Γ's correlation. There is a close analogy in Willems' behavioural theory. `RelSplits` asks whether `C ∩ Γ` is implementable by a decentralized, product-form controller interconnected with the plant Γ. The hull plays the role of the canonical controller (van der Schaft 2003; Willems–Trentelman implementability). I offer this as an analogy that is worth checking, not as an identity I have verified.

### 2. "Finest splitting = Parikh; Kourousias–Makinson" needs narrowing. Finiteness is essential for configuration sets. (qualification, bordering consequential for citation)

**Claim challenged.** `exists_finest` is called "the configuration-set form of Parikh's finest-splitting theorem (Parikh 1999; Kourousias and Makinson 2007)".

**Argument.** Parikh proved the finite-language case. Kourousias–Makinson's contribution was the *infinite* case, through parallel interpolation ([JSL 2007](https://philpapers.org/rec/KOUPIS)). That result does not transfer to arbitrary configuration sets. `Infinite.no_finest` uses the finitely-supported configurations on `ℕ → Bool`. They split along every grouping with finitely many blocks (`Infinite.splits_of_finite`) but along no grouping with singleton blocks, so no finest splitting exists. The infinite logical theorem works because the model sets of theories are closed (compactness); this set is not closed.

The semantic analogue is already named in the literature: Schlechta, ["Factorization (Splitting)"](https://arxiv.org/abs/0712.4360) (2007). It is also the standard prime decomposition of a relation as a Cartesian product over a partition of its attributes (database and relational-clone literature; cf. [Logical reduction of relations](https://arxiv.org/abs/2406.14094)). For two blocks the investigator correctly identifies it with N-r2 `Rect`.

**Recommendation.** Cite Parikh (finite) and Schlechta's factorization. State that the K–M infinite theorem corresponds only to *closed* configuration sets. Keep `[Finite ι]` as an essential hypothesis, not a convenience.

### 3. A conjunctive "atom" cannot distinguish redundancy from interaction. "The series route is an atom" invites a wrong reading. (consequential for interpretation)

**Claim challenged.** In `Route.finest`, "The series route is an atom of the criterion's finest splitting". The docstring also says the finest splitting tells "which groups a whole criterion actually concerns".

**Argument.** `Splits` is closure under *conjunctive* factorization only. The probe shows two cases.

- The route `¬t ∨ ¬v` and the parity coupling `t ≠ v` are both conjunctively prime (`Atoms.route_atom`, `Atoms.parity_atom`).
- The route's complement splits along singletons (`Atoms.route_compl_splits`), so the route is a *disjunction of unary conditions*. Parity is neither a conjunction nor a disjunction of unary conditions (`Atoms.parity_compl_not_splits`).

A05's isolation criterion `(trap ∨ valve) ∧ plug` is therefore a *read-once* formula: every participant is a leaf of a canonical decomposition tree. Redundant alternatives (a route) and genuine coupling (a balance or parity) land in the same conjunctive atom. The theory that separates them already exists: disjoint-support or modular decomposition of Boolean functions and relations (Ashenhurst–Curtis decomposition; read-once functions and their unique decomposition trees). It yields a canonical *tree* with ∧, ∨ and prime nodes rather than a single partition.

**Recommendation.** Rename the result to "finest *conjunctive* splitting". Add the dual (`Splits blk Cᶜ`), and treat the alternating ∧/∨ decomposition tree as the canonical object for "what a whole criterion concerns". Then "not partwise" can be classified as conjunctive-only, read-once, or prime-interactive. That distinction bears directly on Will's question about whole conditions that do not distribute.

### 4. `PivotalUnder` is not Halpern–Pearl actual causation, and it over-attributes. (consequential)

**Claim challenged.** `PivotalUnder` is "contribution under a contingency, after Halpern and Pearl", and overdetermination is called "a known disagreement in the theory of actual causation".

**Argument.**

- The definition requires only *some* configuration `w` with `w i = x i` at which `i` is but-for. Everything else about the actual `x` is discarded. `pivotalUnder_reads_only_value` proves that, for `x ∈ Γ ∩ C`, `PivotalUnder Γ C i x` depends only on the value `x i`. That is a type-level or general-capacity notion ("this value of `i` can matter for C"), not actual contribution.
- HP's AC2(b), in the original and updated versions, requires that C stay true when the actual value of `i` is combined with every sub-contingency while the remaining variables keep their actual values. The modified 2015 version holds all other variables at their actual values. That collapses to but-for in a flat model and treats overdetermination by making the *conjunction* the cause, with each conjunct "part of a cause".
- `Redundant` gives the counterexample. With `C = x₁ ∨ (x₀ ∧ x₂)` at the actual configuration `(1,1,0)`, `x₀` is `PivotalUnder` (`Redundant.under`) and not but-for (`Redundant.not_butfor`). Every contingency that makes `x₀` pivotal violates AC2(b) on the sub-contingency `{x₁}` (`Redundant.no_hp_contingency`). The idle disjunct is counted as contributing.
- Further, Γ is a set of configurations with no structural equations. HP is defined over causal models, where the distinction between endogenous and exogenous variables and the use of interventions does real work. On a correlated Γ, "flip only `i`" may leave Γ, which `Pivotal` silently treats as "no witness".

**Recommendation.** Rename `PivotalUnder` to something like `CanMatterAt` (a value-level capacity), placed between `Pivotal` and `Equipped`. Either implement an AC2(b)-style condition or explicitly drop the HP attribution. Note that the overdetermination verdicts differ across the HP versions themselves, not merely between "notions". If the Contribution study is to bear on later role, it needs a structural-equation layer (A07/A10 territory) rather than bare configuration sets.

### 5. The two feedback routes are one theorem. "Neither contains the other" is true but misleading. (consequential: a stronger theorem)

**Claim challenged.** The docstring says there are "two independent well-posedness routes… The sign of the loop does not decide well-posedness; the class of hypotheses does."

**Argument.** `unified_exists_unique` covers both routes. Suppose the pooled slope is `m`, the target's *downward* slope is at most `c` (that is, `tgt y − tgt y' ≥ −c (y − y')` for `y' ≤ y`), `h ≥ 0` and `c h < m`. Then the loop residual has slope at least `m − c h > 0` and a unique solution for every drive. This is the one-dimensional case of the strong-monotonicity (Zarantonello/Minty–Browder) theorem.

- The monotone route is `c = 0` (`monotone_route`). It needs only `h ≥ 0`, not `h > 0`.
- Any Λ-Lipschitz target has `c = Λ`. The small-gain route therefore holds for a *nonlinear* pool with slope `m` (`small_gain_nonlinear_pool`). The investigator's linear-pool Banach version is a corollary (`small_gain_route`).
- The investigator's failure regimes (`Regimes.continuum`, `Regimes.none`) sit exactly on the boundary `c h = m`.

The sign of the loop matters through `c`: what decides well-posedness is the net incremental slope `m − c h`. The two routes are not independent classes; the monotone part is free and only the antitone part is charged against the pooled slope. The same reasoning gives sensitivity `(m − c h)|s − s'| ≤ Λ |u − u'|`, which would generalize `loop_rate` and `tolerance_margin` beyond monotone targets. I did not formalize that sensitivity bound.

**Recommendation.** Present the unified theorem as the result and the two routes as corollaries. Relate it to incremental passivity and strong monotonicity. That is the honest name for the "technical passivity" the commission asks to distinguish, and it makes the connection precise rather than terminological.

### 6. `Inv` is not Aubin's invariance kernel, and quantifier patterns need an owner. (qualification → consequential for the PA-B04/G01 junction)

**Claim challenged.** `Inv T` is called "the invariance (discriminating) kernel".

**Argument.**

- Aubin's invariance kernel requires *every* evolution to stay in K. `Inv` (for every input there exists a response) is the pattern of Cardaliaguet's discriminating kernel, in which the environment chooses the input and the system chooses the response. `Kernels.inv_not_aubin` shows that a condition can lie in an `InvDomain` and in no Aubin-invariant set, because one admissible input has an inadmissible response.
- The replay's `RMoore.step` is relational, so this matters. A deadlock-free *possible* response (∃) and a guaranteed *safe* response (∀) answer different questions. `Viab` treats inputs existentially as controls, while the replay treats inputs as exogenous references. The replay's own notion is `formedAt x` per input, which sits between the ∀-input and ∃-input chains. It is not "the first member of one descending family": there are at least four kernels (∃/∀ input × ∃/∀ response), and which one fits depends on who chooses inputs and responses.

**Recommendation.** Fix the terminology. Develop the four kernels with their inclusions (the `preAll` chain is defined but unused). State that "formed present at input x" is an input-indexed slice. The PA-B04/G01 answer then becomes more precise: a condition meaningful before response is an admitted condition, and the formation notions are distinct predicates parameterized by an assignment of choice to the environment, the system or nondeterminism.

### 7. Saint-Pierre's convergence needs its hypothesis. The probe supplies the missing counterexample. (qualification)

`viab_eq_iInter` assumes `[Finite S]`, correctly. The prose ("Saint-Pierre's stopping rule… the kernel is the intersection of the chain") should say that this fails without finiteness or compactness. `Kernels.root_formed_not_viab` gives a root formed to every finite depth that is not viable (it chooses any countdown length and then deadlocks). In Saint-Pierre's setting, upper semicontinuity with compact values is the hypothesis that does the work. Recommend recording this as the converse failure.

### 8. "Deadlocked, passive or terminal" conflates passivity with deadlock. (qualification)

`Formation.Example.T₁` reads its responseless condition as "a deadlock, a terminal or a purely passive condition, depending on interpretation". A passive condition (a seal holding, retained tension) is normally modelled with a stutter or self-loop response, and is then viable and formed. Will asked about passive conditions mattering *without active switching*, which differs from conditions *with no admissible continuation*. Recommend dropping "passive" from that gloss and adding the stutter case explicitly. Otherwise a reader may conclude that the formation notions exclude passive conditions, which they do not.

### 9. Step semantics: the abstraction is closer to Esterel than to Pnueli–Shalev, and the Compose example is not the Huizing–Gerth phenomenon. (consequential for interpretation)

**Claims challenged.**

- The docstring says "a set of generated events consistent with what it generates — a fixed point — built causally".
- It calls `Compose.parts_total_whole_not` "the event-level counterpart of the replay's `RMoore.not_total_couple` deadlock".
- It says "Huizing–Gerth showed causality, synchrony and compositionality cannot all be had".

**Argument.**

- *Pnueli–Shalev steps are sets of transitions, not event sets.* Their causal steps are selected among globally consistent fixed points by *inseparability*, which handles negated triggers; the step map is generally non-monotone, and conflicting transitions give genuine choice. The module's `F : Set Ev → Set Ev` assumes every enabled transition fires deterministically. Its causal result (`lfp_least`) covers only monotone reactions, which have no negation, so it does not formalize P–S causality where it matters. Read as fixed points of signal emission, `Selfish` (two solutions) and `Paradox` (none) are the Esterel/constructive-circuit phenomena: non-determinism and non-reactivity in Berry's constructive semantics and Shiple–Berry–Touati. Those are the closer comparators.
- *Compose is not the replay's deadlock.* `RMoore.couple` is Moore-style: each member reads the partner's *previous* readout. That is already the delayed, STATEMATE-like convention, so instantaneous causal cycles cannot arise there. Its deadlock comes from the joint admissibility `R` excluding all successors, which is a constraint failure. `Compose` fails through an instantaneous cyclic dependency with negation, which is a causality failure. These are different mechanisms with different repairs: relaxing `R` versus adding delay or constructive analysis. The replay thus contains both conventions: `RMoore` is delayed, while `Feedback`'s loop equation is an instantaneous algebraic loop. That observation is worth stating.
- *Huizing–Gerth.* Their impossibility concerns semantics whose observations are *purely sets of events* (a "simple, single-levelled" domain). Richer domains achieve all three properties: Lüttgen–Mendler give a fully-abstract compositional P–S semantics via intuitionistic Kripke models. Compose is an existence failure, not a compositionality failure. It does not exhibit the Huizing–Gerth phenomenon, which is about equal responses failing to be preserved by parallel composition.
- *`Chain.differ`* contrasts the synchronous hypothesis with the STATEMATE *step*. STATEMATE's asynchronous time model runs a *superstep* to stability, after which the configuration is `(A₁, B₁)`, as under synchrony. "The state after the event" depends on step versus superstep granularity as well as on same-step versus next-step. `Chain.config_insufficient` (status includes pending events) is correct and well chosen.

**Recommendation.** Retitle the abstraction as an event-emission fixed point, cite Esterel's constructive semantics, and either model P–S transition-set steps with inseparability or say they are not modelled. Re-describe Compose as a causality-cycle failure and contrast it explicitly with the replay's constraint deadlock. Qualify Huizing–Gerth by its semantic domain and cite Lüttgen–Mendler.

### 10. `Sections.lean`: true but thin. Its "regrouping" remark contradicts `Grouping`. (qualification)

- `sigma_equiv_padded` is the standard equivalence `Σ m, Π_{b∈m} St b ≃ Π_b Option (St b)`. `regroup` is currying over fibres. Both are correct; calling them a "strong reconstruction" overstates their weight.
- The two themes do not meet. `regroup` acts on *total* assignments, not on borne conditions `Asg St m` over varying membership, and it carries no admissibility. The replay's `valid3_iff_nested` is the substantive wire-aware regrouping, because it must route shared assignments and preserve admissibility. "Nesting is lossless" is true only for free products.
- The docstring says "a 'whole-level' verdict obtained by regrouping is a fact about the chosen grouping, not about the configurations". `Grouping.exists_finest`, however, shows that the finest conjunctive splitting *is* a fact about C alone. Recommend reconciling the two: groupings are representational, but the finest one is not.
- `Flatten.conflates` makes the right point, which A07's attribution work should pick up. Restriction is functorial (`res`), but no gluing or sheaf condition is stated. The interesting failure, where compatible local borne conditions on overlapping memberships do not glue into an admitted joint condition, is exactly where the B3-REOPENED "correlation lost by projecting first" warning lives. That is a natural next theorem.

### 11. Minor

- `Contribution.Over.duty_free` holds by construction: `Duty` is a free structure. It demonstrates nothing beyond the definition. Say "duty is supplied by definition here".
- `Formation.Example.field_changes` is the trivial fact that restricting the domain restricts the image. It is fine as an illustration but should not be presented as evidence.
- `splits_trivial` / `splitsS_top`: for empty ι and empty C, the one-block grouping "splits" while `SplitsS ⊤` needs nonemptiness. This is harmless, but the asymmetry is why `hne` appears.
- `Feedback.loop_exists_unique` assumes `0 < h`; `0 ≤ h` suffices (`monotone_route`).

---

## What I found sound

- `conj_iff_splits`, `splits_meet` (with no nonemptiness or finiteness assumption, which is neat), `exists_finest`/`finest_unique` under `[Finite ι]`, and `splits_two_iff_rect` as a genuine bridge to N-r2 `Rect`.
- `Route.not_splits_of_separates`, which correctly generalizes A05's obstruction to *every* grouping that separates trap from valve. `Correlated.no_meet` is a correct and instructive countermodel; finding 1 refines its interpretation rather than refuting it.
- The `Formation` lattice facts (`viab_fixed`, `viab_greatest_fixed`, `viab_eq_of_stable`, `viab_eq_iInter`), and the main conceptual move: treating admitted / formed-at-x / n-step / viable / realized-edge as distinct carriers with maps between them. `response_not_function` correctly records that a realized response needs its own carrier. This is a sound way to keep the PA-B04/G01 junction open without collapsing it.
- The fresh re-proof of the replay's feedback core on N-r2's Mathlib pin (`loop_slope`, `loop_rate`). The global existence observation (brackets come from domain restrictions, not from the loop) is correct and useful. `tolerance_margin` is a good derived-tolerance result. The regimes are correct countermodels.
- `Step.Chain.config_insufficient` correctly identifies STATEMATE's status as configuration plus pending events. The `Paradox` and `Selfish` examples are correct as event-fixed-point facts.
- `Contribution`'s implication chain (`pivotal_imp_under`, `under_imp_equipped`) and the overdetermination example are correct as stated mathematics; only the HP attribution of `PivotalUnder` fails.
- The modules are disciplined throughout about saying "nothing adopted" and naming supplied laws.

## Summary of probe theorems (`CriticProbe.lean`)

| Theorem | Bears on |
| --- | --- |
| `relSplits_iff_hull`, `hull_min`, `splits_hull` | Finding 1: canonical relative test |
| `relSplits_iff_splits_inter`, `relSplits_meet_of_splits` | Finding 1: meet theorem when Γ splits |
| `Correlated.Γ_not_splits_g₁/g₂` | Finding 1: the countermodel cuts Γ |
| `Infinite.no_finest`, `Infinite.splits_of_finite` | Finding 2 |
| `Atoms.route_atom`, `parity_atom`, `route_compl_splits`, `parity_compl_not_splits` | Finding 3 |
| `unified_exists_unique`, `monotone_route`, `small_gain_nonlinear_pool`, `small_gain_route` | Finding 5 |
| `pivotalUnder_reads_only_value`, `Redundant.under/not_butfor/no_hp_contingency` | Finding 4 |
| `Kernels.inv_not_aubin` | Finding 6 |
| `Kernels.root_formed_not_viab` | Finding 7 |
