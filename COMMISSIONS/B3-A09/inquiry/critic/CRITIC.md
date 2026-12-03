# B3-A09: independent critic's report

## Scope

**Read.**
- The commission `COMMISSIONS/B3-A09/README.md` and `SOURCES.md`.
- `COMMISSIONS/B3-A06/REVIEW.md` and `B3-A06/observability/CRITIC.md`.
- The investigator's five modules, unchanged: `Experiments`, `LinearRecovery`, `Observers`, `InformationStates` and `Probabilistic`.
- The N-r2 bodies of `Resolves`, `resolves_iff_factor`, `SuffOn`, `Recognizes`, `image_update_iff` and `updated_field_recoverable_iff` (`/tmp/r2src/NATIVE/LEAN/Cascade/{Observation,Sufficiency}.lean`).
- A06 `Filter.lean`: `post`, `filt`, `consistent_eq_filt` and `post_image_update_iff`.

I did not read any investigator README. Two files in `inquiry/` are not in my brief: `SOURCE_JUDGMENTS.md` and `check.py`. I did not read either.

**Fetched myself** (2026-12-02). Short quotations were checked through fetch summaries.
- PNAS 2022: arXiv 2201.07256v1 (abs page, full text). Eqs. 3–5, the observer form, structured `C`/`F`, the genericity claim.
- Montanari–Duan–Motter: arXiv 2402.03245v2 (HTML). Theorem 1, Corollary 1, Example 2.
- Zhang–Fernando–Darouach: arXiv 2409.17100v1 (HTML). Definition 3 and Example 1, including its matrices.
- Kalman 1960: the Lukesh transcription hosted at cs.yale.edu. Theorems 1, 1-a and 2, and the Corollary.
- Hermann–Krener 1977: the IEEE scan hosted at liu.se, §III.
- Bertsekas–Rhodes 1971: mit.edu/people/dimitrib. Eq. (3), Eq. (11) and the tracking-problem reduction.
- Åström–Murray ch. 7: only the Caltech wiki summary and search results, which give the error dynamics `(A−LC)` and observability as the condition for eigenvalue assignment. I did not re-read the chapter PDF.

**Produced.** `critic/CriticProbe.lean` (namespace `B3A09.Critic`). It imports `LinearRecovery`, `Observers`, `Experiments` and `InformationStates`, and elaborates with no errors and no `sorry`. The official check result is reported at the end.

## Reconstruction (my own statement)

1. **LinearRecovery.**
   - Kernel recovery holds on linear subspaces, and a recovery map then exists.
   - Finite horizons stabilise by `dim V`.
   - The eigenvector PBH test is necessary in general and sufficient for `K`-diagonalisable `A`.
   - A two-parameter static pattern recovers its target only on a proper algebraic set.
   - Linear recovery is equivalent to a Lipschitz bound. That bound can be arbitrarily bad, and it fails outright for `x³`.
2. **Experiments.**
   - With repeatable, non-destructive experiments, adaptive strategies never beat the joint record.
   - Destructive tests can make adaptivity necessary.
   - Under additive output structure, one input distinguishes two states iff every input does; this is HK's linear remark. A bilinear system breaks that.
   - Excitation is needed to identify a parameter.
   - An intervention can identify the organization while hiding the present state.
3. **Observers.**
   - The Luenberger error is `(A−LC)^n e₀`.
   - Deadbeat and contraction bounds; convergence without resolution.
   - Detectability is necessary for a real eigenvalue `|μ| ≥ 1`.
   - Functional-observer closure ⇔ `ker F ⊓ ker C ≤ ker FA`. The "Darouach" variant adds `ker CA`.
   - The shift example needs augmentation; the full history closes.
4. **InformationStates.**
   - An exact summary update exists ⇔ the summary resolves its successor.
   - Iteration works on a closed collection; a reachable-state example.
   - The DP cost-to-arrive satisfies `inf` = DP, and its strict sublevel sets are strict budget sets.
   - The set filter is the 0/∞ shadow of the cost-to-arrive.
   - A known positive-definite quadratic shape lets the sublevel set determine its centre and offset.
   - Forward sufficiency is not past sufficiency.
5. **Probabilistic.**
   - On a finite carrier, the support of the unnormalised Bayes filter equals A06's set filter.
   - A positive likelihood preserves the prior's support.
   - A separator between the conditional mean and the best affine estimate.

## Per-module challenges

### LinearRecovery

**`resolves_submodule_iff`, `exists_linear_recovery_on_iff`, `recovery_dichotomy`: confirmed, with one scope note.**
- The certificates are exact, but "a finite algorithm can return" them is unproved. No algorithm or decidability statement is given, and the recovery map comes from `LinearMap.exists_extend` (choice).
- Repair: say "certificate shapes exist". Algorithms remain open.

**`unob_stable_at_finrank`, `resolves_some_iff_finrank`: confirmed.** This is a genuine proof of the Cayley–Hamilton horizon bound by a descending chain. The continuous-time interval bridge is still unproved; say so where the module doc calls this "the content of the Cayley–Hamilton remark".

**`pbh_necessary`, `pbh_sufficient_of_diagonalizable`: confirmed as Corollary 1 of 2402.03245v2, with two scope notes.**
- **(a) Which theorem.** The source's Theorem 1 states sufficiency under the weaker lead-column condition ("lead columns of `F_k` are LI"). Only the diagonalisable corollary is formalised.
- **(b) The field.** The source quantifies `∀ λ ∈ ℂ`. The Lean test quantifies over `μ : K`. For real `A`, take `K = ℝ`:
  - `hdiag` then requires real diagonalisability, so no false claim results.
  - But `pbh_necessary` over ℝ is weaker than the source's test.
  - The real eigenvector form is vacuous for hidden rotations: `Critic.rot_pbh_vacuous_not_fo` passes the real test for a fully unobserved quarter-turn.
- **New mathematics.** The exact role of diagonalisability:
  - Let `pbhSpan := ⨆ μ, eigenspace μ ⊓ ker C`.
  - `PBH ⇔ pbhSpan ≤ ker F` (`pbh_iff_span`) and `pbhSpan ≤ neverSeen` (`pbhSpan_le_neverSeen`).
  - The test is sound for *every* target iff `neverSeen ≤ pbhSpan` (`pbh_exact_for_all_targets_iff`, `pbh_sound_of_le`).
  - Diagonalisability is just one route to that inclusion (`diag_neverSeen_le_pbhSpan`).
  - In Example 2 the inclusion fails: the never-seen subspace contains generalised eigenvectors.
  - The source's lead-column condition is a target-specific weakening of this target-uniform criterion. Relating the two is open.
- Repair: state the quantifier field in the docstring ("for `K` algebraically closed, or all eigenvalues in `K`"). Cite Corollary 1, not "the PBH test at its actual hypotheses".

**`static_pair_resolves_iff`, `structural_split`: mislabelled attribution.** The module doc (ll. 36–41) says PNAS's existence definition and ZFD's generic definition "disagree here". But PNAS 2022 requires that "each row of C or F has only one non-zero entry". The reading `c₁x₁+c₂x₂` and the target `f₁x₁+f₂x₂` are outside PNAS's structured class, so PNAS's definition does not apply to this pattern. ZFD's `{0,*}` structure does admit it.
- The mechanism is real, and it is ZFD's own mechanism. I formalised ZFD Example 1 on N-r2 `Resolves`:
  - With the printed realization (`C` second row `(2,1,1,0)`), `x₁` is recovered from one reading (`zfd_realization_fo`).
  - With the same all-nonzero pattern and second row `(2,1,2,0)`, no horizon recovers it (`zfd_realization_not_fo`).
  - ZFD's `C̄` also has multi-entry rows. So the disagreement is between definitions over *different structure classes*, not over one shared pattern.
- Repair: say so. Put the source dispute (SI Lemma 1, genericity for single-entry rows with dilations) at its actual hypotheses. A random search or a static example does not settle it.

**`exists_stability_iff`, `target_error_bound`, `guarded_decision`, `conditioning_unbounded`: confirmed, with a framing note.** "Arbitrarily badly conditioned" is relative to the norm on readings, so it depends on units. Rescaling the second reading by `t` rescales its noise too. The constant κ means something only together with a noise model stated in the same units. Repair: add that sentence.

**`cube_resolves_not_stable`: overstatement in the docstring.** "Exact recovery with no stability constant at all" is wrong in spirit:
- `x³` is Hölder-stable: `|x−x'|³ ≤ 4|x³−x'³|` (`Critic.cube_holder`). Reading error ε gives target error at most `(4ε)^{1/3}` uniformly.
- Total instability needs more. `Critic.exp_resolves_no_modulus` gives one: `exp` resolves `x`, yet readings arbitrarily close leave targets a unit apart. There is no modulus of continuity at all.

Repair: replace "no stability constant" with "no Lipschitz constant (Hölder-stable)". Keep the distinction among Lipschitz, Hölder/modulus, and no modulus, because these grade what a finite-precision reading can earn.

### Experiments

**§1 (`single_strictly_weaker`, `transcript_factors_joint`, `adaptive_le_joint_of_repeatable`): confirmed.** "Adaptivity buys economy, never identifiability" holds for deterministic, repeatable readings, which is what the model assumes.
- With noisy outcomes the exact claim survives, but the *practical* claim does not. Adaptive design changes Fisher information per run, and that is the whole subject of sequential design.
- Repair: qualify the sentence.

**§2 (destructive example): confirmed and well chosen.** `fixed_blind` is a real invariant proof.

**§3 (`additive_input_independent`, `linear_input_independent`, bilinear pair): confirmed against HK §III.**
- HK §III defines indistinguishability "for every admissible input", and says that for linear systems "if any input distinguishes between two initial states then every input does".
- They warn that observability "does not imply that every input distinguishes points". The bilinear example illustrates exactly this; it is a discrete-time adaptation.
- **Missing hypothesis to make explicit: the input must be *known*.**
  - With the input unknown and placed in the carrier, `known_input_resolves` and `unknown_input_hides` give a linear system in which `x₂` is recovered from two readings when `u` is known and never recovered when `u` is unknown.
  - Unknown-input observability is a different capability that `linear_input_independent` does not cover.

**Excitation and valves: confirmed.** These are clean examples. The valve example identifies organization by intervention, and that is the most Cascade-relevant item in the file.

### Observers

**`observer_error`, `deadbeat_exact`, `contraction_bound`, `asymptotic_without_resolution`: confirmed.**
- These are standard results (Åström–Murray's error dynamics) in discrete time.
- `deadbeat_scalar` and `asymptotic_without_resolution` are near-trivial illustrations.

**`no_gain_defeats_unstable_hidden_mode`: confirmed but narrow.** It covers only a real eigenvalue with a real eigenvector.
- Strengthened in `gain_invisible_on_neverSeen`: on the whole never-seen subspace, `(A−LC)^n x = A^n x` for every gain, over any field.
- Hence `observer_error_on_neverSeen`: every Luenberger error started in `neverSeen` evolves by `A` alone. Convergence for every initial error therefore *requires* `A^n → 0` on `neverSeen`.
- This is the necessity half of detectability for every mode: complex (rotations), defective, or real.
- Repair: cite the general statement. The docstring "Detectability is necessary" currently overreaches the lemma proved.

**`functional_closure_iff`, `darouach_closure_iff`: algebraically correct. The observer-form attribution is incomplete.**
- PNAS Eq. 4 is `rank[C; CA; F₀; F₀A] = rank[C; CA; F₀]`. Its kernel form is the Lean statement; the finite-dimensional row/kernel duality is implicit.
- PNAS's observer is `ẇ = Nw + Jy + Hu`, `ẑ = Dw + Ey`, with a *feedthrough* `E`. The module never connects `(N, J₁, J₂)` to that observer, and `zObs` has no feedthrough.
- **Repair supplied.** `darouach_iff_feedthrough` proves that the kernel condition ⇔ ∃ `E, N, J` with `(F−EC)A = N(F−EC) + JC`. Then `feedthrough_observer_error` shows `zObs + E y − F x = Nⁿ(w₀ − (F−EC)x₀)`.
- Only now is "Darouach's existence condition" an observer theorem rather than a kernel identity.

**Eq. 5 and stability: honest scope note, now sharpened.**
- The module correctly says Eq. 5 is separate.
- Note that PNAS quantifies Eq. 5 over "every eigenvalue λ of A" and then *chooses* `N = N₁ − Z N₂` Hurwitz by pole placement. `N` is not unique.
- So "closure + Eq. 5 ⇒ a stable N exists" is a detectability statement about the pair `(N₂, N₁)`, and it is unformalised.
- Repair: say "Eq. 4 is formalised; Eq. 5 and the parametrisation of N are not".

**"This is the linear form of the A06 critic's observation-conditioned lumpability" (l. 30–31): overstatement.**
- `darouach_not_view_lumpable`: for `F = 0`, Darouach's closure holds trivially, yet the set-valued view filter is not lumpable for the observation-conditioned step.
- The reason is that the set filter tracks *consistency of the record* (emptiness), which a point observer presupposes.
- Also, Darouach conditions on the *next* reading `CA`, while plain closure conditions on the current one. The correspondence holds only on consistent records, with the readings treated as exogenous inputs.
- Repair: call it an analogy and state the consistency premise.

**`closure_needs_augmentation`, `history_closure`: confirmed.** They illustrate PNAS Algorithm 2's augmentation.

### InformationStates

**`summary_filter_iff`: framing challenge.** As stated it is `resolves_iff_factor` with `obs := σ`, `q := σ ∘ U`. It is a two-line restatement, and Book I already contains its key instance: `image_update_as_summary` derives N-r2's `image_update_iff` from it directly.
- "A summary supports exact filtering iff it resolves its own successor" is therefore true by definition of `Resolves`, not a finding.
- **Substantive replacement (proved).** Let `fut q U Γ := fun ys => q(run ys Γ)`. Then:
  - `fut` answers `q` (`fut_answers`) and resolves its own successors (`fut_self`).
  - On an update-closed collection, every summary that answers `q` and resolves its own successors refines `fut` (`refines_fut`).
  - So `fut` is the **coarsest exact recursive summary answering q**. This is the Nerode/minimal-realization theorem, and it says *what* must be retained, not merely when a given summary works.
  - Resolving `fut` (answering every future) does not imply an exact update (`fut_not_self_of_refines`).
- So three capabilities separate: answering `q` now, answering every future `q`, and recursive exactness.
- Repair: adopt this as the section's central theorem. It is also the natural bridge to A10, where the fut-map over *past-directed* queries gives the revision-sufficient summary.

**`pointwise_of_all_subfamilies`: confirmed.** It is a correct re-derivation of A06's `view_filter_iff`.

**`reachable_exact_not_pointwise`: true but weak.**
- The reachable collection is the singleton `{{0}}`, and on a singleton every summary resolves everything.
- It does show the quantifier is a choice. It does not show that reachability does mathematical work.
- Repair: give a reachable collection with two information states that share a view, or derive the reachable family from `fut`.

**`costToArrive_eq_iInf`: confirmed.** This is a genuine DP proof in `ℝ≥0∞`.

**`strict_budget_iff` and the Bertsekas–Rhodes claim (ll. 26–29): scope note bordering on overstatement.**
- B–R's energy constraint (3) and set (11) are **nonstrict** (`≤ 1`, `≤ 1 − δ²`). The investigator proves only the strict version.
- The nonstrict version is false in general: `nonstrict_budget_fails` has cost-to-arrive `0` but no history of cost `≤ 0`, because the infimum is not attained.
- It is true under attainment: `nonstrict_budget_iff_of_finite`, via `costToArrive_attained` for a finite carrier. In B–R's LQ setting, attainment comes from coercive strictly convex quadratics; that is unformalised.
- Also, "B–R's reduction … proved abstractly" should read "an abstract DP analogue of B–R's reduction to a tracking problem". B–R reduce to a backward LQ tracking problem and do not state a general DP.
- Repair: add the attainment hypothesis and the nonstrict theorem.

**`indicator_strict_sublevel_eq_filt`: confirmed.** It is a proved adaptation. B–R treat instantaneous constraints by an outer ellipsoid, not a 0/∞ cost; keep the A06 critic's attribution split.

**`ellipsoid_determines`: confirmed.** It generalises A06's `sublevel_determines`. `hd'` is derivable from `hd` and `h`, so it is harmless. The module doc numbers its sections 1, 2, 4, 3; trivial.

**`filt_future_eq`, `merge_loses_past`, `past_eq_preimage_of_injective`: confirmed.** This is a good A10 hook.

### Probabilistic

**`support_bayes_eq_filt`, `support_bayes_eq_consistent`: confirmed on finite carriers.**
- Unnormalised weights are harmless, and better than normalised ones: an inconsistent record gives the zero function, which matches the empty `filt`. Normalising would divide by zero. The weights are also `ℝ≥0`, with no sign issues.
- **Overstatement (ll. 15–20).** The module claims a probabilistic inquiry "contains the possibilistic one: probability-zero conclusions are exactly the set-membership exclusions". That is a finite/discrete fact.
  - With densities, every single state has probability zero and nothing is excluded.
  - "Support" becomes a topological notion: the closed support, or a density's positivity set defined only almost everywhere.
  - The equivalence of null sets with exclusions fails.
- Repair: restrict the sentence to countable or finite carriers. Treat the continuous case as an open comparison: absolute continuity of posterior with respect to prior, and closed supports.

**`positive_likelihood_support`: confirmed for one update.** Prediction can still enlarge support. The review's qualification is met.

**`kalman_correction`: confirmed as the review's separator, with two wording slips.**
- The docstring says Kalman's Theorem 2 "identifies it [the conditional mean] with the orthogonal projection only under Gaussianity *or* when estimates are restricted to be linear".
  - Under hypothesis (B), Theorem 2 identifies the *optimal linear* estimate with the projection, not the conditional mean.
  - "Only" is not Kalman's claim. The conditional mean equals the projection whenever it is affine, for example `X = Y` with any distribution.
  - Theorem 2 also assumes zero means. Hence "linear" there corresponds to "affine" here.
- The theorem is an example. Optimality of the conditional mean over all estimators is not formalised, although a finite fiberwise version would be easy.

## What the new mathematics shows

1. **PBH.** The eigenvector test is exact for all targets precisely when the never-seen subspace is spanned by unobserved eigenvectors. Diagonalisability over `K` is one sufficient route, and the choice of field is consequential (real rotations).
2. **Detectability.** No gain affects the never-seen subspace. Detectability necessity holds for every mode type.
3. **Darouach.** The kernel condition is exactly PNAS's feedthrough observer. It is not the set-filter lumpability, because it presupposes a consistent record.
4. **Summaries.** The future-answer map is the canonical minimal exact summary. Three capabilities separate: answer now, answer every future, recursive update.
5. **Budgets.** Nonstrict budget sets need attainment. With it, they coincide with nonstrict sublevel sets.
6. **Stability.** Stability is graded: Lipschitz ⊂ Hölder ⊂ modulus ⊂ exact-only. Each grade is witnessed.
7. **Structure.** ZFD Example 1 holds on N-r2 `Resolves`. The existence-versus-generic split needs structure classes that PNAS excludes.
8. **Inputs.** Known inputs are irrelevant to resolution in linear systems; unknown inputs are not.

## Neglected alternatives worth pursuing

- **Unknown-input observers and strong observability.** Examples are Hautus' strong detectability and the invariant-zero conditions. These complete §8 and are central to Cascade, where disturbances are rarely known.
- **Hermann–Krener weak vs local weak observability.** Experiments uses only "∃ input distinguishes" and "∀ input". HK's neighbourhood notions and the observability rank condition are untouched. So are *universal inputs*: a single input that distinguishes every distinguishable pair.
- **Fisher information and optimal design.** These include D/A/E-optimality, Cramér–Rao, and practical identifiability as distinct from structural identifiability. They give §5's conditioning and §3's excitation a common quantitative frame. The pulse example has no amplitude/noise trade-off yet.
- **Sufficient statistics, Rao–Blackwell and minimal sufficiency.** These are the probabilistic analogue of `refines_fut`. The minimal sufficient statistic for future prediction is the "causal state" of computational mechanics, and `fut` is its exact-set shadow.
- **Smoothing and fixed-lag sufficiency.** B–R treat smoothing explicitly. `merge_loses_past` invites the fut-map for past-directed queries.
- **Diagnosability** (Sampath et al.). This asks for finite-delay determination of a fault event, a target between filtering and identification that fits Cascade inspection directly.

## Consequences for Book I/II

- **Book I already contains the one-step summary theorem** (`image_update_iff`). The missing Book I notion is the *canonical retained object* for a query class under updates (`fut`/Nerode).
  - Proposal: add a `Resolves`-relative minimal-realization construction to `Sufficiency`.
  - Dependent claims: any Book III statement of the form "the estimator must retain X".
- **Book I `Resolves` is exact-only.** Graded stability (Hölder, modulus) and conditional-on-consistency claims (Darouach) need a second judgment form: "determined up to ω(ε)", and "determined given the record is consistent".
  - This is an opportunity, not an obligation, until a Book III claim depends on it.
- **Book II.** Interface recovery (A06 zigzag) and structural observability both depend on which structure class is admitted. ZFD-versus-PNAS shows the class is a premise. Organization claims should carry it explicitly.

## Requested repairs (summary)

1. `LinearRecovery` doc:
   - cite Corollary 1, not Theorem 1;
   - state the field of the eigenvalue quantifier;
   - re-scope `structural_split` (PNAS excludes multi-entry rows; ZFD's mechanism);
   - change "no stability constant" to "no Lipschitz constant";
   - qualify "finite algorithm".
2. `Experiments`: state that inputs are known in `linear_input_independent`. Qualify "economy, never identifiability" to deterministic readings.
3. `Observers`:
   - generalise the detectability claim (`gain_invisible_on_neverSeen`);
   - connect Eq. 4 to the feedthrough observer (`darouach_iff_feedthrough`);
   - downgrade "linear form of lumpability" to an analogy with a consistency premise;
   - say that Eq. 5 and the parametrisation of N are unformalised.
4. `InformationStates`:
   - recast `summary_filter_iff` as a restatement and add the canonical-summary theorem;
   - give the nonstrict B–R version under attainment;
   - reword the "B–R reduction" claim;
   - strengthen the reachable example.
5. `Probabilistic`: restrict "probability-zero = exclusion" to discrete carriers. Fix the Theorem 2 wording ("only"; linear-restricted optimum ≠ conditional mean; zero-mean premise).

## Verification

`CriticProbe.lean` elaborates against staged N-r2 with the investigator's modules, with no errors or `sorry`. The official run was:
`scripts/research-lean.py check --base a55503a78af2507dab09d974972ab513afb0ce70 --full --file COMMISSIONS/B3-A09/inquiry/critic/CriticProbe.lean`
Outcome: `ok`, with no errors.
- 54 declarations; axioms `propext`, `Classical.choice` and `Quot.sound` only.
- The investigator's five modules were re-elaborated as dependencies.
- N-r2 foundation pins were equal to the lock. Its oleans were cached and accepted; they were not kernel-replayed.
