# Observability, estimation and experimental inquiry

**Phase A return for [B3-A09](../README.md).** Handoff `research/b3-a09-observability-estimation` at `a55503a78af2507dab09d974972ab513afb0ce70`; work branch `research/b3-a09-work-claude`. Comparison foundation: locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md) (source commit `1487703e…`, archive `4af9ec4a…`, build key `0100a243…`). Nothing here is adopted; Books I–II are unchanged and every Lean file only imports them. The A06 return is reused at `a55503a`, which carries its files byte-identically from `2e58251` ([SOURCE_ORIGINS](../../B3-REOPENED/SOURCE_ORIGINS.json)).

| File | Contents |
|---|---|
| [`Experiments.lean`](Experiments.lean) | repeatable vs. unit-changing experiments; adaptivity; inputs (Hermann–Krener); excitation and parameter identification; identifying an organization by intervention |
| [`LinearRecovery.lean`](LinearRecovery.lean) | linear model restrictions; recovery certificates; the dimension bound; PBH at its hypotheses; structural definitions; conditioning and guarded decisions |
| [`Observers.lean`](Observers.lean) | observer error dynamics; deadbeat recovery; contraction; detectability; convergence without resolution; functional observers as resolution one step up |
| [`InformationStates.lean`](InformationStates.lean) | summaries that resolve their successors; reachable information states; cost-to-arrive; set-membership as its `0/∞` shadow; ellipsoids; forward sufficiency vs. the past |
| [`Probabilistic.lean`](Probabilistic.lean) | Bayes support = set filter; positive likelihoods; conditional mean vs. best affine estimate |
| [`check.py`](check.py) | exact certificates and horizon checks, conditioning and guarded-decision simulation, DP vs. enumeration, Bayes support vs. set filter |
| [`SOURCE_JUDGMENTS.md`](SOURCE_JUDGMENTS.md) | the copies read and what each source does and does not supply |
| [`critic/`](critic/) | independent critique and probe; disposition below |

## The question, and why these theories are worth learning

The commission asks what observation and experiment let us conclude about a condition. Control and estimation theory answer a sharper version of that question for systems with a supplied model, and their answers come in kinds, not degrees. The most useful thing they teach is that "can we know it?" splits into at least six different capabilities, each with its own mathematics and its own failure:

| Capability | Question it answers | Typical criterion | What can still go wrong |
|---|---|---|---|
| **Distinguishable** | Do two conditions ever produce different records under *some* available experiment? | Hermann–Krener indistinguishability | The distinguishing experiment may be unavailable, destructive or input-specific |
| **Resolved by a record** | Is the target a function of what a fixed record shows? (N-r2's `Resolves`) | kernel inclusion; Eq. 3 | Existence only; no algorithm or tolerance |
| **Stably resolved** | Does reading error ε bound target error by κε? | Lipschitz modulus | κ can be astronomically large, or absent |
| **Recursively estimable** | Does a finite-memory recursion track the target exactly? | closure (Darouach Eq. 4), nilpotent error | Needs an augmented target; stability is separate |
| **Asymptotically estimable** | Does an estimate converge? | detectability, contraction | Bound is relative to unknown initial error; nothing is *settled* |
| **Probabilistically supported** | What does a supplied probability law make likely? | Bayes, Kalman | The law and the model are supplied, not earned by the record |

Each theory was introduced because the previous capability was not enough. Kalman's 1960 paper treats the model as "a separate question" and takes it as given; Åström and Murray explain that reconstruction by differentiating the output is exact but "can give very large errors" with noise, so practice uses an observer that runs a copy of the model corrected by the reading; Montanari et al. separate a target's recoverability (their Eq. 3) from the existence of a target observer (Eqs. 4–5), which needs an *augmented* target; Bertsekas and Rhodes replace probability by a set of compatible conditions and find that the right retained object is a cost-to-arrive, not the set alone; Hermann and Krener show that for nonlinear systems "observable" does not mean "every input distinguishes". The [source judgments](SOURCE_JUDGMENTS.md) record each copy read and what each supplies.

For Cascade this matters because N-r2's `Resolves` and `SuffOn` sit at exactly one rung of the ladder. The investigation below develops the neighbouring rungs and the relationships among them, with Lean results connected through `Resolves`.

## 1. Experiments change what can be learned

`Resolves` takes the observation as given. Inquiry chooses it, and some choices change the condition being inquired about.

* **Repeatable experiments.** If experiments leave the unit unchanged, the strongest evidence is the joint record of all of them. One chosen experiment can be strictly weaker (`single_strictly_weaker`), and *no* adaptive plan can exceed the joint record (`adaptive_le_joint_of_repeatable`). Adaptivity then buys economy, never identifiability.
* **Experiments that change the unit.** A pressure test that drains a trap, a destructive assay, a flush that clears a symptom: once tests alter what later tests can read, adaptivity changes what can be learned *at all*. In `destructive_*`, test 0 reads `a`, test 1 reads `b` but destroys `c`, test 2 reads `c` but destroys `b`, and the question is "if `a` then `b` else `c`". The two-stage plan "read `a`, then read whichever matters" settles it; **no fixed sequence of tests of any length does** (`destructive_no_fixed_plan`, by an invariant: every fixed plan is blind to `c` or to `b`).
* **Inputs.** For a system whose output is a state term plus an input term, one input distinguishes two conditions iff every input does (`additive_input_independent`); linear systems with known inputs are the instance (`linear_input_independent`). A bilinear system breaks this: zero input hides a coordinate that a unit input reveals (`bilinear_*`). Hermann and Krener state both facts; the proofs here are ours.
* **Excitation.** Reading the state *exactly* does not identify an unknown gain unless the input excites it: with zero input the record is identically zero for every gain, while one pulse makes the gain the third reading (`unexcited_not_identified`, `pulse_identifies`). State observability and parameter identifiability are different capabilities, and the second is an experimental achievement.
* **Organization as an unknown.** Two valves are in series or in parallel. Passive flow observation identifies neither the arrangement nor the valve positions (`valves_passive_blind`). Forcing valve `a` open and `b` shut identifies the arrangement on *every* condition (`valves_force_identifies_org`) — while overriding, and so revealing nothing about, the present positions (`valves_force_hides_state`, `valves_interventions_leave_state_open`). Even the joint record leaves the positions open in the parallel arrangement (`valves_joint_not_state`). An intervention can identify a law by suppressing the state it would otherwise read.

These are small worked models, chosen so that each relationship is exact and checkable. They are not models of plumbing: the valve example earns a pattern of inquiry (law identified, state overridden) and no diagnostic claim about real fixtures.

## 2. Linear recovery as a theory of capabilities

A06 proved `Resolves univ O F ↔ ker O ≤ ker F` with an abstract linear recovery. This return develops what that existence result leaves open.

* **Linear model restrictions never need nonlinear recovery.** On a subspace `P` of admitted conditions (a conservation law, a known parameter), recovery is exact iff `P ⊓ ker O ≤ ker F`, and a *linear* recovery then exists on `P` (`resolves_submodule_iff`, `exists_linear_recovery_on_iff`). A06's restricted family needed a finite, non-linear admitted set to escape the kernel test; a linear restriction never does.
* **Certificates.** Either a linear recovery map exists or one unobserved direction moves the target — never both (`recovery_dichotomy`). Both are exactly checkable objects; `check.py` computes them in rational arithmetic for the Jordan and shift examples. This is what "decidable by rank" should mean in practice: an algorithm returns a certificate, and a checker verifies it.
* **A finite horizon suffices.** In dimension `n` the unobservable subspaces stabilize by length `n` (`unob_stable_at_finrank`, by a descending-chain argument), so recovery from *some* finite history is recovery from the history of length `n` (`resolves_some_iff_finrank`). This closes the Cayley–Hamilton gap A06 left open.
* **PBH at its hypotheses.** The eigenvector form of the generalized PBH test is *necessary* over any field (`pbh_necessary`) and *sufficient* when the dynamics are diagonalizable (`pbh_sufficient_of_diagonalizable`, via Mathlib's decomposition of an invariant subspace into eigenspace pieces). A06's Jordan block shows the hypothesis cannot be dropped. This reconstructs the dispute in the [PBH paper](https://arxiv.org/html/2402.03245v2) at its actual hypotheses rather than by numerical search.
* **"Structural" needs a quantifier.** For a static reading `c₁x₁ + c₂x₂` and target `f₁x₁ + f₂x₂`, recovery holds exactly on the proper algebraic set `f₁c₂ = f₂c₁` (`static_pair_resolves_iff`). On one all-nonzero pattern some realizations recover and almost all do not (`structural_split`; 26 of 2000 random integer realizations in `check.py`). The PNAS definition (one good realization exists) and the Zhang–Fernando–Darouach definition (almost all realizations) disagree here. Neither paper is refuted; the claims answer different questions.

### Recoverable is not reliably estimable

In finite dimension, exact linear recovery is equivalent to a Lipschitz bound `‖F x‖ ≤ κ ‖O x‖` (`exists_stability_iff`). That converts reading error into target error (`target_error_bound`) and supports a **guarded decision**: if the estimate sits at least `κε` inside a tolerance, every condition whose reading lies within `ε` of the observation meets the tolerance (`guarded_decision`). But `κ` can be arbitrarily large within exactly recoverable families (`conditioning_unbounded`: reading `(x, t·y)` needs `κ ≥ 1/|t|`), and outside the linear class exact recovery can hold with no constant at all (`cube_resolves_not_stable`: `x³` determines `x` but not stably near 0).

```
reading (x, t·y), target y, reading error ε = 1e-4                (check.py, part 4)
  t        exactly recoverable?   minimal gain κ   target known to ±κε
  1        yes                    1                1e-4
  1e-2     yes                    100              1e-2
  1e-4     yes                    1e4              1
  1e-6     yes                    1e6              100
```

At `t = 10⁻³` the simulated estimate of `y` is off by 0.035 on average, yet whether `y > 0` was settled correctly in all 4000 trials where `|y| ≈ 0.8`. **A criterion can be reliably decidable while its underlying value is poorly estimated.** The warrant comes from the margin and the error bound, and both are supplied: the actual condition is among the compatible ones only if the model and the bound are right (`guarded_decision`'s hypothesis `‖O x − w‖ ≤ ε`).

## 3. Observers: reconstruction as a process

An observer answers a different question from `Resolves`: not "is the target a function of the record?" but "does a recursive estimate converge to it, and how fast?"

* **The error forgets the input and the trajectory** (`observer_error`): with a known input, `e_{k+1} = (A − LC) e_k` whatever the input and the true path. That is why observer and controller design separate.
* **Three things error dynamics can earn.** A nilpotent error map gives *exact* recovery of the current state in finitely many steps (`deadbeat_exact`). A contraction gives geometric convergence (`contraction_bound`). Convergence alone earns only a bound relative to the unknown initial error: for `x_{k+1} = x_k/2` read through `C = 0`, the trivial estimate converges while the record never resolves the current state (`asymptotic_without_resolution`). The estimate is good because the system forgets, not because the observation informs.
* **Detectability is necessary.** A hidden mode `A v = μ v`, `C v = 0`, `|μ| ≥ 1` survives every observer gain (`no_gain_defeats_unstable_hidden_mode`).
* **Functional observers are resolution one step up.** A target observer `z_{k+1} = N z_k + J y_k + H u_k` tracks `F x_k` with error `N^k (z₀ − F x₀)` under the closure `F A = N F + J C` (`functional_observer_error`). Such `N, J` exist **iff `(F x, C x)` resolves `F (A x)`**, i.e. `ker F ⊓ ker C ≤ ker (F A)` (`functional_closure_iff`); Darouach's condition, PNAS Eq. 4, is the same statement with the next reading added (`darouach_closure_iff`). This is the linear form of the A06 critic's observation-conditioned lumpability: a view updates exactly when the view and the reading resolve the next view. Functional observability of `F` does **not** give closure for `F` itself (`closure_needs_augmentation`: shift system, `F = x₂`); augmenting to `F₀ = (x₂, x₃)` does, and the full observable history always closes (`history_closure`). So the PNAS augmentation step is not a convenience but a necessity, and the minimal augmentation is a question about the smallest resolution-closed view containing the target. Stability of `N` (Eq. 5) is a separate requirement these kernel conditions do not decide.

## 4. What an inquiry retains

> **A summary supports exact filtering iff it resolves its own successor** — Book I's `Resolves`, applied one level up, to information states (`summary_filter_iff`).

This one sentence organizes the A06 filtering results. The critic's `view_filter_iff` is the instance where the admitted information states are *all* subfamilies of a domain (`pointwise_of_all_subfamilies`). But the quantifier is a choice: if the inquiry can only reach certain information states, filtering can be exact where pointwise lumpability fails (`reachable_exact_not_pointwise`), and iteration needs only that the reachable collection be closed under the updates (`summary_filter_iter`). This mirrors the preparation's `RightSatOn`, which restricts a transport condition to reached middles.

**Summed uncertainty needs a cost-to-arrive.** With per-step costs (an energy budget, a summed disturbance bound), the minimum cost of arriving at each condition obeys the dynamic-programming recursion (`costToArrive_eq_iInf`), and the conditions reachable within a strict budget are exactly its strict sublevel set (`strict_budget_iff`). The A06 set filter is the `0/∞` special case (`indicator_strict_sublevel_eq_filt`, reusing `consistent_eq_filt` by proof term). This is Bertsekas–Rhodes's reduction of set-membership estimation to optimal control, proved abstractly. It explains A06's summed-budget counterexample: the set of positions is the shadow of a richer retained object, and the shadow can lose the residual budget. With a non-strict budget the sublevel set and the compatible set can differ when the infimum is not attained — a real boundary, supplied away in the linear–quadratic case.

**When the shadow is enough.** For a positive-definite, 2-homogeneous cost, the set `{ξ | Q(ξ − c) + d ≤ 1}` determines its centre in every real vector space and its offset whenever the space is nontrivial (`ellipsoid_determines`), generalizing the A06 critic's one-dimensional theorem; in a zero-dimensional space the offset is invisible (`ellipsoid_offset_invisible`).

**Forward sufficiency is not sufficiency for the past.** The current compatible set determines every future filtered set (`filt_future_eq`), but merging dynamics erase which initial conditions were compatible (`merge_loses_past`). With deterministic injective dynamics the present set and the model recover the compatible past (`past_eq_preimage_of_injective`). What must be retained therefore depends on whether the inquiry will later ask as-of or revision questions — the A10 junction.

## 5. Probability and its possibilistic shadow

* **Support commutes with filtering.** For a finite carrier the support of the unnormalized Bayes filter is exactly the A06 set filter for "positive transition weight" and "positive likelihood" (`support_bayes_eq_filt`), hence the set of conditions reached by a compatible history (`support_bayes_eq_consistent`). Probability-zero conclusions *are* the set-membership exclusions; every further probabilistic claim (a posterior mean, a credible region) is content added by the supplied weights. This gives Cascade a precise way to represent a justified probabilistic conclusion without calling it exact determination: it is a claim about a weighting *of* the compatible family, and its warrant includes the law that supplied the weights.
* **A positive likelihood preserves support exactly** (`positive_likelihood_support`): Gaussian-type noise excludes nothing, and a restricted prior stays restricted. This is the qualified form of A06's support remark.
* **Conditional mean versus best affine estimate** (`kalman_correction`): with `Y` uniform on `{−1, 0, 1}` and `X = Y²`, the conditional mean has zero squared error while every affine estimate has error at least `2/9`. Kalman's Theorem 1-a needs no Gaussianity; Theorem 2's projection equals the conditional mean only under Gaussianity or when estimates are restricted to be linear. This is the repair the A06 review requested.

## Disagreements reconstructed

| Dispute | At its actual hypotheses |
|---|---|
| Does the generalized PBH test characterize functional observability? | Necessary always (`pbh_necessary`); sufficient for diagonalizable `A` (`pbh_sufficient_of_diagonalizable`); fails for the nilpotent Jordan block (A06 `jordan_*`). The 2025 paper's lead-column condition sits between; not formalized. |
| Is the PNAS structural criterion wrong? | Zhang–Fernando–Darouach define structural observability generically; PNAS by existence. On one pattern these differ (`structural_split`). Their PBH objection concerns non-diagonalizable structures; the graph theorem itself was not formalized by either side here. |
| Is the energy ellipsoid a sufficient record? | Yes when shape, clock and model are known (`ellipsoid_determines`), except in a zero-dimensional space; the general sufficient object is the cost-to-arrive (`costToArrive_eq_iInf`). |
| Does Eq. 3 give an observer? | No: it gives a recovery map. An observer needs closure (`functional_closure_iff`), which can fail for the target itself (`closure_needs_augmentation`), and stability (Eq. 5), which is separate. |
| Is the conditional mean a Gaussian result? | No (Kalman Theorem 1-a; `kalman_correction`). |

## Productive failures and limits

* **The first plan for "adaptivity" was wrong.** It assumed adaptive plans can only economize. That is true exactly for repeatable experiments (`adaptive_le_joint_of_repeatable`); the destructive model shows it is false in general. The failed expectation is the result.
* **`summary_filter_iff` is close to a restatement.** Its value is organizational: it shows that filtering exactness, the critic's lumpability, Darouach's closure and the reachable-state refinement are one Book I notion applied to different carriers. It does not by itself supply an algorithm or a minimal summary.
* **Strict versus non-strict budgets.** The clean sublevel characterization needed a strict budget; the non-strict case needs attainment, which we did not prove in general.
* **What is not formalized.** Pole placement and Eq. 5; continuous time; nonlinear observability geometry; the PNAS graph theorem and the lead-column PBH theorem; Kalman's recursion and covariance; Bertsekas–Rhodes's Riccati formulas and outer ellipsoids; unknown-input observers; smoothing algorithms; optimal experimental design (Fisher information). The numerical parts of `check.py` are evidence in their tested regime.
* **Model correctness is always supplied.** Every positive conclusion here — recovery, guarded decision, filter, posterior — is relative to a model and an error description. The experiments that identify a model are themselves inquiries (`pulse_identifies`, `valves_force_identifies_org`), and no theorem here certifies a physical model.

## Consequences proposed for Books I–II and Book III

These are research proposals, kept in separate modules; the locked source is unchanged.

1. **Book I: experiment-indexed resolution.** N-r2 resolves a question by a fixed observation. A fuller account of supply would index observations by experiments with effects on the unit, distinguishing joint (repeatable), single and adaptive resolution. `Resolves` is the repeatable, single-experiment case. Evidence: `single_strictly_weaker`, `adaptive_le_joint_of_repeatable`, `destructive_no_fixed_plan`.
2. **Book I: quantitative resolution.** Beside `Resolves`, a *stably resolves with modulus κ* notion would let warranted tolerance conclusions be stated with their margin (`guarded_decision`), and would separate identifiable from practically estimable targets (`conditioning_unbounded`, `cube_resolves_not_stable`).
3. **Book I: information states.** `summary_filter_iff` suggests stating sufficiency of retained summaries as resolution on a declared collection of reachable information states, with all-subfamilies as a special case. This would connect `image_update_iff` and `updated_field_recoverable_iff` to filtering and to the preparation's reached-middle restrictions.
4. **Book II: organization as an object of inquiry.** The valves model treats the arrangement as an unknown identified by intervention. Interfaces and assemblies could carry experiments as well as readings, so that exterior evidence includes what an operation at the boundary reveals (A05, A08).
5. **Book III: retained objects for records.** Cost-to-arrive, compatible set, posterior and summary are different retained objects with different capabilities; forward sufficiency does not give revision sufficiency (`merge_loses_past`). Records that must support correction need to keep what the dynamics would otherwise merge (A10).

## Connections with the parallel inquiries

* **A07 (bearer and meaning).** The valves model separates a law-level attribution (arrangement) from a state-level one (positions) borne by the same fixture, and shows that an intervention can identify the first while overriding the second. Whether a recovered target represents the intended attribution is not settled by any theorem here; `structural_split` shows how sharply recoverability depends on the realization the meaning picks out.
* **A08 (organized conditions).** Functional-observer closure is a statement about which *views* of a whole update by themselves; the minimal resolution-closed augmentation of a target is a candidate operation on organized conditions. The A06 zigzag criterion and these closure results both characterize when a coarse description suffices.
* **A10 (histories and revision).** `filt_future_eq`, `merge_loses_past` and `past_eq_preimage_of_injective` give a precise version of "a summary adequate for prediction can prevent correction", with injectivity of the dynamics as the dividing premise.

## Research records

Updated: [observability and estimation](../../../RESEARCH/records/R-20261202-observability-and-estimation.md), [PA-D07](../../../RESEARCH/records/R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md), [PA-D02](../../../RESEARCH/records/R-20261202-b3-pa-d02-which-observations-suffice-separating.md), [PA-D09](../../../RESEARCH/records/R-20261202-b3-pa-d09-loss-warrant-over-time.md), [PA-B01](../../../RESEARCH/records/R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry.md), [PA-E08](../../../RESEARCH/records/R-20261202-b3-pa-e08-answers-recoverability-which-partition.md) and [state through interfaces](../../../RESEARCH/records/R-20261202-state-through-interfaces.md). Each update states what changed and leaves the parent question open.

## Verification

From the repository root, with the handoff as base:

```sh
python3 -I -B scripts/research-lean.py check --base a55503a78af2507dab09d974972ab513afb0ce70 --full
python3 -I -B COMMISSIONS/B3-A09/inquiry/check.py
```

The research check selected and freshly elaborated every changed research module (the five above, the critic probe, and A06's `Filter.lean` as a local dependency) against the N-r2 foundation, which this session **built fresh from source** (438 modules, Lean 4.35.0, Mathlib `56a00585…` from the pinned cache; build key `0100a243…`). The admission audit reported only `propext`, `Classical.choice` and `Quot.sound`, with no warnings. `check.py` passes 12/12. These establish the formal consequences of the stated definitions; they do not verify the external source theorems, physical models or numerical conditioning beyond the tested cases.

## Independent critique and disposition

*To be completed after the critic's report.*
