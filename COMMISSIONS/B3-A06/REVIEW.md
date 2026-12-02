# B3-A06 — Managing mathematical review and substantive reopening

**Reviewed return:** [PR #29](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/29), exactly `2e58251b85232b012d83819e1437f978395d8e93`. **Comparison contract:** the [issued A06 brief at `03ae80669ff8e9d000d25760a6f925485a1c157c`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/03ae80669ff8e9d000d25760a6f925485a1c157c/COMMISSIONS/B3-A06/README.md). **Current owner direction:** [proposals and breadth correction at `2180676ce947a6899069bf83e8996873e4f7c824`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/2180676ce947a6899069bf83e8996873e4f7c824/RESEARCH/BOOK_III_OWNER_PROPOSALS.md). All research is compared with locked N-r2; receipt, review and continuation do not adopt it.

## Assessment against the assignment actually received

A06 is a strong and mathematically substantive research return. The original brief requested a selective map, two or three consequential comparisons pursued in depth, at least one substantive Lean bridge or obstruction, an independent critic, and explicit limits on transfer. The return substantially fulfills that assignment. Its central results are generic theorems, with finite examples exposing boundaries; describing the work as merely a collection of toy probes would misrepresent it. The independent critic also produced new mathematics and corrected consequential claims.

There are remaining source and interpretation repairs, especially the explanation of conditional means and linear estimation. Those should accompany acceptance of the research evidence. The return does not complete Will's broader request to learn observability and estimation as bodies of theory, and it should not be judged as though that expanded remit had been its original contract. Preserve its mathematics while reopening that larger investigation through A09 and the parallel work.

This review inspected the return's explanation, critique and all five Lean sources, compared consequential source claims with primary texts, and read relevant preparation questions, records and historical mathematics. The source-bound verification below distinguishes fresh research elaboration from the reused foundation and from source interpretation.

## What the mathematics earns

### Linear recovery is an exact bridge, with a significant restriction boundary

In `Linear.lean`, `resolves_univ_iff_ker_le` proves

\[
\operatorname{Resolves}(V,O,F)\iff\ker O\subseteq\ker F.
\]

Equal observations permit an unobserved difference precisely when that difference lies in `ker O`; recovery of the target requires every such difference to leave the target unchanged. `exists_linear_recovery_iff` then constructs a linear factorization abstractly, using a quotient, the observation range and classical extension. These are substantial connections to N-r2's actual `Resolves` and `SuffOn` definitions.

The restricted-family result is equally important. On `{(0,0),(1,0),(0,1)}`, the reading `x+2y` identifies `y`, but neither the unrestricted kernel condition nor an affine recovery exists. Thus the admitted family is doing mathematical work. Global linear observability can demand more than the actual inquiry needs. This invites sustained investigation of model restrictions and nonlinear recovery, rather than treating failed global rank as a verdict on every restricted question.

`hist_resolves_iff`, `unob_stable` and the snapshot/history/full-state separation extend the bridge to finite histories. Their scope must remain precise. `unob_stable` concerns equality of successive unobservable subspaces of the whole observation operator. An unchanged posterior along one observed record does not meet that premise. For example, a shift system observed through its first coordinate can give the same first two readings for `(0,0,0)` and `(0,0,1)`, then distinguish them on the third. The finite-dimensional bound, continuous-time interval equivalence, input semantics, finite-matrix algorithms and conditioning are not formalized here. “Decidable” or “constructed” should be qualified accordingly: arbitrary-field existence is not itself an executable numerical method.

### Exact filtering has a general mathematical core

`Filter.consistent_eq_filt` proves that histories compatible with a supplied transition relation and relational observations produce the same current-state set as repeated successor and restriction operations. This is a general theorem, not just the grid experiment used to illustrate it. It assumes the chosen carrier contains the information needed for the supplied step relation. A physical position, full model state, possible-state set and estimator's internal state need not be the same object.

The critic's `view_filter_iff` is particularly useful. An exact one-step update of a retained view exists for every subfamily of a domain exactly when states with the same retained view have the same successor-view sets after conditioning on each observation. Separate transition lumpability and observation recognition are sufficient, but neither is necessary for the composite update. `exA_*` and `exB_*` expose the failed converse. This is real mathematical progress, with a clear next theory: repeated updates, invariant or reachable domains, controls, model alternatives, and the distinction between preserving future answers and preserving evidence for revision.

The summed-budget correction is sound. A budget can be hidden by projection to possible positions. But [Bertsekas–Rhodes, Proposition 1 and equations (11)–(19)](https://www.mit.edu/~dimitrib/RecursiveStateEstimation.pdf) give a special exact ellipsoid with data-independent positive-definite shape. Given that shape, clock and model, its nonempty set determines the center and accumulated residual. `Critic.sublevel_determines` proves the mechanism in one dimension. The generic counterexample cannot refute this particular sufficient record. The corrected explanatory return recognizes that; the opening commentary in `Filter.lean` still needs synchronization with the repair.

### Interface recovery needs less than full amalgamation

`Interface.ext_resolves_iff_iface` correctly uses N-r2 amalgamation to show that exterior recovery of an inside target is equivalent to factorization through the interface. The critic strengthens the understanding: `iface_converse_iff_zigzag` characterizes the converse for every inside target by connectivity through shared-inside or shared-outside links. Amalgamation gives a two-link construction and is strictly stronger, as `ell_converse_without_amalg` proves.

This makes the comparison with A05 more precise. “The outside settles this target,” “every recoverable inside target factors through this interface,” and “every possible inside field is localized by this interface under all evidence” are different claims. They need different hypotheses. The zigzag result concerns universal resolution; it does not by itself settle one particular target after one particular reading or validate a physical interpretation of the interface.

### The nonlinear boundary is correct and deliberately limited

For the static system with reading `x²`, the differential condition holds away from zero, yet `x` remains globally ambiguous between opposite signs. Restricting the admitted family to positive states resolves the ambiguity. The criterion `x²≤1` is already a function of the reading and is therefore resolved even when `x` is not. That is a valid possibility result, not a difficult new inference or a formalization of nonlinear observability theory.

The [published PRR paper](https://iris.unitn.it/retrieve/0a3bd6f0-4bab-4e6d-a039-fd63f9de1d91/PhysRevRes_func-observability.pdf#page=4), page 043195-4, confirms the wording issue left open by A06: Definition 3 omits an explicit `x₁∈U` restriction, as arXiv v1 does. The surrounding development and Theorem 2 are local. The example refutes the literal global reading and supports the intended local reading; it does not refute the correctly localized theorem. The larger questions of nonlinear geometry, embeddings, observer construction and reliability remain available.

## Remaining corrections and qualifications

**Correct the Kalman explanation.** A06 README item 10 conflates conditional expectation and best linear estimation. In the [university-hosted transcription of Kalman's 1960 paper](https://eceweb1.rutgers.edu/~gajic/pdffiles/519KalmanFiltering/kalman1960.pdf), Theorem 1-a explicitly removes the distribution assumptions for squared loss. The conditional mean minimizes mean-square error without Gaussianity. Under joint Gaussian conditions it is affine, or linear after centering; without them, an optimum restricted to linear estimators is generally a different object. If `Y` is uniform on `{-1,0,1}` and `X=Y²`, the conditional mean is `Y²` with zero error, while the best affine estimate is `2/3` with error `2/9`. The warning that an optimal point estimate need not be a possible state remains valid; its stated justification needs repair.

**Qualify the Gaussian-support statement.** Gaussian observation noise does not alone make posterior support the whole state space. A strictly positive likelihood preserves the prior's support under ordinary finite-dimensional Bayesian conditioning; a restricted or singular prior remains restricted. Full nondegenerate Gaussian models support the stronger conclusion. Distinguish a probability-supported conclusion from exact determination without describing all probabilistic conclusions as unwarranted.

**Keep nonemptiness separate.** `outer_sound` establishes preservation of universal containment under outer approximation. It has no nonemptiness premise. A positive settled answer also needs compatible cases; otherwise universal acceptance can be vacuous. `outer_hides_inconsistency` makes this risk visible within the return itself.

**Keep the structural evidence at its tested scope.** The Jordan counterexample agrees with the [2025 PBH source](https://arxiv.org/html/2402.03245v2): the general test is insufficient outside its extra hypotheses. The exact replay strengthens confidence in the reported finite discrepancies. The search does not resolve the broader structural dispute or prove a graph theorem. Source theorem/example numbers vary between presentations, so identify the actual formulas and hypotheses.

## The broader investigation to reopen

A06 learned a useful connected portion of exact recovery and set-based information preservation. It did not yet develop observer design and convergence, numerical conditioning, probabilistic filtering, continuous-time reconstruction, unknown inputs, model identification or experimental choice as sustained theory. These are substantive continuations, not defects to be cured by a checklist of isolated lemmas.

The preparation gives the continuation deeper roots. `State/Accounts.lean` distinguishes installation, connection and bearer identity and shows why record profiles alone need not be physical states. `History/Keyed.lean` relates histories and keys to middle exchange and restricts transport to reached middles through `RightSatOn`. `Records/Forgetting.lean` shows that added history structure preserves old possibilities only under coverage, and that an untimed log can leave duration entirely open. These historical Second Assembly results require transfer before use as N-r2 theorems, but they already change what is worth asking.

A09 should therefore learn observability, estimation and experimental inquiry broadly while developing a substantial connected Lean contribution. Its work should meet A07's bearer and meaning questions, A08's organized states and operations, and A10's histories and revision. The central question is what an observation or experiment permits us to conclude when conditions, organization, uncertainty and model interpretation can all remain open—and what information must persist for later prediction, correction and reconsideration. This may change Book I's account of supply and warranted conclusions and Book II's account of composition as well as Book III.

## Independent source-bound verification

All five returned Lean modules freshly elaborated at exact head `2e58251b85232b012d83819e1437f978395d8e93`, comparing with `c614d4d57937fa972b1d254c81d8d8a26c9367eb`. The [machine-readable receipt](review/SOURCE_BOUND_VERIFICATION.json) records source hashes, compiler controls, diagnostics, persisted-declaration audits and the final foundation recheck. Every module passed. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`; false-proof, explicit-sorry and hidden-sorry controls were rejected as intended, and the valid lint control passed with its warning.

The exact N-r2 archive and all 372 native files were verified against the [foundation receipt](../B3-A01/FOUNDATION_LOCK.md). Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` matched the lock. The existing foundation build was verified and reused, not freshly replayed; the research modules were newly elaborated.

The final check was:

```sh
python3 -I -B scripts/research-lean.py check --base c614d4d57937fa972b1d254c81d8d8a26c9367eb
```

It ran with the exact required import closure restored from the authenticated pinned Mathlib bundle. An initial full-cache unpack exceeded this review environment's temporary storage; restoring the needed closure resolved that provisioning limitation. The original PR's automatic CI failed earlier because its minimal cache lacked `Mathlib/Tactic.olean`, not because Lean rejected a theorem. The new continuation workflow selects the full pinned cache automatically, while manual dispatch retains the minimal option. The local successful check does not retroactively change PR #29's CI status.

The [returned experiments](review/EXPERIMENTS.json) also reproduced successfully. The [exact PBH replay](review/EXACT_PBH.txt) confirmed the 144 flagged realizations. The finite structural search remains numerical evidence in its tested regime, not a proof of a general graph or observability theorem.

These checks establish the formal consequences of the supplied definitions. They do not validate physical observation laws, prove external source theorems that were not formalized, transfer the historical preparation, or adopt the mathematics. Continue through the [substantial parallel investigations](../B3-REOPENED/README.md), especially [A09](../B3-A09/README.md).
