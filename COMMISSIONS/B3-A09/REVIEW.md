# B3-A09 — managing review and connected questions

**Reviewed December 2, 2026 (America/New_York); provisional research, not adoption.** A09 substantially answers its [broad observability and experimental inquiry brief](README.md). It learns from a connected body of source theory, develops general Lean mathematics, accepts consequential criticism and connects experimental access, exact recovery, numerical reliability, observers and retained information. The source judgments identify actual copies and limits. This is meaningful progress on Will's [original request to learn other formalisms](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#substantial-study-of-other-formalisms), while substantial nonlinear, probabilistic, design and interpretation questions remain open.

The strongest contributions are the destructive adaptive-testing theorem; the finite linear horizon bound; the critic's exact explanation of the eigenvector PBH test; functional-observer closure with output feedthrough; the canonical future-answer summary; and the cost/weighted-filter bridges. Important corrections remain in the descriptions of finite experimental access, global stability, observer existence, reachability, historical recovery and duality. Several original preparation questions also become sharper.

This review integrates findings into fourteen existing records, with [A07](../B3-A07/REVIEW.md), [A08](../B3-A08/REVIEW.md) and [A10](../B3-A10/REVIEW.md) preserved. It follows Will's [direction to keep live questions without permanent tracks](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#live-questions-without-permanent-tracks). It issues no successor commission and makes no mathematical adoption or Phase B assembly.

## Source identity and verification

| Item | Exact source |
| --- | --- |
| Return | [PR #37](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/37), head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd |
| Issued base | a55503a78af2507dab09d974972ab513afb0ce70, research/b3-a09-observability-estimation |
| Account and formal work | [Pinned inquiry directory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd/COMMISSIONS/B3-A09/inquiry): five investigator modules, critic module, account, source judgments and executable companion |
| Foundation | Exact [N-r2 receipt](../B3-A01/FOUNDATION_LOCK.md); source commit 1487703e509dd1acffe533448e7d486028aa15e1; archive SHA-256 4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4 |
| Existing work reused | A06 Filter is a local Lean dependency. The preparation's histories/records material is read for interpretation; no new historical source transfer is claimed by A09. |
| Managing comparison | Main at 2c90c3ae765ae2d14d322f7b4e7c7f80676d014c, including the completed A07/A08/A10 reviews |

[Independent source-bound verification passed](review/SOURCE_BOUND_VERIFICATION.json) at the exact returned head above. All six selected A09 modules and the reused A06 Filter module were freshly elaborated: seven distinct modules, fourteen elaborations including repeated dependency builds. All compilation and persisted-declaration audits passed without research warnings. The distinct module audits cover 481 persisted declarations, including generated declarations, and report only propext, Classical.choice and Quot.sound. Compiler controls accepted the valid lint-warning example and rejected a false proof, sorry and a named declaration with its sorry warning suppressed.

The check verified N-r2's source and existing foundation build before and after research elaboration; it did not freshly replay the foundation proofs. Lean's hasSorry diagnostics and imported-module axiom audit cover persisted declarations; explicitly suppressed anonymous examples do not persist and are outside that audit. The first local attempt stopped at an absent pinned Mathlib cache dependency. After restoring it, the complete selected run above passed. The original return's [GitHub research check](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/47008699957) also passed.

The [executable companion was independently rerun](review/EXPERIMENTS.txt): all twelve checks passed. Its exact rational examples and numerical experiments have their stated scope; its elimination algorithm is not verified Lean. The additional counterexamples, cross-return correspondences and probability calculations below are managing analysis, not newly claimed Lean theorems.

## 1. Capabilities to compare, not a single ladder

The return usefully separates distinguishability, exact resolution, stability, recursive estimation, asymptotic estimation and probabilistic support. Its own account says these differ in kind. Preserve that qualification: they are not one implication ladder.

| Capability | What is supplied or established | What does not follow automatically |
| --- | --- | --- |
| Exact resolution | Equal records imply equal target answers on an admitted family | An executable decoder, uniform error tolerance or model adequacy |
| Quantitative recovery | A specified reading error controls target error | The same bound after changing domain, units or error model |
| Recursive observer | A retained estimate follows a supplied update and error law | Closure on the original target coordinates, or convergence of that error |
| Asymptotic estimation | Errors along trajectories decay under additional stability conditions | A uniform finite-time bound over an unbounded admitted family |
| Weighted inference | Nonnegative weights aggregate along compatible paths | A normalized posterior or justified independence assumptions |
| Experimental identification | A permitted procedure distinguishes the selected target | Preservation or recovery of every pre-intervention condition |

Time indexing matters. Recovering an initial condition from observations differs from estimating a current condition which the dynamics have made independent of that initial condition. A reset can make the current value known without revealing the initial one. The returned observer examples and A10's reset/return mathematics support this distinction.

## 2. Experiments: destructive tests and finite access

Experiments.destructive_adaptive_resolves and destructive_no_fixed_plan are strong results. Three tests read a Boolean selector a, read b while destroying c, or read c while destroying b. The target is b when a is true and c otherwise. Reading a and then choosing the relevant test resolves the target. The fixed_blind invariant proves that every finite fixed sequence, however long, remains blind to one relevant original coordinate. This directly advances original PA-D02(d), concerning acts that remove an observable.

The repeatable result is also correct, but its interpretation needs a further premise. adaptive_le_joint_of_repeatable says that every adaptive transcript factors through the ideal joint record of all experiments. It does not establish that this joint record is obtainable by a finite fixed plan.

An analytical counterexample fits the actual generic types. Take cases (n,b) in ℕ × Bool, target b, a test index returning n, and tests k returning 1 exactly when n=k and b is true, otherwise 0. Every test leaves the case unchanged. The depth-two strategy “read index, then test n” resolves b. Every finite fixed sequence misses some numbered test n and therefore fails to distinguish (n,false) from (n,true). The infinite joint record still resolves b, so the returned theorem remains valid.

With a finite menu, or a strategy using only finitely many experiments across all branches, performing those tests in a fixed order supplies the repeatable counterpart. A depth bound alone does not ensure finite branching or a finite set of tests across branches. Thus “adaptivity buys economy, never identifiability” is justified relative to the ideal joint record or with the relevant finite-access premise. Fresh noisy repetitions require their own model; the current proof uses deterministic readings and identity updates.

The intervention example separates organization from the condition an intervention overrides. Forcing the two Boolean valve positions identifies series versus parallel arrangement while failing to recover their pre-intervention positions. The imposed post-intervention positions are supplied and known. The model is a logical example, explicitly not a plumbing diagnostic law. It uses one common coordinate schema; combining it with A07's organization-dependent carriers remains work.

Known-input independence is proved for a fixed linear model, initial family, horizon, channel and initial-state target: the same known forced response cancels when comparing two initial conditions. Unknown inputs, unknown parameters, input-dependent admissibility and changing channels alter that question. The bilinear and pulse examples distinguish input choice from state recovery under a fixed known law and from identifying that law itself. Hermann and Krener's [original discussion, p.733](https://www.math.ucdavis.edu/~krener/1-25/10.IEEETAC77.pdf), supports the supplied-input distinction; its nonlinear geometry is not transferred.

## 3. Linear recovery, horizons and the actual PBH question

The submodule criterion is sound:

$$
\operatorname{Resolves}(P,O,F)
\quad\Longleftrightarrow\quad
P\cap\ker O\subseteq\ker F.
$$

It also gives a classical linear decoder on P. A conservation constraint or fixed parameter need not define a submodule, however. Analytically, on Γ={(1,y)}, O(x,y)=y resolves F(x,y)=x as 1, but no linear decoder works because a linear map sends 0 to 0. For an affine family x₀+P, the direction-kernel criterion gives an affine decoder
F(x)=R(Ox)+(Fx₀−R(Ox₀)). This extends the interpretation without contradicting the proved submodule result.

The finite-horizon theorem is substantive. The unobservable subspaces descend; strict decreases cost dimension; equality of successive stages persists. In finite dimension n, recovery from some finite history is therefore recovery from a history of length n. This closes A06's discrete linear horizon gap. Continuous-time interval and Gramian bridges remain separate.

The PBH contribution also earns its scope. The eigenvector condition is necessary, and diagonalizability over the chosen field supplies sufficiency. The critic clarifies the exact target-uniform condition. Let U be the never-seen subspace and E the span of unobserved eigenvectors. Always E⊆U; the eigenvector test is sufficient for every target precisely when U=E. Generalized eigenvectors can make the containment strict. A hidden real rotation also shows why a test ranging only over real eigenvalues may be vacuous.

The [source PBH paper](https://arxiv.org/html/2402.03245v2) gives the diagonalizable corollary and a target-specific Jordan lead-column condition that also covers some nondiagonalizable systems. These are different sufficient premises: diagonalizability does not require that lead-column condition. A09 proves the diagonalizable case, not the full lead-column theorem. The source quantifies over complex eigenvalues. HTML and PDF numbering differ; the formulas and hypotheses identify the claims more reliably than the theorem number.

The structural comparison is now appropriately qualified. Existence of one recovering realization differs from generic recovery, and the class of admitted matrix patterns matters. The static determinant example and the critic's two realizations of ZFD Example 1 establish real realization dependence. They do not decide the full graph-theorem dispute. PNAS's [single-entry-row premise](https://arxiv.org/pdf/2201.07256) excludes the static multi-entry example; [ZFD's broader structure class](https://arxiv.org/html/2409.17100v1) admits it. Random integer frequencies are not a proof of a measure or genericity claim.

## 4. Numerical reliability is relative to a domain and an error account

The linear stability theorem assumes finite-dimensional observation space; it need not assume finite-dimensional state domain. Under its normed linear hypotheses, exact recovery is equivalent to a finite bound
‖Fx‖≤κ‖Ox‖. With a supplied decoder R of gain κ, guarded_decision proves the upper-threshold implication Rw+κε≤c and ‖Ox−w‖≤ε imply Fx≤c. Its estimate-to-target bound is κε; the separate target_error_bound compares two cases compatible with the same reading and gives diameter at most 2κε. Band criteria need the corresponding two-sided reasoning. To make an actual settled answer, retain the model/error premise for the actual case and nonemptiness of the compatible family.

For reading (x,t·y) and target y, nonzero t gives exact recovery but gain at least 1/|t|. The interpretation is quantitative, not merely a rank test:

| t | Gain $1/\lvert t\rvert$ | Target error bound at reading error 10⁻⁴ |
| --- | --- | --- |
| 1 | 1 | 10⁻⁴ |
| 10⁻² | 100 | 10⁻² |
| 10⁻⁴ | 10⁴ | 1 |
| 10⁻⁶ | 10⁶ | 100 |

Units and the error model must change together. The companion's guarded-decision experiment is useful evidence in its bounded-noise, separated-threshold regime, not a universal empirical validation.

The critic correctly repairs the cubic example: x³ has no global Lipschitz inverse but satisfies |x−x′|³≤4|x³−x′³|, giving a uniform Hölder bound. A further correction is needed for the exponential example. It has no uniform global inverse modulus for absolute reading error on the whole positive reading range. It does not lack local continuity or every useful error guarantee.

Analytically, on x,x′≥a,
|x−x′|≤e⁻ᵃ|eˣ−eˣ′|.
With a relative error |w−eˣ|≤ηeˣ and 0≤η<1,
|log w−x|≤−log(1−η).
These are different domain/error claims. Preserve them as opportunities to study regime-sensitive quantitative resolution.

An earlier-book question follows. Approximate agreement |x−y|≤ε is not generally transitive: 0 agrees with ε and ε with 2ε, while 0 does not agree with 2ε for ε>0. Quantitative resolution therefore cannot simply be treated as another ordinary answer partition. A guarded Boolean criterion still has exact answer classes. The relation between metrics, decision margins and exact partitions deserves its own connected foundations, without declaring the current partition account defective for the job it actually does.

## 5. Observers: closure, error dynamics and existence

The functional closure theorem is a genuine reusable characterization:

$$
\exists N,J:\ FA=NF+JC
\quad\Longleftrightarrow\quad
\ker F\cap\ker C\subseteq\ker(FA).
$$

It says that the current target together with the current reading determines the next target. The critic supplies the missing output-feedthrough bridge: the condition with the next reading included is equivalent to
(F−EC)A=N(F−EC)+JC.
The estimated output w+Ey then has the proved error powers. This is more than an analogy between two rank conditions.

Correct the account's “Does Eq. 3 give an observer? No” wording. The [PNAS paper, pp.2–3](https://arxiv.org/pdf/2201.07256), explicitly says functional observability gives theoretical existence of some augmented functional observer. A09 demonstrates that a recursion closed on the original target coordinates can fail, so augmentation may be necessary. It does not refute existence of all augmented observers. The source uses continuous-time dynamics; A09 proves discrete-time algebra and error powers. Stable design, Eq. 5 and pole placement are not formalized.

The distinction from an exact set filter is also important. A point-observer construction presupposes consistent process/readout data. A set filter can track whether any compatible case remains. The critic's constant-target example proves that observer closure does not by itself supply the observation-conditioned lumpability needed by a consistency-aware view filter.

observer_error proves cancellation under a supplied known input. This is an ingredient of observer/controller separation, not the full separation theorem. deadbeat_exact gives finite exact tracking under nilpotence. contraction_bound proves a power bound for a nonnegative factor ρ; convergence further needs ρ<1. No general limit theorem or full detectability equivalence is established in the file. The critic's gain_invisible_on_neverSeen is nevertheless strong: on the entire unobservable subspace, every observer gain leaves the error evolving under A itself, including rotations and generalized eigenvectors.

An analytical extension makes the warrant question clearer. In the unobserved decay model xₙ=2⁻ⁿx₀, every fixed trajectory tends to zero. If the initial family is all ℝ, the current family is still all ℝ at every finite n. Thus pointwise convergence supplies no uniform finite-time tolerance over that admitted family. If |x₀|≤R is supplied, the current family lies in [−2⁻ⁿR,2⁻ⁿR] and eventually settles a tolerance. The extra bound, not an additional measurement, changes the warranted conclusion. This also connects to [Åström–Murray's observer discussion](https://www.cds.caltech.edu/~murray/books/AM08/pdf/am08-outputfbk_28Sep12.pdf).

## 6. A09 and A10 identify the same future information

summary_filter_iff is correctly recognized as an application of N-r2's existing resolves_iff_factor. Its useful organization is the explicit collection of admissible information states. The critic's future-answer result adds the substantive minimality statement.

For updates U and current question q, define

$$
r_\Gamma(w)=q(\operatorname{runU}(U,w,\Gamma)).
$$

It answers q at the empty word. Every exact self-updating summary that answers q on an update-closed collection resolves this map. The canonical map itself has the explicit total update

$$
(\Psi_o r)(w)=r(o::w).
$$

This shift works even for functions r not realized by an inquiry state; it needs neither a chosen default decoder nor nonemptiness of the answer type.

The connection to A10 is exact at matching data. Set act(Γ,o)=U(o,Γ), and obs=q. Induction identifies the two word-running definitions, so equality of A09 future maps is exactly A10's Fut relation with all operations allowed. Restricting to allowed-operation or closed-state subtypes gives the corresponding scoped comparison. A09 presents a function; A10 presents its equality relation. This is managing analysis of the returned definitions, not an extra cross-import Lean theorem.

The critic also proves that a summary sufficient to decode all future q answers need not update all of its own extra information. The phenomenon does not depend on the formal example's constant q. Analytically, preserve b in states (b,i), send i=0 to 0 and i=1,2 to 2, take q=b and summary (b,[i=2]). Every future q is recoverable, but equal summaries at (b,0) and (b,1) have unequal successors. The canonical future map updates; arbitrary finer descriptions need not.

The improved information-state example is genuinely useful. Its declared collection {{0},{0,1},{2,3}} contains two different states of information with the same summary and successor, while pointwise lumpability fails within the union of its physical possibilities. The collection excludes singleton {1}, not physical state 1. It is update-closed, but the code does not derive all three members from one initial inquiry under its sole update. It can be understood as a union of reachable collections from two allowed initial families. State this scope instead of treating declared closure as a proof of single-inquiry reachability.

Neither future-map result supplies a finite representation, effective minimizer, growth bound, physical interpretation or coherent semantics for every revision. A10's mixed-operation question remains essential: sufficiency for separate operation classes can miss distinctions exposed by their interleaving.

## 7. Costs, sets and weights: connected recursions with different meanings

costToArrive_eq_iInf is a genuine dynamic-programming proof on arbitrary carriers with nonnegative extended-real costs. It computes an infimum over histories ending at a condition. A strict budget is achieved iff that infimum lies strictly below the budget. With a nonstrict budget, attainment matters: arbitrarily small positive costs can have infimum zero without any zero-cost history. The critic proves attainment and the nonstrict characterization for finite carriers.

The set filter is recovered by assigning 0 to permitted choices and ∞ to forbidden ones and taking a strict unit sublevel. This directly reuses A06's consistency theorem. General finite budgets can retain residual-cost distinctions that an unweighted feasible set loses.

ellipsoid_determines is stronger than its name suggests. For a fixed positive-definite, degree-two homogeneous shape Q, equality of nonempty sets {x | Q(x−c)+d≤1} determines the center, and also the offset in a nontrivial real vector space. The proof does not require quadraticity, convexity, continuity or finite dimension. A squared ℓ¹ norm is an admissible non-ellipsoidal example.

Keep the nonemptiness premise. Every offset d>1 gives an empty set regardless of center, even in positive dimension. In zero dimension, distinct feasible offsets can give the same singleton set and still differ under later budget expenditure. The source [Bertsekas–Rhodes paper, pp.118–119](https://www.mit.edu/~dimitrib/RecursiveStateEstimation.pdf), explicitly assumes permissible observations for its exact energy ellipsoid; its shape is data-independent and its center/offset are data-dependent. A09's generic infimum proof is an adaptation, not a transfer of continuous Riccati formulas or their attainment proof.

Probabilistic proves a second connection to the same relational filter. It uses arbitrary nonnegative initial, transition and likelihood-like weights on a finite carrier. Positive sum-product path weight is equivalent to existence of a path with positive factors. Its support therefore equals the set filter defined by positive transition and observation weights.

This is a Bayes-style weighted recursion before supplying normalization and a probability model that justifies the factorization. All-zero weights correctly represent an inconsistent record, not a posterior to normalize. A positive likelihood preserves support in one update; prediction can change it. Neither densities nor continuous probability-zero events are covered by the finite support theorem.

The two routes clarify the shared algebra without equating their interpretations:

| Retained object | Path aggregation | Passage to compatible cases |
| --- | --- | --- |
| Nonnegative weights | Sum of products | Positive weight means some positive-weight path |
| Nonnegative extended costs | Infimum of summed costs | 0/∞ indicator costs recover exact feasibility |
| Compatible set | Existential relational composition | Retains possibility, not general weights or residual budgets |

kalman_correction supplies the requested finite separator: for Y uniform on {−1,0,1} and X=Y², the conditional-mean expression has zero squared error while every affine estimate has error at least 2/9. Lean proves the finite polynomial average calculation, not a conditional-expectation development or a Kalman recursion. The general source claim is correctly repaired: [Kalman, Theorems 1-a and 2](https://eceweb1.rutgers.edu/~gajic/pdffiles/519KalmanFiltering/kalman1960.pdf), distinguishes squared-loss conditional-mean optimality from the optimum restricted to linear estimates.

## 8. Physical history, provenance and probabilistic corroboration

Equal current compatible sets remain equal under the same fixed future filters, while merging dynamics can erase which initial conditions were compatible. Injective deterministic dynamics are sufficient for recovering the full compatible initial family from the current family under the supplied model. Injectivity is not a general dividing premise for every past question or revision.

For a selected historical question g on compatible initial family P, the relevant criterion is that g be constant on the fibers of the endpoint map f^[k] on P. Noninjective f(b,c)=(b,false) still preserves the past value of b. More importantly, even identity dynamics do not restore discarded source dependence: A10's independently supported and copied reports can give equal current families and different withdrawal results. Physical reversibility, earlier accepted answers, old meanings and surviving warrant are different consumers.

A future-answer map supports past-directed queries only when its carrier still contains enough history to define them. Changing the query cannot reconstruct information already erased from that carrier.

An analytical A09–A10 example makes the probabilistic issue concrete. Under a fair binary prior and a symmetric report channel correct with probability 9/10:

| Record | Posterior probability of the positive hypothesis | Support |
| --- | --- | --- |
| One positive report | 9/10 | Both hypotheses |
| Two positive reports, conditionally independent given the hypothesis | 81/82 | Both hypotheses |
| One positive report and an exact copy | 9/10 | Both hypotheses |

The same possible cases survive, but the warranted weights differ. Repeated likelihood multiplication needs a dependence account. A10's process provenance and alternative-support distinctions therefore matter to probabilistic inquiry as well as withdrawal. This is an analytical example, not returned Lean or a general reliability model.

The original PA-D09 discriminator also needed correction. It says that any probability model makes breach probability rise after a second possible irreversible breach opportunity. On one fixed probability space, cumulative irreversible breach events B₁⊆B₂ satisfy P(B₂)−P(B₁)=P(B₂∖B₁)≥0. Strict increase requires positive incremental breach probability. Perfect correlation or zero additional risk can give equality; independence is unnecessary. Posterior probabilities conditioned on different later evidence need not be monotone. The live discriminator is corrected with its historical source retained.

## 9. Earlier foundations and source judgments

A09 proposes useful earlier-book directions: experiments with effects, quantitative recovery, canonical future information, and organization identified through interventions. The justification for those proposals should use N-r2's actual content.

Book I already has family-relative Resolves, at-most-one outcomes compatible with inconsistency, Approximation.oneSided_of_outer, and determined_of_outer/determined_of_bounds with nonemptiness or witnesses. Thus “determined given consistency” alone does not identify a missing basic judgment. The promising development connects those existing distinctions to observer interfaces, quantitative moduli, error models and the treatment of inconsistent records. The canonical future construction and its relationship with A10 remain substantive additions to consider for earlier-book placement.

One source judgment reverses an implication. The [duality paper](https://arxiv.org/html/2401.16372v2), weak-duality theorem, proves functional observability of (C,A;F) implies output controllability of the transposed system (Aᵀ,Cᵀ;F). Its converse requires an additional geometric condition. The return correctly states this in one column and then incorrectly says observability need not permit steering “in the dual sense.” Correct the direction while keeping mathematical duality distinct from actuator access or control of the same physical subject. No duality theorem is transferred by A09.

The source engagement is nevertheless substantial. The investigator names the copies read, distinguishes the 2006 textbook draft from the later guide, and describes productive disagreements and unformalized work. The critic materially changes the mathematics and framing. Further theory learning remains valuable: nonlinear local/weak notions, unknown-input observers, stable design, smoothing, continuous probabilities, sufficient statistics, experimental optimization and diagnostic histories are still bodies of inquiry, not a list of miniature assignments.

## 10. Live questions and integration

Fourteen existing records receive the reviewed findings: observability and estimation; state through interfaces; state-formation operations; PA-B01, C02, C04, D01, D02, D04, D07, D09, E07, E08 and G04. The original questions and earlier reviewed evidence remain visible. PA-G04's historical downstream placement no longer excludes present research on model identification, scope of law and the observation/control distinction; its physical interpretation and eventual book placement remain open.

The connected question after all four returns is: **what can a feasible inquiry preserve and warrant through its intended operations, under a supplied uncertainty and interpretation account?** Exact future equivalence, finite experimental access, stable recovery, observer memory, weighted inference and revision of supporting grounds impose related but different demands. A canonical exact quotient does not by itself choose a numerically reliable, finite or revision-capable representation.

Preserve the positive constructions alongside their limits. Study how model acquisition, regime choice and interpretation affect which operations and errors are admitted. Keep minimal observer augmentation, quantitative resolution, mixed physical/inquiry operations, probabilistic dependence and historical recovery in conversation. The existing register is the home for these questions; this review creates no replacement commission or permanent track.

