# B3-A06: independent critic's report

**Scope.** I read the commission brief, the source guide, the Phase A guidance, the investigator's `Linear.lean`, `Filter.lean`, `Interface.lean`, `Nonlinear.lean` and `check.py`, and the B3-A06 paragraphs in the three modified research records. I did not read `observability/README.md`. I checked the consequential N-r2 declarations (`Resolves`, `SuffOn`, `Recognizes`, `image_update_iff`, `updated_field_view`, `PreSurgery`, `Amalg`, `field_of_amalg`, `diagS`, `nonidentifiable`) against their actual bodies; `#print` output is reproduced in my probe run. I fetched the sources myself: arXiv 2402.03245v2 (HTML), arXiv 2201.07256 (PDF), the Bertsekas–Rhodes author PDF, Hermann–Krener 1977 (the course-hosted PDF of the IEEE original), and arXiv 2301.04108 (PDF). The investigator's files are unchanged.

**Evidence produced.**
- `CriticProbe.lean` (namespace `B3A06.Critic`; imports only N-r2 and Mathlib). It elaborates against N-r2 with no errors, warnings or `sorry`. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. `scripts/research-lean.py check --base c614d4d…` reports `ok`.
- `critic_pbh_exact.py`. It replays `check.py` part 4 with the same seed and decides every reported discrepancy exactly.

## Reconstruction (my own statement of what is being claimed)

1. **Exact recovery of a linear target from a linear reading of the whole space is kernel inclusion.** The recovery map can be chosen linear. On a restricted admitted family the kernel test is only sufficient. For a discrete-time autonomous history, resolution means the target vanishes on the zero-history set.
2. **Exact sets of possible states under per-step uncertainty have a forward recursion.** The recursion alternates successor and restriction. Images of that set under a coarser view update exactly under stated conditions. A summed budget breaks sufficiency of the set of positions alone.
3. **Exterior resolution of an inside target versus interface factorization.** Interface factorization implies exterior resolution, and the converse holds under `Amalg`.
4. **Local rank conditions give only local conclusions.** For `y = x²` the state is resolved only after a sign-restricted admitted family is supplied.

## Challenges and verdicts

### 1. Linear translation: confirmed, with scope notes

- **`resolves_univ_iff_ker_le` and `hist_resolves_iff` are correct.** `Resolves Set.univ` is exactly "equal readings give equal targets for all initial states". That is the source Definition 2 of the 2025 paper: unique determination of `F x(0)` from `u, y` on `[0, t₁]`, for any unknown initial state. The Lean results drop four things:
  - **Continuous time.** The source is continuous time, so `t₁` is real. In the linear case the output on an interval determines all derivatives, and the unobservable set of the interval equals `ker O_n`, which matches discrete `Unob n`. The equality needs Cayley–Hamilton, which the investigator correctly says is not proved (`unob_stable` gives only stabilization).
  - **Inputs.** For linear systems with known inputs, superposition makes dropping them harmless. This does not transfer to unknown inputs.
  - **The finite `N`.** `jordan_not_recoverable` quantifies over every `N`, so it does refute "∃ finite interval".
  - **The field.** The kernel criterion is field-independent. Rank over ℚ equals rank over ℝ or ℂ for rational matrices, so the ℚ examples are not weakened.
- **Rank form.** The rank form `rank[O;F] = rank O` is never stated in Lean. The step `row F ⊆ row O ⇔ ker O ⊆ ker F` needs finite dimension (annihilator duality). The investigator says so. This is a scope note, not an error.
- **`jordan_pbh_holds` is statement 4.** I checked direction, orientation and quantifier against arXiv 2402.03245v2:
  - Statement 4 stacks `λIₙ − A`, `C`, `F` **as rows** and quantifies **over all λ ∈ ℂ**.
  - Example 2 prints `A` as the upper-shift Jordan block with `C = [0 0 1]` and `F = [0 1 0]`. `AJ x = (x₂, x₃, 0)` is that matrix acting on columns. The orientation matters: with the transposed (lower) shift, `CA = F` and the system would be functionally observable.
  - The Lean statement "F is a combination of the components of `l•x − A x` and `C x`" is the row-space form. Because `K` is an arbitrary field, instantiating `K = ℂ` gives exactly "∀ λ ∈ ℂ".
  - The source treats statement 4 as valid only under the lead-column condition, and in its Historical Remark 1 as only necessary in general. The investigator claims only failure of sufficiency, which matches the source.
- **`restricted_*` and `snapshot/history/state_never_resolved`:** confirmed. The checks are independent in `check.py`, and the Lean proofs are direct.

### 2. Bertsekas–Rhodes: scope note on (a), overstatement on (b)

**(a) `consistent_eq_filt` is faithful to the B–R instantiation.** Instantiate `R m m' := ∃ w, wᵀQ⁻¹w ≤ 1 ∧ m' = Φm + Gw`, `Obs m z := ∃ v, vᵀR⁻¹v ≤ 1 ∧ z = Hm + v`, and `Γ₀` the initial ellipsoid. Then `consistent` is B–R's instantaneous-constraint `X(k|k)`.

There are two differences:
- **Attribution.** The recursion itself is not in B–R. They state that the exact set is convex, generally not an ellipsoid, and not finitely describable, and they bound it by an ellipsoid. The record line "Exact possible-state recursion under per-step bounds is Bertsekas–Rhodes's `X(t|t)` without ellipsoids" should say the **set** is B–R's and the **recursion** is the standard set-membership recursion, proved here.
- **Indexing.** B–R's discrete Appendix I effectively starts measurements at index 1 with the prior `x₀`. This is harmless: put `Obs · (y 0) = True`.

**(b) `energy_record_insufficient` is a correct theorem but not an analogue of B–R's energy case.** The record sentence "Under a summed budget the possible-state set is not a sufficient record" is an existence claim that the toy establishes. Its suggested link to B–R is wrong in the direction that matters.

In B–R's energy case:
- The constraint is one joint sum over initial error, process noise **and** measurement noise.
- `X(t|t) = {ξ : (ξ − x̂)ᵀΣ⁻¹(ξ − x̂) ≤ 1 − δ²(t)}`.
- `Σ(t)` solves a data-independent Riccati equation and can be precomputed.

So the set, together with the clock and the model, **determines** `x̂` and `δ²` whenever it is nonempty. If it is empty it stays empty, since `δ²` only grows. B–R's exact set is therefore a sufficient record. Carrying `δ²` is a parametrization, not extra information.

I prove the mechanism in one dimension (`B3A06.Critic.sublevel_determines`): with known `σ > 0`, the nonempty set `{ξ | (ξ−c)²/σ + d ≤ 1}` determines `(c, d)`.

What separates the toy from B–R is this. In B–R the cost-to-arrive is a quadratic with known Hessian, so its residual budget at each state can be read off its own sublevel set. In the toy, a unit move costs 1 whatever the position, so the residual budget is invisible in the position set.

**Repair.** State `energy_record_insufficient` as "a summed budget *can* make the possible-state set insufficient". Add that sufficiency holds when the cost-to-arrive belongs to a family determined by its 1-sublevel set given known data, as in the linear–quadratic case. The PA-D07 obligation should be reworded the same way: "carry the residual constraint, **or show it is recoverable from the retained set**".

### 3. `view_filter_of`: confirmed as stated; the record's "iff" is an error; repaired

`view_filter_of` is correct and claims only sufficiency.
- `hrec` does not assume the conclusion. It is exactly N-r2's condition for the restriction step over *all* subfamilies of `D'`.
- `hpost` handles successors that leave `D`.
- One caution: the result is one step. To iterate it you need `D' ⊆ D`, for example an invariant `D = D'` with `post R D ⊆ D`. Without that the statement does not yet give a recursive filter.

**Decisive failed inference.** The PA-D07 record says a coarser view "updates by itself **iff** it is lumpable for the step (`post_image_update_iff`) **and** recognizes the readings (N-r2 `image_update_iff`)". Each "iff" is true for its own step taken over all families. The composite "iff" does not follow, because the intermediate family `post R Γ` is never an arbitrary subfamily of `D'`. Both hypotheses can fail while an exact composed filter exists:

- **`exA_*` (`Fin 4`).** The past view separates `0` and `1`. Their successors `2` and `3` share a view, and the reading excludes `3`. An exact filter exists and lumpability holds, but **no** `D' ⊇ post R D` makes the reading recognizable from the view (`exA_not_recognized`).
- **`exB_*`.** `0` and `1` share a view. `0 ↦ 2`, and `1 ↦ 2` or `3`, with `2` and `3` in different views. Every reading excludes `3`. An exact filter exists and recognition holds on `post R D = {2,3}`, but lumpability fails (`exB_not_lumpable`).

**The exact criterion** is `view_filter_iff`: an exact one-step view filter exists iff the view is lumpable for the observation-conditioned step `R m m' ∧ Obs m' y`, for every `y`. It is a one-line corollary of the investigator's own `post_image_update_iff` together with `restrict (post R Γ) (Obs · y) = post (R ∧ Obs · y) Γ`. This discharges the record's open opportunity "necessity of lumpability for the composed view filter": lumpability is not necessary, and the conditioned lumpability is necessary and sufficient. The field statement then follows from `updated_field_view`, as in `view_filter_of`.

**Repair.** In PA-D07 replace "iff it is lumpable … and recognizes the readings" with "if …; exactly iff it is lumpable for each observation-conditioned step (`B3A06.Critic.view_filter_iff`)".

### 4. Interface: confirmed; `Amalg` is sufficient but not needed; exact condition supplied

- **`ext_resolves_iff_iface` is correct.** I traced the witness identity. `compat m'` turns `ι(ins m) = ι(ins m')` into `ι(ins m) = κ(out m')`. `Amalg` gives `m''` with `ins m'' = ins m` and `out m'' = out m'`. Resolution is applied to the pair `(m'', m')`, which share `out`, and `ins m'' = ins m` carries the result back. There are no hidden emptiness or witness issues.
- **`Amalg` is not needed for the converse.** The exact condition for the converse to hold for every inside target is a **zigzag** condition: members with equal interface values are connected by a chain of shared-inside or shared-outside links (`iface_converse_iff_zigzag`). `Amalg` gives a zigzag of length two (`amalg_zigzag`). On the family `ell = {(0,0),(1,0),(1,1)}` with a one-point interface, the converse holds and `Amalg` fails (`ell_converse_without_amalg`).
- **`diag_ext_resolves_more` shows what it claims.** The interface is a single point. On the diagonal family the outside value determines the inside value, and `Amalg` fails. It is also exactly a failure of the zigzag condition: `diag` has no links between `(t,t)` and `(f,f)`.

**Record wording.** The state-through-interfaces sentence "under `Amalg` that is also necessary" is true. The follow-on "either `Amalg` (the interface is the whole route) or a named correlation" presents a false dichotomy. The zigzag condition is the exact supply, and it is strictly weaker than `Amalg`. Note also that `fieldEq_iff_amalg` characterizes field locality, a stronger property than recovery. That is why recovery needs less than `Amalg`.

### 5. Nonlinear: hypotheses confirmed; one source-reading finding

- **Hermann–Krener.** With `f(x,u) = 0` for every `u`, the observation space is `span{h}` and `dG(x) = span{2x dx}`. The rank condition holds pointwise at every `x ≠ 0`, and Theorem 3.1 is pointwise, so it gives local *weak* observability there. Example 3.3 (`ẋ = u`, `y = (cos x, sin x)`) is indeed HK's example that the rank condition does not give observability.
  - Small scope note: HK's standing `M` is a **connected** manifold. Apply the theorem on `M = ℝ` at points `x₀ ≠ 0`, not on the disconnected `ℝ∖{0}`. The Lean file does the former in substance.
- **PRR Theorem 2.**
  - **The quantifier issue.** Theorem 2 requires Eq. 18 on a neighbourhood. `gradient_span_off_zero` holds at every nonzero point, so the hypothesis is met on any neighbourhood that avoids 0, including the implicit constant-rank condition (rank 1). However, PRR's Definition 3, as printed, quantifies "for every state" `x₁` with `g(x₀) ≠ g(x₁)` and does not restrict `x₁` to `U`, unlike Definition 1. Read literally, the conclusion is false for this model, because `x₁ = −x₀` reads alike. I compiled this (`prr_local_vs_literal`): for every `x₀ ≠ 0`, Eq. 18 holds near `x₀`, the `x₁ ∈ U` reading of Definition 3 holds, and the literal reading fails. So `y = x²` is a separating example forcing the local reading of PRR's definition. The investigator's "local conclusions" is the correct reading, but this should be stated explicitly, since it is an interpretive choice about the source.
  - **Missing source theorems.** Neither source theorem is formalized. The file says so.
- **`tolerance_resolved` is true but trivial.** `x² ≤ 1` is a function of the reading. It shows that a whole criterion can be settled while the value is open. It does not show that a nontrivial criterion is settled by inference. The investigator's wording is acceptable; downstream records should not present it as more.
- **Nothing is claimed that the sources do not say,** apart from the interpretive point above.

### 6. `check.py`: confirmed, with one fragility and limited scope

- **Part 4 is fragile but the results hold.** It evaluates PBH at floating-point eigenvalues with a relative SVD tolerance of `1e-8`. For defective eigenvalues, numerical error on `λ` makes `λI − A` look full rank, which biases the test towards a spurious PBH *pass*, and those are exactly the discrepancies it counts. I replayed the same seed and decided all 144 discrepant draws (48 patterns × 3) exactly. All have rational eigenvalues (72 nilpotent, 72 with eigenvalue 0 in a defective block plus a simple nonzero eigenvalue), and exact PBH passes at every eigenvalue. The reported discrepancies are real.
  - All are patterns where the target does not reach the sensor and has no self-loop. This is consistent with the lead-column theory and with Zhang–Fernando–Darouach's genericity concern. It is not a counterexample to the PNAS graph criterion, which predicts non-observability there as well.
- **Part 4b tests what it says.** For `n = 3`, one sensor, one target, `s ≠ t` (which matches SI Assumption 2, `rank[C;F] = q + r`), and a target self-loop, it compares generic Eq. 3 with "target reaches sensor".
  - The edge orientation `j → i` when `A[i][j] ≠ 0` is correct.
  - `any(draws)` correctly decides generic truth, because success of Eq. 3 at one realization implies generic success. Three failures are taken as generic failure, which is only probable.
  - Scope: the PNAS text says the self-link is a *sufficient* condition for the no-dilation assumption. So 4b tests the criterion in the regime the authors guarantee, not the regime Zhang et al. dispute (SI Lemma 1's appeal to generic complete eigenvectors). Finding no discriminator at `n = 3` is weak evidence. The record's "Source dispute" sentence is appropriately cautious.
- **Shared encoding mistakes.** I found none. `pbh` stacks rows in the source's order, and part 3's matrices match the Lean and the source. Part 3 checks 21 rational `λ`. The Lean theorem covers every `λ`.

## Requested repairs (records only; no Lean errors found)

1. **PA-D07:** replace the composite "iff" with the sufficient direction plus `B3A06.Critic.view_filter_iff` as the exact criterion. Cite `exA_*` and `exB_*` as failed converses. Remove "necessity of lumpability" from the open opportunities, since it is now answered negatively.
2. **PA-D07 and the observability record:** scope `energy_record_insufficient` as "can fail". Note that B–R's exact energy ellipsoid is a sufficient record given the precomputed `Σ(t)` (`sublevel_determines`). Reword the obligation to "carry the residual constraint or show it recoverable from the retained set".
3. **Observability record:** attribute the per-step recursion to standard set-membership reasoning, not to B–R. B–R supply the set and the outer ellipsoid.
4. **State-through-interfaces record:** replace "`Amalg` or a named correlation" with the zigzag condition (`iface_converse_iff_zigzag`, `ell_converse_without_amalg`).
5. **Nonlinear note:** record that PRR Definition 3 must be read with `x₁ ∈ U` (`prr_local_vs_literal`), and that HK is applied on the connected `M = ℝ`.

## Bounded reasons for confidence

- **Kernel, history, Jordan/PBH and interface proofs.** These are short and use the actual N-r2 definitions, and I checked their statements against the printed source text. Remaining risk: the rank and continuous-time bridges are argued in prose, not proved.
- **Set-membership material.** Confidence covers exact sets under per-step constraints. It does not cover ellipsoidal approximations, noise laws, or Kalman optimality, none of which is formalized.
- **Structural search.** It is now exact for every reported discrepancy, but it covers only `n = 3` with single sensor and single target. It says nothing about the general Zhang–Fernando–Darouach dispute.
- **Source access.** Source text was read through fetched summaries limited to short quotations. Formulas and quantifiers were confirmed. The PRR Definition 3 wording rests on two independent fetches agreeing that `x₁ ∈ U` is absent there and present in Definition 1. The published PRR version could differ from arXiv v1 and should be checked before this point is stated as a published-version erratum.
