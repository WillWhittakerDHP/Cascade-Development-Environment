---
id: G9R-A-02
title: Forced and possible pairs of a coarse record; lower witness; constrained families
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:311-341", "commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean:247-291", "commissions/MathTest05/reissue/basis/books/VERIFICATION.md:68-69", "series/MathTest/MathTest09/STEWARD_ACCOUNT.md:32-33"]
recovery_records: [A12, I08, J03]
n_evidence: [Form.Pres.isPoint, Form.Pres.Completes, Form.Pres.possYes_iff, Form.Pres.possNo_iff, Cascade.Language.Completions.sandwich, Cascade.Language.Clause.meet_mem, Cascade.Language.Clause.horn_forall_iff, Cascade.Language.Clause.dualHorn_exists_iff, Cascade.Language.no_possibility_decider, Cascade.Family.twoSearch_exact_iff]
recovery_lean: []
depends_on: [G9R-A-06]
importance: high
---
## Historical observation (Gen 9)
Second-draft Book II 8.2–8.4 (Steward). `r : X → Y`, `T ⊆ Y × Y` realizable, `𝓕(r,T) = {R : r(R) = T}`.
(a) `(y,y′) ∈ r(R*) ⇒ y T* y′`. (b) `R_max = {(x,x′) : r x T r x′} ∈ 𝓕`, `r(R_max*) = T*` on occupied labels. (c) a T-walk is *forced* if every internal label has a one-point fibre; a forced walk gives `(y,y′) ∈ r(R*)` for every `R ∈ 𝓕`. (a)–(c) in Lean.
Paper + exhaustive finite check only: (d) lower witness `R_min = {(dep_y, arr_y′) : y T y′}` with `arr_y ≠ dep_y` in every fibre of ≥ 2 points; (e) status of `(y,y′) ∈ r(R*)` over `𝓕`: entailed iff `y = y′` occupied or a forced walk, excluded iff `y` unoccupied or `¬ y T* y′`, mixed otherwise; (8.3b) the coarse record determines coarse reach over all step relations iff `r` is injective or ≤ 2 labels are occupied; (8.4) a route can fail to lift while its end pair is forced: fibres `{0},{1,2},{3},{4}`, `T = {0→1, 1→3, 0→2, 2→3}`.
Stated limit: under constraints on the fine relation (symmetric, acyclic, bounded degree, respecting parts) `R_max`, `R_min` may leave the family and "the attainment statements need a fresh argument for each constraint". MathTest09 added that 8.2 was never exercised on a walk with two internal labels (I08).

## Present assessment against Version N (2026-12-01)
N's partial presentations give the same trichotomy in a different setting. A completion has its own leaves; a declared point owns at most the one leaf that is itself (`Form.Pres.Completes.own` with `Form.Pres.isPoint`), an open holder any number. With `known = possible = T` between holders, the top completion (one leaf per holder, every licensed connection) is the analogue of `R_max` and the bottom (core leaves plus separate attachment leaves per known connection) the analogue of `R_min`: `Form.Pres.possYes_iff`, `Form.Pres.possNo_iff`, `Cascade.Language.Completions.sandwich`. So (d) and (e) are obtainable by transport for walks of any number of internal labels, which also discharges I08. Differences to keep visible: N's holders have unbounded anonymous leaves, Gen 9 has a fixed map `r` on a fixed `X` (a fibre of exactly two points and an open holder give the same statuses, a fibre of exactly one is a point; fixed finite fibre sizes ≥ 2 are not expressible in N); N's route question is "1…ℓ connections", so the reflexive case `y = y′` differs; N needs `struct` and `resolved`.
On constrained families N has the general answer Gen 9 lacked: Horn constraints along an orientation keep the least member and decide necessity there, dual-Horn keep the greatest and decide possibility, and the other half provably has no decider (`Clause.meet_mem`, `horn_forall_iff`, `dualHorn_exists_iff`, `no_possibility_decider`). Symmetry is Horn; acyclicity and bounded out-degree are negative clauses, hence Horn: under them the lower witness (entailment side) survives and the upper one need not. That matches and explains Gen 9's remark that only the bound (a) and forcing (c) survive restriction. N's Horn theorems are for interval families over a fixed carrier, not for presentations.
Not in N: (8.3b), and (8.4) as a statement about a *named* route versus its end pair.

## Residual question and next discriminator
1. Lean target (transport): for `P : Form.Pres` whose holders are the labels, with `known = possible = T`, show `P.Ans P.bot [y] [y′] ℓ` iff a T-walk of length ≤ ℓ exists all of whose internal labels satisfy `P.isPoint`. This is Gen 9's (e) in N's vocabulary.
2. Constrained presentations: does the sandwich survive a Horn constraint on completions (e.g. symmetric connections)? Conjecture: lower half yes with bottom replaced by its closure, upper half unchanged for symmetric licensing.
3. (8.3b) as a statement of N's `Cascade.Observation.Resolves` over all step relations: resolve iff `r` injective or at most two occupied labels. Unformalized in both generations.
