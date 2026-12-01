---
id: G9R-A-01
title: Port-summary factorization of reach across an assembly of blocks
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:169-179", "commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean:358-375", "commissions/MathTest07/basis/returns/MathTest06/STEWARD_ACCOUNT.md:235", "commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:15"]
recovery_records: [A10, F06, J03]
n_evidence: [Cascade.Excursion.Sealed, Cascade.Excursion.steps_iff_summary, Cascade.Excursion.route_iff_summary, Cascade.Excursion.route_congr_summary, Cascade.Excursion.Detour.route_differs, Form.glue_exact, Form.reuse_of_summary]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/PortSummary.lean (not yet placed under RESEARCH/gen9-recovery/lean; this agent may not write there)"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Second-draft Book II (Steward, Fable return) stated: blocks `B_i`, local relations `R_i ⊆ B_i × B_i`, `R = ⋃ R_i`; a bearer is *shared* if it lies in two distinct blocks.
(6.2, stitching, Lean in `SecondDraftFull`) `x R* y` iff `x = y` or there are parts `i_1..i_m` and `x = p_0, …, p_m = y` with `p_{j-1} R_{i_j}* p_j` and every intermediate `p_j` shared.
(6.3, port summary, paper + 30,000 random assemblies only) with `σ_i = R_i*` restricted to shared bearers of `B_i` and `Σ = ⋃ σ_i`: `x R* y` iff `x = y`, or `x R_i* y` for some `i`, or there are shared `p ∈ B_i`, `q ∈ B_j` with `x R_i* p`, `p Σ* q`, `q R_j* y`. Membership alone does not supply `σ_i`.
The MathTest06 Steward and the Governor's MathTest06 assessment both recorded "a general Lean port-summary factorization" as outstanding. The final rebuilt Gen 9 tree (`(Gen 9 final Lean tree, see evidence/GEN9_FINAL_TREE.md)`) contains no such theorem (searched).

## Present assessment against Version N (2026-12-01)
N proves the two-sided, length-aware form: for a *sealed* split into inside / interface / rest, a walk of exactly `k` steps exists iff one exists through in-steps and whole excursions (`Cascade.Excursion.steps_iff_summary`, `route_iff_summary`), two step relations with the same in-steps and excursions answer every bounded route question alike (`route_congr_summary`), and the interface alone does not suffice (`Detour.route_differs`). For listed edge sets the same is `Form.glue_exact` / `Form.reuse_of_summary`. Differences from Gen 9 6.3: N has two pieces, not an indexed family of blocks; N keeps walk lengths (Gen 9 does not); N's summary is taken on the outside only and needs sealing; Gen 9's needs only `R_i ⊆ B_i × B_i` and defines ports as bearers in two blocks.
The n-block statement is not a declaration of N. It was proved in this recovery, Mathlib only, kernel-checked under the pinned toolchain on the third run (two earlier runs failed on a `ReflTransGen.mono` signature and on set-membership `simp` goals; both were proof-engineering failures, not mathematical ones): `Gen9Recovery.PortSummary.reach_iff_factored` (no axioms), `reach_congr` (same blocks, same local reach per block gives same reach; propext, Quot.sound) and `membership_not_summary` (same blocks, different reach). The file does not import N and does not use N's `Excursion` definitions.

## Residual question and next discriminator
1. Length-aware n-block form: state it with N's `Cascade.Excursion.Steps`/`Exc` (summary entries carry lengths) and derive the n-block theorem by iterating `steps_iff_summary` over a sealed nested split, or prove directly. Target: for blocks with `R_i ⊆ B_i × B_i`, `Steps (Glob R) k x y ↔` a weighted walk through end-block local walks and length-labelled port pairs.
2. `reach_congr` reads every block's local reach; the sharper statement (only the two end blocks' local relations plus all port summaries) is immediate from `reach_iff_factored` but not stated.
3. Family version: N's `Cascade.Excursion.Correlated.union_not_exact` shows per-block summaries of a *family* cannot be combined independently; the n-block analogue of `possible_iff_top` / `absent_iff_bot` is unstated.
4. Placement: move the file to `RESEARCH/gen9-recovery/lean/Gen9Recovery/` if the lead wants it there.
