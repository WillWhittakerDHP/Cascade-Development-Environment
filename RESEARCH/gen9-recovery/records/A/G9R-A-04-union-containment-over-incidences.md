---
id: G9R-A-04
title: Status of a containment of unions over all incidences with a given containment order
kind: conjecture
status: open
classification: needs-new-construction
books: [II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:72-84", "commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean:347", "commissions/MathTest05/reissue/basis/books/VERIFICATION.md:65", "commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:209"]
recovery_records: [A08, A11, J03]
n_evidence: [Organization.Incidence.ShareM, Organization.Incidence.polarity_gc, Organization.Incidence.cl_eq_sInter, Organization.Lift.tc_of_tc_lift, Organization.Lift.Connected, Organization.Language.extensional_iff_not_sat]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
(A08, second-draft Book II 2.7.) Fix a preorder `≤` on labels `G`; `𝓜(≤)` = all incidences `M ⊆ X × G` (any `X`) whose containment preorder (`ext g ⊆ ext h`) is exactly `≤`. For `D, D′ ⊆ G` and `ext(D) = ⋃_{g∈D} ext g`:
(a) `ext(D) ⊆ ext(D′)` holds in every member iff every `g ∈ D` lies below some `g′ ∈ D′`;
(b) it holds in some member iff every `g ∈ D` lies below every common upper bound of `D′`;
(c) excluded iff (b) fails, mixed iff (b) and not (a). Smallest mixed case: three pairwise incomparable labels, `D = {g}`, `D′ = {a, b}`.
Only the sufficient half of (a) is in Lean (`union_subset_of_hoare`); the rest is paper plus an exhaustive check of all preorders on ≤ 4 labels (92,800 instances).
(A11, 6.8(f).) If every bearer has a label, the closed lift of steps to labels is complete (contains "some member of g reaches some member of h") iff any two labels sharing a member are joined by lifted steps; with unlabelled bearers "no criterion is offered".

## Present assessment against Version N (2026-12-01)
N has the incidence layer (`Organization.Incidence`: overlap, closure, the polarity Galois connection `polarity_gc`, `cl_eq_sInter`) and treats incidences as interpretations of a signature, but it has no family "all incidences realizing a given containment order" and no theorem on what that order settles about unions. The question is universal (`∀x`), not positive existential, so N's extremal decision does not apply; `Organization.Language.extensional_iff_not_sat` shows N already notes that such questions see what homomorphisms do not preserve. For A11, N proves the soundness direction under internal connectivity (`Organization.Lift.tc_of_tc_lift` with `Organization.Lift.Connected`) and has no completeness criterion for lifts, total or partial.
Both statements are new vocabulary over N that changes no N answer. Their interest is increased by N: they say exactly what a declared hierarchy (Book II §2 constituency order) does and does not settle about assemblies of parts, which N's §2.4 lists only negatively.

## Residual question and next discriminator
Lean target A08: over `Organization.Incidence`, define `Realizes M le := ∀ g h, (fib M g ⊆ fib M h) ↔ le g h` and prove (a) and (b) as `∀`/`∃` statements over `{M // Realizes M le}` with the carrier quantified; the witness for (a ⇒) is `X = G`, `x M g ↔ x ≤ g`; for (b ⇐) one bearer per non-relation `a ≰ b` with label set `↑a` or `↑a ∪ ↑g′`. Check first whether the family must range over carriers in one universe.
A11 residual: completeness criterion for the closed lift when some bearers carry no label (a chain may pass through an unlabelled bearer). No candidate criterion is known.
