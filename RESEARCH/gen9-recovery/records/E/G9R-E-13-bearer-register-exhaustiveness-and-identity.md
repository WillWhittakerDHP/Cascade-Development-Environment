---
id: G9R-E-13
title: Bearer-register exhaustiveness and cross-account bearer identity (B2-R21)
kind: open-question
status: partially-resolved
classification: possible-deficiency-in-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-18
gen9_sources: ["coverage/BOOK_II_MATRIX.md:298-313,450", "work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:93-102", "coverage/BOOK_I_MATRIX.md:200-207,338-342"]
recovery_records: [E-24, E-05, E-48]
n_evidence: [Cascade.Reference.AdmissibleA.dom, Cascade.Reference.admissibleA_addCandidate, Organization.CellGen.Spec.cellScope, Organization.CellGen.Spec.listing_invariant, Organization.CellGen.Spec.unlisted_holds_nowhere, Cascade.unreferred_invisible, Cascade.uncandidate_unreferred, Cascade.Standin.Abstraction.presence_view_loses_count, Cascade.ConstituencyCorrespondence, Cascade.semanticAnswer_constituency, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Organization.Correspondence.transR]
recovery_lean: []
depends_on: [G9R-E-04]
importance: high
---
## Historical observation (Gen 9)
Reviewer B-2. Organization frames used one finite bearer type `B` for all accounts. (i) "Every account" verdicts therefore mean "every account over this bearer register" (Book I had `Register.covered_iff_of_exhaustive`, `listed_not_adequate`); no audit established that each Book II exclusion or entailment exposes its exhaustiveness premise. (ii) One shared `B` presupposes bearer identity across accounts; across a correspondence identity needs an explicit, possibly partial, bearer map (`SubjAgree`, `memW m₃ = none`), which the account relation does not supply. (iii) The reviewer disputed the crosswalk's claim that `Register` "does not apply" to Book II; never decided. The Owner's later "candidate bearer" correction (a type variable or finite name is a formal index, not an identified bearer) is the same issue as policy. Proposed desk audit never run.

## Present assessment against Version N (2026-12-01)
(i) **Exposed, in three places, not uniformly.** Candidate lists are closed and adding a candidate only widens (`Cascade.Reference.AdmissibleA.dom`, `admissibleA_addCandidate`). For organizations generated from a classification, the listing marker says whether a negative speaks of the classification or only of the listing (`Organization.CellGen.Spec.cellScope`, `listing_invariant`, `unlisted_holds_nowhere`) — this is Gen 9's register-relative versus world-relative distinction, executed. But: the marker exists only for generated classifications ("an input whose organization is not generated … receives the plain reply"), and Book I §16.3 states that "candidate-list closure, the supplied structure and the laws are part of the model [the scope report] analyses, not premises it removes"; a closure to be analysed must be rewritten as a constraint by the user. So for hand-built organizations and for candidate lists, an N reply does **not** carry its exhaustiveness premise.
(ii) **Stipulated.** N says "Nothing identifies bearers across interpretations: two interpretations may use one token for different things" (Book I §3.1) and proves co-reference can be certain with the bearer open. Yet every N theorem relating two organizations keeps bearer tokens fixed: `Cascade.ConstituencyCorrespondence O O' g bs` maps blobs by `g` and requires the *same* bearers `bs` to be constituents before and after; `semanticAnswer_constituency` inherits that. There is no bearer map, total or partial, in Book II §6.1–6.3. `Organization.Correspondence.transR` does relate two carriers, but for relations on elements, not for inputs with descriptions and reports. Replacement is handled by description (§6.3), not by a bearer correspondence.
(iii) is moot in N (no `Register` module); the substance is (i).
`GENERATED/reserved.md` already lists "how many distinct bearers" and "questions about bearers no description refers to" as open (`presence_view_loses_count`, `Cascade.unreferred_invisible`).

## Residual question and next discriminator
Proposal for Owner adjudication (possible deficiency, two parts): (1) the exhaustiveness premise of a negative answer is surfaced only for generated classifications; a uniform marker would report, for any polar reply, whether widening some candidate list by a fresh bearer can change it. Lean target: for an input `I` and question `q`, define "closure-sensitive" := ∃ d, the verdict over `I.addCandidate d (some b_fresh)` differs; prove it is invariant in the choice of fresh `b` (by `unreferred_invisibleA`-style locality) and decidable by one extra run. (2) A redescription theorem with a partial bearer map `β : bearer ⇀ bearer'`: constituency correspondence along `(g, β)` on the domain of `β`, with the statement of what a question about a bearer outside `dom β` receives (expected: inapplicable, not no — N's polar semantics already has the value). Gen 9's `memW m₃ = none` control is the test case.
