---
id: G9R-C-01
title: A premise that is extensionally the query — the recurring Gen 9 failure and N's "restating observation"
kind: limitation
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-18
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/II/Organization.lean:123-128,214-252", "commissions/2March02/GOVERNOR_RULING.md:14,24", "work/2March05/lean_candidate/CascadeGen9/Books/II/Relations.lean:658-739", "work/2March04/review/STAGE2_REVIEW.md:26-58,108-133", "work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean:69-83", "work/2March02/STEWARD_ACCOUNT.md:79-133"]
recovery_records: [C-03, C-08, C-10, C-21, C-39]
n_evidence: [Cascade.Observation.Resolves, Cascade.Observation.Restates, Cascade.Observation.restates_iff_coarsest, Cascade.Observation.restatesB_iff, Cascade.Observation.resolves_iff_factor, Cascade.Abstraction.nonidentifiable]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Reviewers in the 2March line found the same defect five times, in five different constructions.

1. `settles_one_leaves_open` (2March01): `Warrants F q a b := ∀ s, F s → q s → rel s a b`. Taking `q := Rel a b`
   satisfies `Warrants` trivially; the first reviewed version had the record equal to the relation's own field
   (findings M1, M2). The Governor accepted it only as a conditional on an externally warranted reading law.
2. Pattern controls (2March02, reviewer A, blocking): in the first draft the law was extensionally equal to the query on
   the control family. The repair is `pattern_not_query` (the family matching the pattern differs from the family
   qualified by the query).
3. `GenuineWitness G π π' ψ r₁ r₂` (2March02): with `π' = π` every disagreeing pair is a "genuine witness"
   (`genuineWitness_self`); the declared finer description must be argued separately. A first use was vacuous for
   exactly this reason.
4. Case models (2March04, B1/B2/R4/R5): a record `A → B` read as its converse; an "envelope closed" premise equal to the
   negated route query; two rivals encoded identically so that the discriminating question could not be asked; a link
   false in every account so that "excluded" held by construction.
5. `gated_trivial` (2March08, reviewer M3): for any `J ⊇ lww`, `Gated J lww lww` — a feature gate is always satisfiable
   by taking the feature to be the link itself.

Gen 9 handled each instance locally. It never stated the common condition.

## Present assessment against Version N (2026-12-01)
N states the common condition as mathematics. `Cascade.Observation.Restates Γ obs q` says outcome and answer determine
each other on the family; `Cascade.Observation.restates_iff_coarsest` proves that a restating observation is exactly a
coarsest resolving observation; `Cascade.Observation.restatesB_iff` decides it over a listed family. Book I §6.3 draws the
consequence the Gen 9 reviewers drew by hand: a criterion that counts how many answers each outcome leaves cannot tell an
informative observation from one that restates the question.

Each Gen 9 instance is the statement "the supplied premise restates the query on the control family":
(1) `q := Rel a b`; (2) law = query; (5) feature = link. Instance (3) is the degenerate case of N's
`Cascade.Abstraction.nonidentifiable` in which the "finer" observation is the same observation. Instance (4c), two rivals
encoded identically, is the opposite failure: the family cannot realise two answers at all.

What differs: N's notion is about an observation `obs : M → O` and a question on one family. The Gen 9 instances also
involve laws (constraints that remove situations) and readings. A law that removes exactly the situations answering
"no" is not an observation in N's sense, and N has no named check for it.

## Residual question and next discriminator
State and prove the constraint form over N's definitions: for a family `Γ`, constraint `L` and question `q`,
"`L` restates `q` on `Γ`" iff `Cascade.Family.restrict Γ L` is exactly one answer class of `q` in `Γ`. Then the audit
rule Gen 9 wanted is checkable: a determined answer whose scope report (`Cascade.askScoped`) rests on a single added
premise that restates the question on the family without that premise has no inferential content. Suggested Lean target:
`restrict Γ L = {m ∈ Γ | q m = a} → Field.Determined (restrict Γ L) q a ∨ restrict Γ L = ∅`, together with the listed
decision procedure built from `Cascade.Observation.restatesB`. Whether N's worked cases (`BOOK/CASES.md`) pass this check
has not been examined here.
