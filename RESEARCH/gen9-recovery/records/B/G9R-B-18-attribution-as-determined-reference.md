---
id: G9R-B-18
title: Attribution theorems of Gen 9 Book I as corollaries of N's reference layer; what each premise became
kind: recovered-result
status: resolved-in-N
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-18
gen9_sources: ["work/1March01/STEWARD_ACCOUNT.md:5-44,57-58", "work/1March04/lean_candidate/CascadeGen9/Books/I/Attribution.lean:129-131", "work/1March04/deliverables/BOOK_I_CANDIDATE.md:47-53,63-92", "commissions/1March06/basis/BOOK_I_BOUNDARY_FOR_2March.md:25", "commissions/1March04/BOOK_I_INVENTORY.md:19,23"]
recovery_records: [B-08, B-11, B-12, B-13, B-14, B-15]
n_evidence: [Cascade.fsem_rename, Cascade.Answer.Field.determined_iff, Cascade.Answer.Field.trichotomy, Cascade.World, Cascade.Reference.AdmissibleA, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Reference.admissibleA_addCandidate, Cascade.Listed.partial_name_conservative, Cascade.Listed.empty_expansion_not_conservative, Cascade.Family.pair_field_strict, Cascade.Agreement.Separating.marginals_not_joint, Cascade.Observation.restates_iff_coarsest, Cascade.Listed.oneSided_not_verdict]
recovery_lean: []
depends_on: [G9R-B-05, G9R-B-06]
importance: low
---
## Historical observation (Gen 9)
The core of Gen 9's Book I (1March01–05). With a partial `subject : Occ → Option Cand` per possibility: `AttributedOn F o b := Entailed F (subject o = some b)` and `attributedOn_iff : AttributedOn F o b ↔ (∃ ω, F ω) ∧ Covered F o ∧ ∀ b', Possible F o b' → b' = b`, each premise shown necessary by a countermodel; consuming an attribution needs a law at the point of use; restricting by the attribution itself only restates it. Candidate sets: under coverage `AttributedOn F o b ↔ Cands F o = {b}`; marginals are not adequate for sameness, joint candidate sets are. Reference: a position index silently changes denotation across registers of equal length (`silent_substitution`), name resolution survives under admission; three levels — proposed name / resolved register referent / warranted physical referent (the last needs a correspondence premise never derived). A total subject assignment empties the family on one unattributable reading. Verdict labels are not compositional (`(fst, snd)` versus `(fst, ¬fst)` on `Bool × Bool`); a fifth state "unopened". No hierarchy premise was ever used: "Every Book I inference needs only families of accounts with per-account relations."

## Present assessment against Version N (2026-12-01)
All of this is present in N in N's own terms; none of it needs to be imported.
* `attributedOn_iff` is `Field.determined_iff` for the question "what does *d* denote?": nonempty family, and one value — where "covered" is the value not being *nothing*.
* Total versus partial subject: `empty_expansion_not_conservative` versus `partial_name_conservative`.
* Labels not compositional; marginals inadequate for sameness: `pair_field_strict`, `marginals_not_joint`.
* Inconsistent versus unopened: empty field versus refusal (Book I §2.3); `oneSided_not_verdict`.
* Circular restriction: a restating observation.
* No hierarchy premise: N's atom supplier is "any four relations … with no law relating them" (Book I §3.3).
* Name versus position: N has only descriptions (names) with candidate lists; there is no positional register to transport, so `silent_substitution` cannot be stated — and N records the underlying hazard in prose: "Nothing identifies bearers across interpretations: two interpretations may use one token for different things."
Differences that matter: Gen 9's third level (warranted physical referent via a correspondence premise) has no N object; N says candidate lists and their truth are supply (§16.2). I regard that as the same boundary stated once instead of as a premise slot.

## Residual question and next discriminator
Renumbering of bearer tokens. N has the invariance half: `Cascade.fsem_rename` — an injective renaming of bearers preserves the meaning of every formula of the *anonymous* fragment (formulas with no structural atom), interpretation by interpretation. Two things remain unstated as far as I found: (i) the family-level corollary for an edited input (apply the renaming to candidate lists and reports; every answer of an anonymous question is kept), and its extension to structural atoms when the supplier is renamed too; (ii) the countermodel that is the N form of Gen 9's `silent_substitution`: an edit that renumbers candidates but not the supplier's keys (or the reverse) keeps the input well formed and changes an answer. Both are small and would sit beside `Cascade.Reference.unreferred_invisibleA`.
