---
id: G9R-A-14
title: Scott information systems as a token-level presentation of the status calculus; the undecided adoption
kind: amendment-proposal
status: open
classification: conservative-extension
books: [I]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["series/MathTest/MathTest08/lean/MT08_Scott.lean:48-79,384-435", "series/MathTest/MathTest08/workers/A/ACCOUNT_A.md:31-62", "series/MathTest/MathTest08/STEWARD_ACCOUNT.md:11-15,28-45,102-120,164-171", "series/MathTest/MathTest08/review/REVIEW_PHASE3.md:20-39"]
recovery_records: [H02, H10, H11, J03]
n_evidence: [Cascade.Answer.Field.trichotomy, Cascade.Language.Rule.least_mem, Cascade.Language.Rule.guard_iff_nonempty, Cascade.Language.Rule.forall_iff, Cascade.Support.conflict_excludes_everything]
recovery_lean: []
depends_on: [G9R-A-15]
importance: medium
---
## Historical observation (Gen 9)
Steward worker (MathTest08), axioms after Zhang–Shen 2006 Def. 4.2 / Zhang 2002 (Scott 1982 itself was not reached and is flagged as able to reverse the reading). `InfoSys α`: `Con` on finite token sets, `Ent : Finset α → α → Prop`, with transitivity guarded by `Con X`; the literal unguarded axiom would force every set consistent once `∅ ⊢ c` (`literal_trans_forces_con`). For a model class `sat`: inconsistent ⇔ `¬Con X`; entailed ⇔ `X ⊢ a`; excluded ⇔ `Con X ∧ ¬Con (X ∪ {a})`; mixed ⇔ `Con (X ∪ {a}) ∧ ¬(X ⊢ a)`: "exclusion is a Con fact; no token is entailed by it". The induced structure is an information system iff the class is nonempty and every token holds somewhere. `canonical_roundtrip` (system → states → induced system is the identity) and `token_status_transfer` (all four statuses of token questions agree between a class and the states of its induced system).
Outcome (Steward with reviewer): at the tested scope "no ground for replacing Book I's starting point"; the token start is equivalent to the family account on Horn content with a strictly smaller premise language. Proposed, and reserved to the Owner, never decided: adopt token observations, the stated system and the translation theorems as a presentation and premise diagnostic. Reviewer: the family side derives conclusions and thereby commits to more; the token side states consequences as rules and in two families hid a premise the family encoding exposed. Would reverse: a family where the native encoding forces an unjustified premise the tokens avoid; a later book where Horn-presentable content lets an earlier result be used under weaker premises; Scott 1982 differing from Zhang. Graded support is represented by neither side.

## Present assessment against Version N (2026-12-01)
N is family-first and does not mention Scott (`BOOK/PRIOR_ART.md` has no entry; directory search for "Scott" and "InfoSys" returns nothing). N's adoption is consistent with the MathTest08 outcome, so the foundational question is settled in practice in the direction Gen 9 found. The presentation proposal was never adjudicated and is not superseded by anything in N.
N has the Horn-side machinery in its own form: forward-chaining closure as least member, non-emptiness by a guard, necessity decided at the closure (`Cascade.Language.Rule.least_mem`, `guard_iff_nonempty`, `forall_iff`). In N's terms `Con` is the guard and `⊢` is membership in the closure. What N lacks is the abstract object: a structure `(Con, ⊢)` on tokens with a round-trip theorem. That would be new vocabulary changing no N answer.
Value now: modest. The translation's main use, classifying a premise as Horn-statable or needing the family, is G9R-A-15 and can be done with N's `Clause.Horn`. The round trip itself is prior art being re-proved.

## Residual question and next discriminator
Owner decision still open (his, by the MathTest08 return): adopt a token presentation as a diagnostic layer, or not. Present assessment: not needed for Books I–II; revisit if a later book's content is Horn-presentable (the reversal condition the Steward named).
If pursued: port `MT08_Scott.lean` §§1–4 onto `Cascade.Answer.Field` (it imports only the inherited Cascade for the four statuses); read Scott 1982 first, as Gen 9 did not.
Preserve the one technical finding regardless: the unguarded transitivity axiom is inconsistent with nontrivial `Con`.
