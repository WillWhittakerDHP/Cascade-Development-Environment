---
id: G9R-A-15
title: Horn-statable premises versus premises that need a model class: exhaustiveness, bivalence, closed world
kind: recovered-result
status: partially-resolved
classification: established-in-N
books: [I]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["series/MathTest/MathTest08/lean/MT08_Scott.lean:1080-1183", "series/MathTest/MathTest08/workers/A/ACCOUNT_A.md:64-84,164-198", "series/MathTest/MathTest08/review/REVIEW_PHASE1.md:19-41", "series/MathTest/MathTest08/STEWARD_ACCOUNT.md:16-19"]
recovery_records: [H03, J03]
n_evidence: [Cascade.Language.Clause.Horn, Cascade.Language.Clause.meet_mem, Cascade.Language.Clause.horn_forall_iff, Cascade.Language.Clause.dualHorn_exists_iff, Cascade.Language.no_necessity_decider, Cascade.Language.no_possibility_decider, Cascade.Language.Examples.Implication.Invisible.mixed_sees, Cascade.Examples.Listed.disjunction_certain_no_witness, Cascade.Support.recorded_iff_support]
recovery_lean: []
depends_on: [G9R-A-14]
importance: high
---
## Historical observation (Gen 9)
Steward worker with reviewer (MathTest08). `Stated α` = finite Horn rules `Y ⊢ a` plus finite nogoods; its free class is all Boolean valuations satisfying them. `statedSys_eq_induced`: forward chaining with "no nogood inside the closure" equals the system induced by the free class. Free classes are closed under pointwise AND, and any set of valuations not closed under AND is the model class of no `Stated`: so "a or b", "exactly one of a, b" and closed-world premises are not statable. `canonical_disj`: a finite disjunction of tokens is entailed iff one disjunct already is. `roster_obstruction`: classes "exactly one of two sources" and "one of two, or neither" induce the same system, yet "one of the two" is entailed over the first and mixed over the second: exhaustiveness of an explanation family is not recorded in `Con` and `⊢`. `case_split_gap`: a conclusion common to exhaustive alternatives is entailed over the class and not derivable from per-alternative rules. With complement tokens (reviewer) the exhaustive family becomes a Horn rule and the complement of the remaining alternative is *excluded* roster-free; what is then missing for *entailed* is bivalence of one token pair, which no `Stated` expresses.
Proposed use: label every conclusion that rests on a stipulated explanation family.

## Present assessment against Version N (2026-12-01)
N has the same mathematics in a more general form and reached it independently. A clause is Horn along an orientation when at most one literal rises; families of Horn clauses inside an interval contain their meet, and necessity is decided there (`Clause.Horn`, `meet_mem`, `horn_forall_iff`); dually for possibility (`dualHorn_exists_iff`). The converse side is sharper in N than in Gen 9: when a disjunction of two oriented formulas holds throughout and neither disjunct does, *no* interpretation decides necessity for oriented formulas (`no_necessity_decider`); dually `no_possibility_decider`. Book I §12.3's table has "exactly one: no / no". The roster obstruction is N's remark that a correlation which forces no tuple and excludes none is invisible to the class although the family is smaller (`Examples.Implication.Invisible.mixed_sees`), and `Examples.Listed.disjunction_certain_no_witness`.
Differences: Gen 9 works with propositional tokens and the abstract pair `(Con, ⊢)`; N with ground tuples of a signature, intervals and a polarity. Gen 9's complement-token step (exhaustiveness becomes Horn, bivalence is what remains) has no N statement. N has no characterization "a family is Horn-definable iff meet-closed" either (Gen 9 proved only one direction too).
Significance increased: Gen 9's proposed *use* is now cheap. N's scope report (`Cascade.askScoped`, supports, `Support.recorded_iff_support`) already says whether an answer rests on added supply; a premise's class (Horn along the question's orientation, or not) says in addition whether the cheap extremal route sees it.

## Residual question and next discriminator
1. Lean target over N: complement-token lemma. In an interval family with symbols `R`, `R̄` and the nogood `¬(R(a) ∧ R̄(a))`, the constraint "R(a) ∨ S(b)" is equivalent on the sub-family where `R̄`, `S̄` are bivalent complements to the Horn rule `R̄(a) ∧ S̄(b) → ⊥`; without bivalence only the exclusion half survives. This is the reviewer's finding in N's vocabulary.
2. A diagnostic, not new mathematics: tag each constraint of an input with `Clause.Horn pol` for the question's orientation, and report exhaustiveness and bivalence premises as family-level supply. Whether this belongs in the scope report is an Owner/Governor choice.
3. Graded support is absent from both (N §16.3).
