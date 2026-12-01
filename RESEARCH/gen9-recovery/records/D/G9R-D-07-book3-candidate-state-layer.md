---
id: G9R-D-07
title: 'Book III entry: a candidate-state family beside candidate bearers, entered non-circularly'
kind: later-book-intention
status: open
classification: later-book
books: [III]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["CURRENT.md:241-245", "commissions/Repeal_Checkpoints_Definitions01/basis/Gen9_Hypothesis_Intake.md:157-175", "commissions/2March07/authority/1M09_GOVERNOR_ASSESSMENT.md:3-10", "commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md:5", "work/1March09/STEWARD_ACCOUNT.md:119-131", "commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:113-167", "commissions/2March08/authority/OWNER_DIRECTION.md:73"]
recovery_records: [D-13, D-15, D-17, D-18, D-50, B-04, C-46, E-65]
n_evidence: [Cascade.Family.expand, Cascade.Family.expand_field, Cascade.Family.fst_image_expand, Cascade.Supply.conservative_iff, Cascade.Family.pair_field_strict, Cascade.Agreement.Separating.marginals_not_joint, Cascade.Assembly.rect_iff_product, Cascade.Assembly.irect_iff, Cascade.Family.Fitting.future_needs_contract]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: [G9R-D-08, G9R-D-09]
importance: high
---
## Historical observation (Gen 9)
Will's hypotheses of 2026-11-19, in order. Advisor glosses in the sources are not his and are omitted or marked.

L. "if a candidate bearer is a higraph of sets and edges, we might want to say that an account is effectively a high
graph of records and distinctions (as set and edge analogs) then, in the same way that we get routes from the
interaction between sets and edges, we may also get states as the higraphic interaction between records and
distinctions"; hence "state lifting that works like route lifting or a modification of it". And: "We would have
candidate bearers and candidate states… just as we don't always know the bearer when we make an observation, we
also don't know the state". Open: independent candidate sets or a joint relation; a record may support (A, wet)
and (B, dry) without the crossed pairings.

Obstruction (Steward, 1March09-C1, bounded scope): separate marginal qualifications can have equal marginals with
different joint coherence and different verdicts; marginal Entailed/Excluded transfers to the joint family only
with joint inhabitation; the uniform identity holds exactly for rectangular coherence. A drafted analogy between
rectangularity and route fibre-connectedness was withdrawn. Will: "I accept. the rejection of the idea and the
reaffirmation of accounts records and distinctions… that shift means that we will be introducing some new
definitions in book three in order to try this high graph out".

N. Members ("Degrees of freedom, like activation"), entry conditions ("Groupings admitted by candidate bearers"),
order ("One-dimensional and one-way"). "That's closer but still wrong". Placement: these belong in Book III because
they "introduce the concept of additional degrees of freedom, which… introduces a new variable fact, which is not
dependent on anything in book one or book two".

P. "future physical response cannot be the entry point into state because response is a kind of state, so we would
have a circular definition. additionally we build logical structures that we can use in the future, but we can't
build a logical structure based on a future use because that would be circular. We are still dealing with sets of
candidate bearers and some other new set that will become something like state".

Q (pending intake, never placed in the queue). Harel statecharts as prior art, only after the candidate layer is
independently built; do not let transitions define state.

Last sequence instruction: "Do not begin Book III state construction as a substitute for answering this Book II
question" (adjacency and connection).

## Present assessment against Version N (2026-12-01)
The obstruction is established in N independently: `marginals_not_joint`, `pair_field_strict`, and the exact
criterion `rect_iff_product` (interface-indexed: `irect_iff`). N does not contain a state layer; Book I §16.3: "No
theory of state and change".

My reading, not Will's: formulation P is an N expansion. With Γ a family of Book I–II situations and I(m) a set of
candidate states at m, the new family is `expand Γ I`. N then decides two of his questions. Bearer and state
candidates are independent exactly when the expanded family is a rectangle. The new layer leaves every Book I–II
answer unchanged exactly when every situation has a candidate state (`expand_field`; converse through
`fst_image_expand` and `conservative_iff`). This respects P: nothing about future response is used. It also fits N:
"a new variable fact, which is not dependent on anything in book one or book two" is added vocabulary.

Constraint P excludes behavioural definitions as the entry. The lead's `RepeatedChanges.lean` (the kernel of all
future readings is the coarsest view stable under commands) is such a definition if used as one. It remains
legitimate as a test: a proposed state family is adequate for a question iff its view refines that kernel.

N's `next : M → Set M` is supply, not a definition of state, and `future_needs_contract` shows it cannot be read off
the present family; that agrees with P.

Statecharts are absent from N's prior art; N uses Harel's higraphs only.

## Residual question and next discriminator
(1) What are the members of I(m)? N gives the frame, not the content; Will's "still wrong" verdict on N stands.
(2) Lean target over N: for `expand Γ I`, old questions keep their fields iff ∀ m ∈ Γ, (I m).Nonempty, and the
expanded family is `Cascade.Assembly.Rect` iff I is constant on Γ (for Γ nonempty). (3) Whether four-valued
inference survives: in N the trichotomy of the field is inherited by any family, so it survives automatically; what
may not survive is determination of old answers after a *constraint* on the expanded family, which Book I §4.4
says "may legitimately change old answers". (4) Statecharts after (1).
