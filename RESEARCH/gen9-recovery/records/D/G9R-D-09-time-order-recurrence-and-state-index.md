---
id: G9R-D-09
title: 'State as organization at different times; ordered observations; recurrence; a state index on link records'
kind: conjecture
status: open
classification: later-book
books: [III]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["CURRENT.md:242", "CURRENT.md:244", "work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean:161-170", "work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean:92-100", "work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean:1034-1041", "work/2March09/STEWARD_ACCOUNT.md:182-227", "commissions/MathTest05/reissue/basis/books/BOOK_I_Records.md:64"]
recovery_records: [D-14, D-16, D-20, C-46, E-65]
n_evidence: [Cascade.Answer.Field, Cascade.Family.Fitting.future_field, Cascade.Family.Fitting.present_preserved, Cascade.Supply.act_trichotomy, Cascade.ConstituencyCorrespondence]
recovery_lean: []
depends_on: [G9R-D-07]
importance: high
---
## Historical observation (Gen 9)
Will (intake M): "the question about state is a question about the organization at different times." Organization
is elaborate and direction-neutral; time is linear. State "may be built from sets rather than edges of a higraph, or
may need a restriction/qualification making changes linear". Is cyclicity significant for A→B→A or A→B→C→A?
Advisor distinctions (not Will's): if A names the same full state the state-transition graph has a directed cycle
while the time-indexed sequence does not; if A is only an observational class the full states may differ; a single
return does not license a stationary transition rule.

Will (intake O): "re-description is is an ordering of observations that can allow different distinctions to
appear… you look at it at one point in time and two wholes are adjacent given on a given distinction, and you look
at it at another point in time and those same wholes are connected on that distinction". Questions: what warrants
that the wholes and the distinction are the same across times; changed relational fact versus changed description
versus improved knowledge.

Steward results. 2March08-C1 (`Layers.status_swap`, `AdjConn.no_order_in_family`): the four statuses are invariant
under swapping accounts; "A before/after reading of a family needs added order structure". 2March09 adverse case:
link warrants carry no state/opening index, so combining before-intervention and after-intervention link records
entails a route the evidence denies; repair direction, a coherence relation excluding cross-state pairs, not built.
2March09 also found presence time-indexed. Fable Book I draft: sameness of a bearer at two stages "is extra
structure, a correspondence between X_t and X_t′, and whether it is a function, a partial function or a relation is
a law of the history."

## Present assessment against Version N (2026-12-01)
Order-blindness is true of N by construction: a family is a `Set` and `Cascade.Answer.Field` its image. N's only
temporal structure is one-step pairing (`future_field`, `present_preserved`). No order, iteration, recurrence or
stage correspondence exists; Book I §16.3: "No identity over time".

Three N items bear on the hypotheses. (1) Intake O's three-way question matches the three classes of
`Cascade.Supply.act_trichotomy`: conservative (changed description), properly restricting (improved knowledge),
reopening (the family now admits what it excluded: a changed fact or a revision). This is a proposed reading. (2)
Comparing the organization at two times statically is Book II §6; `Cascade.ConstituencyCorrespondence` "has no
direction" and a directional refinement is N's open question 5. One-way time would need it. (3) The cross-state
adverse case is the pattern of `Cascade.Excursion.Correlated.union_not_exact`: pooling link records from different
members of a family manufactures a route no member has.

## Residual question and next discriminator
(1) Define a history as a finite sequence related stepwise by a contract, and prove the n-step analogue of
`present_preserved`. (2) Recurrence: with full situations as states, "A recurs" is a cycle of the contract; with an
observation, it is a cycle of the pushed relation, which need not lift (`Cascade.Relational.push_tc_exact_iff`
gives the exact condition). That turns the Advisor's distinction into a theorem to state. (3) Link records indexed
by stage, with coherence = same stage, and the 2March09 case as the countermodel when the index is dropped.
