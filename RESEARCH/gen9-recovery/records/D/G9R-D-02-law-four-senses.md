---
id: G9R-D-02
title: '"Law" in four senses, and the unreconciled Book V / Book VI split'
kind: open-question
status: partially-resolved
classification: uncertain-placement
books: placement-open
origin: Governor
origin_date: 2026-11-15
gen9_sources: ["governing/CASCADE_NEXT_GENERATION_STRATEGY.md:133", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:303-321", "CURRENT.md:251-254", "coverage/CROSS_BOOK_MAP.md:83-102", "work/2March02/STEWARD_ACCOUNT.md:149"]
recovery_records: [D-05, D-42, D-43]
n_evidence: [Cascade.Reference.admissibleA_appendLaws_iff, Cascade.Supply.missing_not_union, Cascade.Supply.absence_not_negative, Cascade.Support.recorded_iff_support]
recovery_lean: []
depends_on: [G9R-D-03]
importance: high
---
## Historical observation (Gen 9)
Strategy Note E (Governor draft, Owner-accepted): "General mathematics about laws may be needed in Books III or IV
even if particular material laws, their applicability, and deterioration belong in Book V. The Books V–VI boundary
also remains a subject of testing." The research queue instead headed a group "Book VI — laws and confinement", and
Steward work followed the queue ("current conservation (a physical warrant, Book VI)"). No document reconciles the
two. Gen 9 used "law" for (i) an abstract premise form, (ii) a qualification on histories, (iii) a material relation,
(iv) a norm against which performance is judged.

Carried premise slots (cross-book map, Steward, 2026-11-18): `LawA`, `ClosureLaw`, `HostLaw`, `ReadingLaw`, each to be
reopened "when the later book that supplies the warrant reaches it", with the check "that no two premises presented
as independent share a warrant" and that a verdict derived using a law "must not be reused as independent
corroboration" of it.

Note D: "A zero value is not interchangeable with a fixed nonzero value, an approximation, an unknown quantity, or an
absent coordinate." Example: in c·dx/dt = u, setting c = 0 leaves u = 0 and removes the equation that determined a
rate.

## Present assessment against Version N (2026-12-01)
N separates sense (i) into two exact notions (Book I §3.4). A definitional law names a formula; appending one
changes no family (`Cascade.Reference.admissibleA_appendLaws_iff`). A constraint restricts the family, and "its
warrant is the supplier's". Book II §3.6 adds classification laws as constraints with deletion-stable semantics.
Sense (ii) is a premise catalogue over histories (G9R-D-03). Senses (iii) and (iv) do not occur in N.

The four Gen 9 slots are not N declarations, so the specific reopening obligations are superseded. Their principle
is N's (Book I §16.2). The "no shared warrant" check has an N form: two premises with one warrant are one premise of
the catalogue, and `Cascade.Support.recorded_iff_support` then tells whether a verdict rests on it.

Note D's non-quantitative half is in N: `Cascade.Supply.missing_not_union` and `absence_not_negative`. The
quantitative half (zero versus small versus absent coordinate) is outside N.

## Residual question and next discriminator
Proposal for adjudication: have no "laws" book. Abstract law forms stay in Book I; laws on histories are a Book III
application; material relations are Book V; norms are Book VI. Discriminator: find one law-shaped statement needed
by a later book that is neither an N constraint, an N definitional law, a transition contract (`next : M → Set M`),
nor a requirement on answers. The c·dx/dt = u specialisation is a candidate, since it changes which coordinates
exist.
