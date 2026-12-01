---
id: G9R-D-14
title: 'Readout coupling versus conserving junction (queue item 26; conjecture P-READ)'
kind: counterexample
status: open
classification: needs-new-construction
books: [IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["CURRENT.md:249", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:183", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:336", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:223-225", "sources/book_experiments/BookIV/FIRST_INVESTIGATIONS.md:109-130", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:431-435"]
recovery_records: [D-24, D-35, D-36]
n_evidence: [Cascade.Assembly.PreSurgery, Cascade.Assembly.fieldEq_iff_amalg, Cascade.Assembly.eqRep_iff_difunctional]
recovery_lean: []
depends_on: [G9R-D-16]
importance: high
---
## Historical observation (Gen 9)
Two kinds of shared assignment σ at an interface. Readout coupling: σ is a tuple of readouts, each slot fixed by one
member; nothing is summed. Conserving junction: σ is fixed only jointly through an additive balance.

Counterexample. Initiator junction: reference 15, cold branches of conductance [1, 1], temperature 5 (balance
1·(15 − 5) = 2·5). Passive junction: reference 5, branches [3, 1], temperature 1. Connector: "passive reference =
initiator temperature". The passive hot leg draws 1·(5 − 1) = 4 units from the initiator's junction, absent from the
initiator's balance. Solved as one conserving assembly the temperatures are 75/19 and 15/19, not 5 and 1. So the
connector carries a supplied premise that the passive junction does not load the initiator.

Conjecture P-READ: a readout coupling is a pair of junctions, one per readout, at each of which the writer has a
fixed-drop law and every reader the zero-flow law; equality of read and written value then follows from
compatibility, and non-loading from the reader's law plus balance. Fails on the thermal pair by 4 units; untested on
the valve whole. Paper and finite checks only. Queue obligation (adopted as "a challenge for the point at which
physical interaction is reached"): recover the actual connector definition and its consumers and resolve by
defended interpretation, correction, added premise, conserving construction or scope restriction. Never executed.

Related doubt by the same author: frozen-interface transfer (`FIT`, `fit_glue`) fits readout couplings; "Whether any
conserving junction has it is doubtful, since a junction potential is shared and is not frozen by a change of load".

## Present assessment against Version N (2026-12-01)
Not an instance of N. N has no summed quantity, so a balance cannot be written. A readout coupling is an N
interface: a `PreSurgery` with readouts on each side agreeing on the family. The thermal pair then shows something
N can express but not decide: the family built with the potential-only readout and the conserving family are
different families, and the second is not obtained from the first by amalgamation, because the inside part's own
family changes when the outside is attached. N's `fieldEq_iff_amalg` is the criterion for when attaching an outside
leaves inside answers a function of the interface value; "non-loading" is the physical name for that.

The connector and its consumers are Cascade 3.0.0 / ASI declarations that N does not contain, so the queue
obligation as worded has no N object to attach to.

## Residual question and next discriminator
Over an ordered field with a balance: (1) prove P-READ in the form "writer fixed-drop + readers zero-flow ⇒ the
assembled family is the amalgam along the read value", and (2) show the thermal pair violates the reader hypothesis
by exactly the 4 units. Then decide whether Book IV has one interface kind with a law-dependent amalgamation
theorem, or two typed kinds. Obstruction: needs the junction arithmetic of G9R-D-16 and G9R-D-17 first.
