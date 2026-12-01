---
id: G9R-D-13
title: 'Book IV intended contents; the "connection → stress → release" ladder fails; boundaries with III and V'
kind: later-book-intention
status: open
classification: later-book
books: [IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:61-171", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:310-350", "sources/book_experiments/BookIV/SOURCE_AND_REUSE_MAP.md:109-123", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:315", "commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:488-503", "sources/planning/Post_ASI_Pre_Gen9_Plan.md:72", "sources/planning/Post_ASI_Pre_Gen9_Plan.md:598-698"]
recovery_records: [D-04, D-34, D-38, D-39]
n_evidence: [Cascade.Family.Fitting.present_preserved]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean"]
depends_on: [G9R-D-14, G9R-D-15, G9R-D-16, G9R-D-17, G9R-D-19]
importance: high
---
## Historical observation (Gen 9)
Will, before Gen 9: "We'll know all about state and time and composition and stuff. What would be the next
contentful step toward accounting for a house?" and "especially especially things in the vein of 'pressure and
elevation, passage conditions, resistance, and possible accumulation' and other near-physics understandings… real-world
conditions like 'this one thing is above, upstream, or supported by that'". Caution in text he endorsed: "we
shouldn't assume that everything useful about stress can be captured by the same structure used for voltage or
pressure difference."

Steward Book IV outline (pre-Gen 9 experiment; "Nothing here is a draft of the book and no Lean was built"). The
ladder connection → stress → release, read as three rungs every interaction climbs, fails: (1) sustained transfer
with no release (two-leg junction, T = 1, q_in = q_out = 1 at every instant); (2) sustained load with no passage (a
seated valve holding drop 5 at flow 0); (3) a flow that starts because a source is removed (source P = −5 opposing
drive D = 5: flow 0 until the source is switched off). "Release" is four objects: a transfer occurring; a regime
boundary crossed in a family; a restraint or setting edited; a stored difference decaying. Proposed chapters:
1 terminals, roles, orientation; 2 the condition at one junction; 3 port relations; 4 response; 5 assemblies and
what survives hiding an interior; 6 families of assemblies; 7 interaction along a history; 8 transitions; 9 records
of interaction. Chapters 1–6 use no time. Hard divisions with Book V: load split in a redundant assembly needs a
material law; storage needs a content law and inertia; failure thresholds need their own equipment. Admitted gap:
nothing says how a geometric condition becomes a terminal.

Fable Book II draft: passing along an available connection needs (i) a carried quantity, (ii) an amount per
connection, (iii) a junction law, (iv) a response law, (v) an order of situations. "With (i)–(iii) one is in
interaction; with (v) in dynamics."

## Present assessment against Version N (2026-12-01)
N has none of (i)–(iv) and one step of (v). Book II is availability only, as the draft said. N's declared limits
(no quantities; no state and change) coincide with the five premises. So Book IV as outlined is a distinct body of
mathematics; see `eval_D.md` §2 and §4 for the three exact contacts with N.

The outline's first theorem (hold and slip sets) is now Lean-checked without any N declaration (G9R-D-15), which
supports developing chapters 2–4 as an arithmetic module that meets N at `Cascade.Assembly` interfaces and
`Cascade.Bracket` families.

## Residual question and next discriminator
(1) Chapter order: the outline's own test is whether the storage bridge can be stated from a two-terminal law alone
with stores in series composing pointwise (G9R-D-19). (2) How a geometric condition (above, upstream, supported by)
becomes a terminal: no source addresses it; Will's three relations each need a reference, a path and direction, or
contact and load. (3) Which of the nine chapters reuse N: 5 (`Cascade.Assembly`, `Cascade.Excursion`), 6
(`Cascade.Bracket`), 9 (`Cascade.Supply`, `Cascade.Support`).
