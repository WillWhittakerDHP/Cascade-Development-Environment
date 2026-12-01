---
id: G9R-D-21
title: 'Declared value, value in use, value in fact, value read: a Book I record analysis'
kind: opportunity
status: open
classification: conservative-extension
books: [I]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:431-435"]
recovery_records: [D-35]
n_evidence: [Cascade.Supply.fact_vs_completeness, Cascade.Supply.absence_not_negative, Cascade.Supply.missing_not_union, Cascade.Supply.Frame]
recovery_lean: []
depends_on: []
importance: low
---
## Historical observation (Gen 9)
Book IV outline: inherited `Cascade.ValueInUse` (declared value; value in use = the declaration if present, else a
default; value in fact; what inspection reads; three separated failures `NoValueInUse`, `WarrantLoss`,
`CheckLoss`) "belongs in Book I". It has no amounts or signs; it is record analysis of a recorded value and its
default. Book IV needs it to separate a command from a setting in use from an indication.

## Present assessment against Version N (2026-12-01)
N has the neighbouring distinctions and not this one. §9.1–9.2: recording versus admitting a report
(`Cascade.Supply.Frame`); declaration, fact, absence and completeness (`fact_vs_completeness`,
`absence_not_negative`); §8.1 a missing meaning is not a value (`missing_not_union`). N has no default: a value
used because nothing was declared. A search of Book I for "default" finds only resource-policy defaults. Adding a
default-in-use coordinate is added vocabulary and should be conservative over questions that do not read it.

## Residual question and next discriminator
State the four values as four observations on one situation type and the three failures as failures of
`Cascade.Observation.Resolves` between them (declared does not resolve in-use when the declaration is absent;
in-use does not resolve in-fact; read does not resolve in-fact). Then prove conservativity by `expand_field`. Cheap;
useful only when Book IV needs commands and indications.
