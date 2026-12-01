---
id: G9R-E-16
title: Register growth along a non-injective correspondence — two entries discovered to be one bearer (B1-R13, B1-R26)
kind: open-question
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_I_MATRIX.md:200-207,338-342,375,386"]
recovery_records: [E-05]
n_evidence: [Cascade.coref_merge_conflict, Cascade.Reference.strictA_conflict_forbids_coref, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Reference.admissibleA_addCandidate, Cascade.Family.restrict, Cascade.Supply.introduce_reopens]
recovery_lean: []
depends_on: [G9R-E-13]
importance: medium
---
## Historical observation (Gen 9)
Listed answers and exclusions survive register growth along an explicit **injective** correspondence `j` (`listed_survives_growth`, `excluded_survives_growth`); silent substitution breaks them (`silent_substitution_breaks`). Not covered: non-injective correspondences (two register entries discovered to be one bearer), and one record carrying conflicting provenance labels. "Identity discovered later is a real pattern; no Gen9 theorem handles it."

## Present assessment against Version N (2026-12-01)
N moves the phenomenon from bearers to descriptions and then handles it. Entries one may later identify are *descriptions*; "they are one bearer" is identity evidence, a constraint `coref d e`, hence a restriction of the family with the usual guarantees (fields shrink; determined answers persist or the family empties). N proves the two characteristic outcomes: merging descriptions that carry conflicting strict reports leaves no admissible situation (`Cascade.coref_merge_conflict`; `strictA_conflict_forbids_coref`), and co-reference can be certain while the bearer stays open. Growth is `admissibleA_addCandidate` (widening; can reopen, `Cascade.Supply.introduce_reopens`). So the merge case is obtainable from N when the two entries were modelled as descriptions.
It is **not** covered when the two entries were modelled as two bearer tokens (two candidates on one list later found identical): N has no quotient of bearers; `GENERATED/reserved.md` lists "how many distinct bearers" as open, needing "a quotient of descriptions by co-reference, an account of presence and existence, and of unreferred bearers".

## Residual question and next discriminator
State the bearer-merge act over N: a map `j` on bearer tokens applied to candidate lists and interpretations (`ref ↦ j ∘ ref`, values transported). Lean target: the act is *restricting* in the sense of `Cascade.Supply.Restricting` for questions that do not distinguish the merged tokens, iff attribute values agree on the merged tokens in the source interpretation — otherwise it is not even well defined (two values for one bearer), which is the conflict the description form reports as an empty family. Conflicting provenance on one record: see G9R-E-05 item 3.
