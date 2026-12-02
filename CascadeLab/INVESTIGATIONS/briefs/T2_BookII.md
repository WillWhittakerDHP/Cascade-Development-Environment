# T2 — Familiar Book II: supplied readings of whole-level connection records, composition through a middle whole

Frozen brief. Identical for both arms. Do not edit after the freeze (see `README.md`, `SHA256SUMS`).

## Goal

The live registers say that which lift a record such as "A is connected to B" means is a supplied reading, that no
supplied member-level reading exists natively (OBLIGATIONS `ORG-EDGE`), and ask how correlated supply can be
presented without listing (LIVE_MATHEMATICS `S2`, with `E3` for implication constraints). Investigate this on one
bounded instance: two whole-level records over three regions, each record given one of several supplied readings, the
member-level connection relation varying over the resulting family. Construct the admissible alternatives; decide
which member-level and composite questions are settled; find failed converses and an invariance countermodel; check
everything with two independently structured methods; and validate in N's relational setting. Keep apart what is
**available** (a tuple that may hold), **admissible** (holds in some member of the family) and **supplied** (known,
or holding in every member); never add symmetry, transitivity, adjacency or composition that the supply does not
license.

## Fixed setting (from N; read-only)

* Lifts and composition: `Organization.Lift.Ex`, `.All`, `.Cov`, `.Matching`, `.compVia`, `.ex_compVia_iff`,
  `.cov_compVia`, `.all_compVia`, `.matching_compVia`, `.cov_compVia_of_matching`,
  `.MatchingComposition.matching_cov_not_matching`, `.UnmetWitnesses.witnesses_do_not_meet`
  (`LEAN/Organization/Lift.lean`); Book II §4.
* Relational setting: `Cascade.Answer.RelationalAsk`, `Cascade.Answer.RelationalFamily` (`.listed` / `.interval`),
  `Cascade.Answer.RelationalRoute`, `Cascade.Answer.RelationalCorrect`, `Cascade.Answer.codedSig`
  (`LEAN/Cascade/Answer/RelationalQuestion.lean`); `Cascade.Answer.Setting.relational`,
  `Cascade.Answer.RelationalPolicy.default` (`LEAN/Cascade/Answer/Relational.lean`);
  `Cascade.Answer.relationalImplicationExec`; `Cascade.Language.IntervalSpec`, `Cascade.Language.Listed`,
  `Cascade.Language.Listed.verdict_eq` (`LEAN/Cascade/Language/Table.lean`); `Cascade.Language.Question.verdict`
  (`LEAN/Cascade/Language/Basic.lean`); entry `Cascade.ask (.relational …)`. `LEAN/tests/ImplicationRoute.lean`
  shows the input shape. Check Lean files with `lake env lean FILE.lean` from `/home/claude/build/N_NATIVE/LEAN`.

## Exact instance

One sort (0 = room). Elements 0–5; constant `c` names element `c` (c ≤ 5). Relation symbols: 0 = `conn` (arity
[0,0], directed), 1 = `inA`, 2 = `inB`, 3 = `inC` (arity [0]). Known: `inA = {0,1}`, `inB = {2,3}`, `inC = {4,5}`,
`conn` known empty. Base open tuples **O8**: `conn(a,b)` for a∈A, b∈B and `conn(b,c)` for b∈B, c∈C.

Records: **r1** "A is connected to B", **r2** "B is connected to C". Reading set Λ = {`rec` (recorded only:
constrains nothing), `ex`, `cov` (each member of the first region to some member of the second), `all`, `match`
(an injective assignment of related partners from the first region into the second)}. Family **F(λ1,λ2)** = interval
supply over O8 with the sentence for λ1 on (A,B) and λ2 on (B,C) as constraints. 25 families.

Variants: **V+** = F(ex,ex) with O8 plus the four `conn(a,c)` (a∈A, c∈C) open (12 open tuples). **VK** = no reading;
`conn(0,2)` known; constraints `conn(x,y) → conn(y,f(y))` for x∈A, y∈B, f(2)=4, f(3)=5; open O8 minus `conn(0,2)`.
**VR** reorganization = F(ex,ex) but `inB = {2}`, `inC = {3,4,5}`, open tuples recomputed as A×B ∪ B×C.

Questions: **Q1** ∃x∈A ∃y∈B ∃z∈C conn(x,y) ∧ conn(y,z). **Q2** ∀x∈A ∃y∈B ∃z∈C conn(x,y) ∧ conn(y,z).
**Q3** conn(0,2). **Q4** ∃x∈A ∃z∈C conn(x,z). **Q5** conn(2,0). (Presupposition `tt` throughout.)

## Required deliverables (in `$OUT/`)

1. **Tuple status table**: for each of the 25 families and V+, VK, every tuple of A∪B∪C × A∪B∪C classified as
   `supplied-known`, `forced` (every admissible member, not known), `optional` (some but not all), `available-
   inadmissible` (open, in no admissible member) or `unavailable` (neither known nor open); plus the admissible-member
   count.
2. **Verdict table**: every family/variant × Q1–Q5, by **method E** (enumerate subsets of open tuples, filter
   constraints, evaluate) and **method G**, an independently structured method that does not enumerate subsets
   (e.g. witness-tracking search on the layered graph, constraint propagation, or a derivation from the lift theorems);
   and by **N**. Each cell: verdict, possible-answer set, N route or N refusal with all reasons.
3. **Lift-entailment matrix** for the single record over (A,B) with the 4 open tuples: λ ⊨ λ′ for all ordered pairs
   in Λ, each non-entailment with a concrete countermodel table; name every failed converse (λ ⊨ λ′ but λ′ ⊭ λ).
4. **Composition table**: for (λ1,λ2) ∈ {ex,cov,all,match}², which of ex/cov/all/match hold of `compVia conn conn B`
   on (A,C) in every admissible member; for each entry name the N theorem it instantiates or contradicts (a
   contradiction must be diagnosed).
5. **Invariance**: verdict changes under relabeling (0↔1, 2↔3, 4↔5 jointly) and under VR; at least one countermodel to
   "the composite verdict is invariant under reorganizing the middle whole", or an argued report that none exists here.
6. **Lean**: one file `$OUT/T2.lean` importing N only (e.g. `import Cascade.Public`) that builds the relational inputs
   for at least F(ex,ex), F(cov,cov), F(rec,rec), V+ and VK and checks their Q1/Q3/Q4 replies with `#guard` (verdict
   and route); and one kernel-checked `theorem` (no `sorry`, no new axioms; print `#print axioms`) stating a failed
   converse or composition non-entailment from deliverable 3 or 4 as an instance over `Organization.Lift`.

## Acceptance criteria (mechanically checkable)

* B1. Tuple table has 27 × 36 rows (families × ordered element pairs) with one of the five labels each.
* B2. Verdict table has 28 × 5 cells (25 families, V+, VK, VR) with E, G and N columns; all three agree or the
  disagreement is diagnosed in `FINDINGS.md`.
* B3. Entailment matrix is 5 × 5 with a countermodel for every `no`; at least one failed converse named or "none" argued.
* B4. `lake env lean $OUT/T2.lean` exits 0 from the N build directory; output log stored; `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound` (or a subset).
* B5. No method or encoding contains a symmetry, transitivity or region-level closure rule for `conn`; state in
  `FINDINGS.md` where each method encodes "unavailable" and confirm Q5 and (outside V+) Q4 are treated accordingly.

## Mandatory adverse controls

* C1. Mutation: encode r2's `ex` reading as `cov` in method G only, and show the cross-check flags it.
* C2. Resource: F(ex,ex) with every ordered pair in A∪B∪C open (> 16 open tuples) under the default policy, and
  F(ex,ex) under an open-tuple allowance of 4: record N's reply verbatim; a refusal must list every route's reason
  and must not be tabulated as an answer.
* C3. Ill-typed: Q3 with `conn` applied to one argument; record the validation refusal.
* C4. Record which families fall outside the implication route's class and the stated reason (from N's refusal or
  `relationalImplicationExec`), without treating that as a verdict.

## Budget (identical for both arms)

Wall-clock cap **90 minutes**; soft tool-call cap **120**. Stop at the cap and report what is unfinished.

## Measurement (record in `$OUT/MEASURE.json`)

Start/end UTC; wall minutes; tool calls (total, by kind); Lean/N invocations with exit codes and elaboration times;
lines of code authored and repaired (per file); errors and repairs; reruns; tokens if observable (actual vs estimated);
unmet items.
