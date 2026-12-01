# T1 — Familiar Book I: a correlated, partly non-denoting family; polar and `which` questions

Frozen brief. Identical for both arms. Do not edit after the freeze (see `README.md`, `SHA256SUMS`).

## Goal

Take a small generated family of Book I inputs in which descriptions are correlated by constraints, some may fail to
denote, a report is read under different acceptance policies, and one variant adds an irrelevant description (a
relevance/projection change). Ask polar and `which` questions of each input through Version N, and check the **full**
reply against an independent, bounded enumeration of admissible interpretations written by the investigator. The full
reply is: verdict, possible-answer set, `which` status for each description, route, and every refusal reason. Then
probe malformed, refused and resource-limited cases, and representation changes, with expectations written down before
anything is run.

## Fixed setting (from N; read-only)

* Semantics: `Cascade.Admissible`, `Cascade.fsem`, `Cascade.answerOf`, `Cascade.semanticAnswer`
  (`LEAN/Cascade/Semantics.lean`); `Cascade.reportHolds` (`LEAN/Cascade/Reference.lean`); `which` meaning
  `Inquiry.WhichHolds` (`LEAN/Inquiry/Which.lean`); `which` contract `Cascade.Answer.statusSem`,
  `Cascade.Answer.WhichCorrect`, `Cascade.Answer.WhichStatus` (`LEAN/Cascade/Answer/Which.lean`).
* Entry: the native CLI `.lake/build/bin/cascade` (`LEAN/Main.lean`, `processFile`; default policy
  `Cascade.AskPolicy.default`; `--reference` runs `Cascade.Reference.runStats`), reading the JSON schema of
  `LEAN/Cascade/Json.lean` (`Cascade.Json.parseInput`, `Cascade.Json.parseQuery`, `Cascade.Json.checkKeys`).
  You may instead (or also) call `Cascade.ask` / `Cascade.askWith` from Lean on the same values. Use the scratch build at
  `/home/claude/build/N_NATIVE/LEAN`. N itself must not be modified.

## Exact inputs

Base input **V0** (JSON `input` object, verbatim):

```json
{"nDesc":4,
 "cands":[[0,1],[1,2,null],[0,2,null],[3,null]],
 "org":{"n":1,"sub":[[]],"mu":[[0,1,2,3]]},
 "reports":[{"source":0,"desc":3,"attr":1,"claim":true},{"source":1,"desc":2,"attr":0,"claim":false}],
 "policy":[[0,"ifDenotes"],[1,"record"]],
 "constraints":[["imp",["refIs",0,1],["coref",1,0]],
                ["or",["denotes",1],["denotes",2]],
                ["imp",["denotes",1],["attrIs",0,1,true]],
                ["not",["coref",1,2]]],
 "laws":[]}
```

Queries (ask every query of every input):

| id | kind | presup / qual | body |
|---|---|---|---|
| P1 | polar | `["denotes",1]` | `["coref",0,1]` |
| P2 | polar | `"tt"` | `["attrIs",0,0,true]` |
| P3 | polar | `["denotes",3]` | `["attrIs",1,3,true]` |
| P4 | polar | `"tt"` | `["exists",3]` |
| P5 | polar | `"tt"` | `["someQ",["denotes",{"v":0}],["attrIs",0,{"v":0},true]]` |
| W1 | which | `["denotes",{"v":0}]` | `["attrIs",0,{"v":0},true]` |
| W2 | which | `"tt"` | `["coref",{"v":0},1]` |
| W3 | which | `["attrIs",1,{"v":0},true]` | `["not",["refIs",{"v":0},3]]` |

Generated family (each variant is V0 changed only as stated):

* **V1** decorrelation: delete constraint 0.
* **V2** report acceptance: policy of source 1 becomes `"strict"`.
* **V3** relevance/projection: `nDesc` 5; append description 4 with candidates `[0,1,2,3,null]`; nothing else mentions it.
* **V4** non-denotation: append constraint `["not",["denotes",3]]`.
* **V5** inconsistency: append constraints `["refIs",0,1]` and `["not",["denotes",1]]`.

Representation changes, applied to **V0 and V4** (6 further inputs):

* **R1** bearer relabeling π = {0→2, 1→3, 2→0, 3→1} applied to `cands`, `mu`, and every bearer argument (`refIs`
  second argument, `exists`), queries included.
* **R2** description renaming σ = {0↔3, 1↔2} applied to `cands` order, report `desc`, every description literal in
  constraints and queries.
* **R3** reverse the order of `constraints` and of `reports`.

Malformed / refused / limited cases:

* **M1** V0 with polar query body `["denotes",7]`.
* **M2** V0 whose `input` object carries an extra field `"comment":"x"`.
* **M3** V0 with a query of `"kind":"request"`.
* **M4** V0 with `cands` shortened to its first three entries (`nDesc` still 4).
* **S(m)** scale family, m = 2…12: `nDesc` m; every description has candidates `[0,1,null]`; for i < m−1 the
  constraints `["imp",["denotes",i],["denotes",i+1]]` and `["not",["coref",i,i+1]]`; org, reports, policy, laws as V0
  (reports and policy empty). Queries: polar body `["denotes",m-1]` (presup `"tt"`), and which qual `"tt"` body
  `["refIs",{"v":0},0]`. Run each S(m) with `"allowance": 8` in both default and `--reference` modes.

## Required deliverables (in `$OUT/`)

1. `EXPECTATIONS.md`, written and timestamped **before** the first N run: for R1–R3 and V3, what must be invariant
   (and under what renaming) and what need not be (route, timings, which-status index order); for M1–M4, which stage
   should reject (parser boundary, file error, validation refusal) and why.
2. An independent enumerator (your own code, not calling N) over the finite projection of interpretations: reference
   of each declared description over its candidates; existence of bearers 0–3 (and any bearer named in the input);
   attributes 0 and 1 of those bearers. A short note must argue why this projection is exhaustive for these formulas.
3. `RESULTS` table (machine-readable, e.g. JSONL) with one row per (input, query): N verdict, N possible-answer set,
   N route, N refusal (all routes with reasons) if any, N `which` status list, enumerator verdict, enumerator
   possible-answer set, enumerator `which` status list, agreement flag.
4. Scale report for S(m): per m, outcome in each mode (answer + route, or refusal + reasons, or `exhausted`
   with budget and step), first m at which a resource refusal or exhaustion appears (or "none up to 12").
5. `FINDINGS.md`: disagreements (each diagnosed: N, enumerator, encoding, or expectation), checks of each
   expectation, and what is invariant under R1–R3 and V3 as observed.

## Acceptance criteria (mechanically checkable)

* A1. `RESULTS` has exactly 8 × 12 = 96 rows for V0–V5 and the six R-inputs, each with every field above filled or
  marked `n/a` with a reason; `which` rows carry one status per declared description (4, or 5 for V3).
* A2. Every row has an agreement flag; every `false` flag is explained in `FINDINGS.md`. No row compares only the
  verdict word when a possible-answer set or status list exists.
* A3. `EXPECTATIONS.md` file mtime (or recorded timestamp) precedes the first logged N run.
* A4. M1–M4 each logged with the exact N output line(s) and the stage that rejected; no refusal or parser error is
  recorded as an answer.
* A5. S(m) table covers m = 2…12 in both modes.
* A6. Every N run is reproducible from a recorded command line and input file stored under `$OUT/`.

## Mandatory adverse controls

* C1. Mutation check of the comparison: run the enumerator once with constraint 3 deliberately omitted on V0 and show
  that the comparison flags at least one disagreement (or record that it does not, and why).
* C2. V5 must be compared as a verdict, not dropped as an error.
* C3. For V3, show explicitly which of P1–P5 and W1–W3 changed and whether each change was predicted.

## Budget (identical for both arms)

Wall-clock cap **75 minutes** from first action to final file. Soft tool-call cap **100**. Stop at the cap; report what
is unfinished. Waiting for an N build that is not yet finished counts.

## Measurement (record in `$OUT/MEASURE.json`)

Start/end UTC; wall minutes; tool calls (total and by kind); N/Lean invocations and their exit codes; lines of code
authored and lines repaired (new vs modified, by file); errors encountered and how fixed; reruns; tokens if observable
(state whether actual or estimated); any part of the brief not met.
