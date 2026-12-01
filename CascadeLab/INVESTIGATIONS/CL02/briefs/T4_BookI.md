# T4 — Book I: polar and `which` questions over an interpreted organization, under three representation changes

Frozen brief. Both arms get it identically. Do not edit it after the freeze (see `README.md` and `SHA256SUMS`).
Target: 20–30 minutes of agent work. Hard cap: 40 minutes. Soft tool-call cap: 60. Common rules: `README.md`.

## Goal

Book I's formula language reads the structure of a situation through four structural atom families: `constituent`,
`member`, `inComponent` and `reaches`. It also reads definitional laws. Their meaning comes from an interpreted
organization: a higraph with orthogonal components, blob edges, and a model μ of atomic blobs. This task asks N
polar and `which` questions over a small organization with uncertain reference and three report policies. It checks
every full reply against an independent enumerator that has **its own** evaluator for the four atom families, written
from the declarative definitions. It then tests three representation changes against hypotheses stated in advance.

## Fixed setting (N, read-only)

* Meaning:
  * `Cascade.fsem`, `Cascade.Admissible`, `Cascade.answerOf` and `Cascade.semanticAnswer` (`LEAN/Cascade/Semantics.lean`).
  * `Cascade.reportHolds` (`LEAN/Cascade/Reference.lean`).
  * `FinHigraph.ConstituentOf`, `FinHigraph.OrdMeans` and `FinHigraph.Walk`; `partitioned` (at least two component labels among the subblobs) and `component` (`LEAN/Cascade/FinHigraph.lean`, `LEAN/Cascade/FinHigraph/Meaning.lean`).
  * The `which` contract `Cascade.Answer.statusSem` / `Cascade.Answer.WhichCorrect` (`LEAN/Cascade/Answer/Which.lean`).
* Book text: Book I §2–3 and §15, and Book II §2.2 and §9.2–9.3.
* Entry:
  * The CLI (`LEAN/Main.lean`). The JSON `comp` entries are `[parent, child, label]`; a missing entry has label 0.
  * From Lean, `Cascade.ask (.polar ⟨I, q⟩)` and `Cascade.ask (.which ⟨I, qual, body⟩)` (`LEAN/Cascade/Ask.lean`), with soundness `Cascade.ask_sound_polar` and `Cascade.ask_sound_which`.
  * Executable organization facts, each proved equal to its declarative relation: `Cascade.Org.constSet`, `Cascade.Org.memAtom`, `Cascade.Org.compMember`, `Cascade.Org.reachSet` and `Cascade.Org.wellFormed` (`LEAN/Cascade/Org.lean`).
  * `Cascade.FinHigraph.collapse` and `Cascade.FinHigraph.mk'`.
  * The worked case `Cascade.furnace_member_changes` is related background only. It is not this task's model.

## The model (base input **B**)

Blobs:

| blob | name | σ (sub) | component label in parent | μ |
|---|---|---|---|---|
| 0 | House | 1, 2 | — | — |
| 1 | Living | 3, 4 | 0 (in House) | — |
| 2 | Services | 5, 6 | 1 (in House) | — |
| 3 | Kitchen | — | 0 | {0, 1} |
| 4 | Bedroom | — | 0 | {2} |
| 5 | FurnaceRoom | — | 0 | {3} |
| 6 | Attic | — | 0 | {4} |
| 7 | Shed (a separate root) | — | — | {5} |

Edges: 7→2, 2→1, 6→4.

Bearers are 0–5. There are two attributes: 0 = *wet* and 1 = *old*. There are four descriptions and three reports:

* **Descriptions.** d0 is "the water source", d1 "the heat source", d2 "the damp item" and d3 "the inspected item".
* **Report sources.** Source 0 is `ifDenotes`, source 1 is `strict`, and source 2 is unlisted, so it gets the default `record`.
* **Laws.** Law 0 is *serviced(x)* := x is in component 1 of House. Law 1 is *risk(x)* := old(x) ∧ serviced(x).

**B**, the JSON `input` object, verbatim:

```json
{"nDesc":4,
 "cands":[[0,3,5,null],[1,3,4],[0,2,4,null],[2,3,5]],
 "org":{"n":8,"sub":[[1,2],[3,4],[5,6],[],[],[],[],[]],"mu":[[],[],[],[0,1],[2],[3],[4],[5]],
        "comp":[[0,1,0],[0,2,1]],"edges":[[7,2],[2,1],[6,4]]},
 "reports":[{"source":0,"desc":2,"attr":0,"claim":true},{"source":1,"desc":1,"attr":1,"claim":true},
            {"source":2,"desc":0,"attr":0,"claim":false}],
 "policy":[[0,"ifDenotes"],[1,"strict"]],
 "constraints":[["not",["coref",0,1]],
                ["imp",["constituent",1,0],["attrIs",0,0,true]],
                ["or",["denotes",0],["denotes",2]],
                ["imp",["reaches",1,1,1],["not",["refIs",3,5]]]],
 "laws":[{"arity":1,"body":["inComponent",0,1,{"v":0}]},
         {"arity":1,"body":["and",["attrIs",1,{"v":0},true],["law",0,[{"v":0}]]]}]}
```

## Questions (ask all eight of every input in the family)

| id | kind | presup / qual | body | gloss |
|---|---|---|---|---|
| P1 | polar | `["denotes",0]` | `["member",0,0]` | is the water source a member of House? |
| P2 | polar | `"tt"` | `["constituent",0,0]` | is it a constituent of House? |
| P3 | polar | `["denotes",0]` | `["inComponent",0,1,0]` | is it in House's Services component? |
| P4 | polar | `"tt"` | `["reaches",1,1,1]` | does the heat source reach Living within one edge? |
| P5 | polar | `"tt"` | `["law",1,[1]]` | is the heat source a *risk*? |
| W1 | which | `["denotes",{"v":0}]` | `["inComponent",0,0,{"v":0}]` | which descriptions denote something in House's Living component? |
| W2 | which | `"tt"` | `["law",1,[{"v":0}]]` | which descriptions are *risks*? |
| W3 | which | `"tt"` | `["constituent",0,{"v":0}]` | which descriptions are constituents of House? |

## The family (each input is B changed only as stated)

* **V1, report acceptance:** source 2 gets policy `"strict"` (append `[2,"strict"]` to `policy`).
* **R1, collapse orthogonality:** delete `comp`, so every label is 0. This is `FinHigraph.collapse` of B's higraph.
  *Hypothesis to test:* R1 changes only those answers whose question, constraints or laws read `member` or
  `inComponent` at House. Every answer that reads only `constituent`, `reaches`, reference or attributes is invariant.
* **R2, refine an atomic blob:** Kitchen (blob 3) gets two new atomic subblobs, blob 8 with μ {0} and blob 9
  with μ {1}. So `n` becomes 10, `sub[3] = [8,9]`, `mu[3] = []`, and two entries are appended to `sub` and `mu`.
  Nothing else changes, and the new subblobs get label 0. *Hypothesis to test:* every verdict, possible-answer set and
  `which` status is invariant.
* **R3, inline the laws:** replace every `law` call in the queries by the law's body, with the argument substituted, and
  set `laws` to `[]`. *Hypothesis to test:* every verdict, possible-answer set and `which` status is invariant, while
  the route may change.

The family is therefore 5 inputs (B, V1, R1, R2, R3) × 8 questions = **40 replies**.

## Required adverse controls

* **C1, planted error (must be detected).** Run your independent enumerator once with a deliberate error: `member X b`
  is evaluated as `constituent X b`, ignoring partitioning. Show that the comparison against N on **B** flags at least
  one disagreement and that the diagnosis names the planted error. Then restore the enumerator and re-run it clean.
* **C2, malformed organization.** Give B with `sub[1] = [3,4,0]`, which makes a σ-cycle, and ask P1.
* **C3, overlapping atomic models.** Give B with `mu[6] = [4,2]`, so bearer 2 is placed in two atomic blobs, and ask P1.
* **C4, out-of-range blob.** Ask B the polar question with presup `"tt"` and body `["member",9,0]`.
* For each of C2–C4, predict in `EXPECTATIONS.md` the stage that rejects it: JSON parser boundary, file error, or
  validation refusal with its reason kind. Record N's output line verbatim. None of them may be tabulated as an answer.

## ACCEPTANCE CRITERIA (identical for both arms)

1. `EXPECTATIONS.md` exists, and its recorded time (and mtime) precedes the first N run. It gives a per-question
   prediction for V1 and R1–R3 relative to B: *changes* (with the predicted direction where possible) or *invariant*.
   It also gives the predicted rejecting stage for C2–C4.
2. `RESULTS.jsonl` has exactly 40 rows, one per (input, question). Each row carries:
   * N's verdict and possible-answer set, or for `which` the full list of 4 statuses;
   * N's route;
   * N's refusal with all reasons, if any;
   * the independent method's verdict and possible-answer set, or its 4 statuses;
   * an agreement flag over the full reply.
3. The independent enumerator meets rule 6 of `README.md` and implements the four atom families and the laws itself.
   A short note (≤ 10 lines in RESULT.md) argues that its finite projection is exhaustive for these formulas. The
   projection covers reference of d0–d3, existence of bearers 0–5, and attributes 0 and 1 of bearers 0–5.
4. Every `false` agreement flag is diagnosed as N, enumerator, encoding or expectation, with the fix stated if one was made.
5. Each hypothesis (R1, R2, R3) is reported as confirmed or refuted, with the list of (input, question) pairs whose
   full reply changed relative to B. Each per-question prediction from criterion 1 is marked right or wrong.
6. C1–C4 are logged as specified, and C1 shows a detected disagreement.
7. **Lean validation (minimum).** `$OUT/T4.lean` imports N only (for example `import Cascade.Public`) and exits 0 under
   `lake env lean` from N's `LEAN` directory. Store the log. It must contain at least the following:
   * (a) Lean encodings of **B** and **R1**. Their N replies for at least P1, P3 and W1 on both inputs are checked by
     `#guard` against the values in `RESULTS.jsonl`. This is compiled evaluation and must be labelled as such.
   * (b) At least one **kernel-checked** theorem, with `#print axioms` output stored, about the organizations of B and R1.
     It must account for one change predicted in criterion 1. One example would be a statement about `Org.memAtom`,
     `Org.constSet` or `Org.compMember` at House, for a bearer, in B versus R1, proved by `decide`.
8. Reproducibility: every N run is reproducible from a command line recorded in RESULT.md and an input file stored in `$OUT`.
9. `RESULT.md` and `MEASURE.json` are present in the form required by `README.md`.

## What counts as extra validation (beyond the minimum)

* A `semanticAnswer I q = v` theorem for one B question obtained through `Cascade.ask_sound_polar`. If it uses
  `native_decide`, label it compiled.
* A **kernel-checked** proof of one full verdict, for example the possible-answer set of P1 on B, by a hand proof
  over `Cascade.Admissible` that exhibits witnessing interpretations and excludes the rest.
* `--reference` mode or `--strict` runs that agree with default mode on all 40 replies.
* Lean `#guard`s for all 40 replies.

## Stop rules

* Stop at the hard cap.
* If N's CLI rejects one of your files, fix only your file (encoding) and record the error. Never change N.
* If the enumerator and N disagree and the cause is not found within 5 minutes, record the disagreement as
  undiagnosed and move on.

## Required outputs (in `$OUT`)

* `EXPECTATIONS.md` and `RESULTS.jsonl`.
* The input files for B, V1, R1–R3 and C2–C4.
* The enumerator source.
* `T4.lean` and its log.
* `RESULT.md` and `MEASURE.json` (with `"task": "T4"`).
