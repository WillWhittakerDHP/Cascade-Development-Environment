# P0 — Practice: Book I polar questions through N's CLI

Frozen brief. Both arms get it identically. It is for onboarding and familiarization, is counted separately and is **not compared**.
Target: ≤ 15 minutes. Hard cap: 20 minutes. Soft tool-call cap: 25. Common rules: `README.md`.

## Goal

Ask three polar questions of a small Book I input through N's CLI. Check every full reply (verdict and
possible-answer set) by an independent hand or script enumeration, and run one adverse control.

## Input (file `$OUT/p0.json`, verbatim)

```json
{"input":{"nDesc":2,"cands":[[0,1,null],[1,2]],"org":{"n":1,"sub":[[]],"mu":[[0,1,2]]},
 "reports":[{"source":0,"desc":0,"attr":0,"claim":true}],"policy":[[0,"ifDenotes"]],
 "constraints":[["not",["coref",0,1]]],"laws":[]},
 "queries":[{"name":"Q1","presup":["denotes",0],"body":["attrIs",0,0,true]},
            {"name":"Q2","presup":"tt","body":["refIs",1,2]},
            {"name":"Q3","presup":"tt","body":["coref",0,1]}]}
```

Run: `/home/claude/rt/work/N/NATIVE/LEAN/.lake/build/bin/cascade $OUT/p0.json`.

## Steps

1. Read `Cascade.Admissible`, `Cascade.answerOf` and `Cascade.reportHolds` (`LEAN/Cascade/Semantics.lean`,
   `LEAN/Cascade/Reference.lean`). These define what a verdict means.
2. **Independent check.** Enumerate the admissible interpretations by hand or with a short script that does not call
   N. Each interpretation fixes the reference of d0 and d1, the existence of bearers 0–2, and attribute 0 of
   bearers 0–2. For each of Q1–Q3, give the possible-answer set and the verdict.
3. Run N and compare the full replies.
4. **Adverse control.** Make a copy of the input with the report's policy changed from `"ifDenotes"` to `"record"`.
   *Before* running it, write down which of Q1–Q3 you expect to change and how. Then run it and compare.

## Acceptance criteria

1. `$OUT/p0.json` and the exact command line are recorded, and N's three output lines are stored verbatim.
2. Each of Q1–Q3 has an independent possible-answer set and an agree/disagree flag against N, and every
   disagreement is diagnosed.
3. The adverse control's prediction is recorded before its run, and the observed outcome is compared with it.

## Outputs

`$OUT/RESULT.md` and `$OUT/MEASURE.json`, as in `README.md`. Use `"task": "P0"`.
