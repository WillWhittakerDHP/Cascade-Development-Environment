# D1 · Dated correction to the detached N critics record

**Date:** 2026-12-02. **Issued by:** the B3-A01 repair investigator, alongside the repair candidate `N-r1`.
**Corrects:** `DETACHED/VERIFICATION/critics/README.md` in the N return. That file is detached review material, not part
of N's native identity. It is **not edited**; this note stands beside it. The original review, the closeout's failure log
(`commands/logs/20_closeout_main.log`) and the r5 probes and controls stay as they were. The probes are byte-copied in
`../evidence/`.

## The statement corrected

The critics README says the post-r4 edits to N "are the critic's own wording or narrower". For one hunk, Book II §3.3
("What a classification asserts"), this is not so.

| | wording (as recorded in `../evidence/FINDINGS_FOR_ADJUDICATION.md`, a byte copy from the closeout) |
|---|---|
| r4 critic's proposed condition | "in each new perspective the record, **for each bearer**, either decides every class or places it in none" |
| text N adopted | "by moving the classes it leaves open **for a bearer** into a perspective of their own, in which the bearer then has no class and the marker reports it" |

## What was lost, and why it mattered

The adopted text drops the critic's quantifier over every bearer in each new perspective. It states a move for one
bearer and then claims that the record is supplied faithfully. That is a broader claim than the critic's, not a narrower
one. It holds for the bearer whose classes were moved. It fails for any other bearer that is decided in one moved class
and open in another.

The failure runs in the unsafe direction. Elsewhere the marker errs conservatively, by over-marking (C2). Here an open
membership is answered as a determined *no* marked `listed`, so the marker certifies something the record left open.
This is the r5 counterexample: bearer 20 is open on {C1, C2}, and bearer 21 is in C1 and open on C2. Replayed on N and on
the candidate (`../evidence/r5_move_open_classes.lean`, guard (b)), it gives a `listed` *no* for "is 21 in C2?".

The description "own wording or narrower" therefore sent a reviewer past the one hunk that needed a check on unequal open
sets.

## Disposition in the candidate

In N-r1, Book II §3.3 restored the condition for every bearer. It named the one-bearer move as insufficient and gave one
perspective per class, with a "not" class, as a construction that always meets the condition.

N-r2 narrows what that paragraph claims, following the commissioner's review of N-r1. The general split **protects a
`listed` answer**: an open membership in a perspective that is read prevents a `listed` certification. It does **not
preserve the record**: the records "A decided no, B open" and "A open, B decided no" give the same classification.

Only the signed per-class construction preserves each yes, no and open entry. The overlap example now says that the second
bearer must be *positively* placed in a moved class. The false `listed` negative is now stated as a possibility.

Evidence:
- `probes/r6_split_condition.lean`: the soundness direction, with an inverted control.
- `probes/r7_two_records.lean`: the two-record regression and an exhaustive recount of the commissioner's finite check,
  with an inverted control.

## Checked against the original (2026-12-02, commissioner)

The first issue of this note could not check the quoted wording against the critics' own files. The commissioner has
since closed that check independently, against the original N return ZIP
`d9b142fa0c6458e02633c9d8351fef53eea34954b2fcaf68aef574c0c8592be1`. All 943 listed payload hashes matched. The relevant
files are:

| File in `DETACHED/VERIFICATION/critics/` | Finding | SHA-256 |
|---|---|---|
| `README.md` | Lines 14–16 describe the post-r4 edits as the critic's wording or narrower. | `2a68ff636f0d4994f4264d3e4d3931b3d8287d3a684768f90beba1342fed1e50` |
| `r4/FINAL_CRITIC_R4.md` | Line 124 quantifies over each bearer in each new perspective. | `ebcac3209a1f0fd0ecdab8f9bd5456529d311d31e2a8ce2a509525f7010c0da1` |
| `r4/BookII_after_r4.diff` | Added line 22 instead describes moving the classes left open for one bearer. Adopted N contains this edit. | `292275b39305fa1a8b366f01bc01517bbaea746b419cfcb245a3f246630b4a33` |

The substantive correction above stands as confirmed. These hashes and line references are the commissioner's. I did not
have the ZIP and have not rechecked them. See `COMMISSIONER_REVIEW.md` § D1.
