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

Book II §3.3 in `N-r1` restores the condition for every bearer. It names the one-bearer move as insufficient, and it
gives one perspective per class, with a "not" class, as a construction that always meets the condition. Evidence:
`probes/r6_split_condition.lean` (general proofs over N's definitions and the replayed counterexample) and its inverted
control.

## Limit of this check

The critics README itself, and the closeout evidence ZIP `14575ab2…e36` that contains it, were not available in this
session: they are not in the repository, its releases or the Owner's Drive. The wording above was checked against the
closeout's own findings file, which quotes both passages, and against N's native Book II text (the adopted sentence
matches N byte for byte). Comparing the quoted critic wording with the critics README file itself remains open. Anyone
holding the closeout ZIP can close it with one `grep`.
