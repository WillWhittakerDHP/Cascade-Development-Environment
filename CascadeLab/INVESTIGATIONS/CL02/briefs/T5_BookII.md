# T5 — Book II: a generated cell organization and the listing marker

Frozen brief. Both arms get it identically. Do not edit it after the freeze (see `README.md` and `SHA256SUMS`).
Target: 20–30 minutes of agent work. Hard cap: 40 minutes. Soft tool-call cap: 60. Common rules: `README.md`.

## Goal

Book II §3.2–3.3 turns a finite classification into a cell organization. The classification has perspectives,
classes tagged by perspective, listed bearers and a membership test. §3.3 also says what an answer over that
organization speaks of: a **listing marker** (`listed`, `unlisted`, `cellBlobs`, `unclassifiedAlong`) that is returned
beside an unchanged reply. In this task you:

* ask questions through `Cascade.askCellScoped`;
* check **both** the verdict and the marker against an independent reading of the book;
* test three representation changes: extending the listing, reading a cell by number instead of as a conjunction of
  classes, and reordering perspectives;
* establish one listing-invariance result in the kernel.

This task is about classification, cells and listing. It does not cover lifts, composition or matching.

## Fixed setting (N, read-only)

* Book II §3.2, §3.3 and §9.5. Book I §15 for the polar verdict.
* `Organization.CellGen.Spec` (fields `np`, `ks`, `bs`, `cls`), `Spec.org`, `Spec.sigs`, `Spec.clsB`, `Spec.cellB`,
  `Spec.org_wellFormed`, `Spec.member_iff_const` and `Spec.const_cls_iff` (`LEAN/Organization/CellGen.lean`).
* `Organization.CellGen.CellScope`, `Spec.cellScope`, `Spec.ListingExtension`, `Spec.listing_invariant`,
  `Spec.unlisted_nowhere`, `Spec.listing_changes_atom` and `Spec.emptySignature_agree` (`LEAN/Organization/CellScope.lean`).
* `Cascade.askCellScoped` and `Cascade.askCellScoped_reply` (`LEAN/Cascade/AskScoped.lean`). The test file
  `LEAN/tests/CellScope.lean` shows the call shape.
* These questions are asked **from Lean only**. The CLI cannot build a generated organization.
* `askCellScoped S I q` replaces `I.org` by `S.org`, so the `org` field of your `Input` values is ignored.

## The classification **S** (verbatim Lean; authoritative)

```lean
def cls : ℕ → ℕ → Bool
  | 0, b => b == 30 || b == 31 || b == 34                -- fuel: gas
  | 1, b => b == 32 || b == 36                           -- fuel: electric
  | 2, b => b == 33                                      -- fuel: oil
  | 3, b => b == 31 || b == 34                           -- venting: direct
  | 4, b => b == 30 || b == 33                           -- venting: atmospheric
  | 5, b => b == 30 || b == 32 || b == 33 || b == 34     -- location: basement
  | 6, b => b == 31 || b == 36                           -- location: attic
  | _, _ => false
def S  : Organization.CellGen.Spec := ⟨3, [0,0,0,1,1,2,2], [30,31,32,33,34,35], cls⟩
def S' : Organization.CellGen.Spec := ⟨3, [0,0,0,1,1,2,2], [30,31,32,33,34,35,36], cls⟩   -- RC1
```

The perspectives are 0 fuel, 1 venting and 2 location.

The bearers fall into four kinds:
* 35 is listed and in no class.
* 36 is unlisted but classified (electric, attic).
* 37 is unlisted and unclassified.
* 32 is classified for fuel and location but not for venting.

Blob numbers in **S**:
* root 0;
* perspectives 1 (fuel), 2 (venting), 3 (location);
* classes 4 gas, 5 electric, 6 oil, 7 direct, 8 atmospheric, 9 basement, 10 attic;
* cells from 11, in the order of `S.sigs`.

## Inputs (`Cascade.Input`; org ignored)

* **IA**: `nDesc = 2`.
  * d0 has candidates [30, 31, 34]; d1 has candidates [32, 33, none].
  * Report ⟨source 0, desc 1, attr 0, claim true⟩, with policy `(0, .ifDenotes)`.
  * Constraint "if d0 is atmospheric, d1 denotes": `.or (.not (.constituent 8 (.d 0))) (.denotes (.d 1))`.
  * No laws.
* **IB**: `nDesc = 1`. d0 has candidates [33, 36, none]. Nothing else.
* **IC**: `nDesc = 1`. d0 has candidates [35, 32]. Nothing else.
* **ID**: `nDesc = 1`. d0 has candidates [37, 30]. Nothing else.

## Questions (blob numbers as in S)

| id | input | presup | body |
|---|---|---|---|
| A1 | IA | denotes d0 | constituent 9 d0 (basement) |
| A2 | IA | tt | constituent 4 d0 ∧ constituent 7 d0 (gas and direct) |
| A3 | IA | denotes d1 | constituent 1 d1 (classified along fuel) |
| A4 | IA | tt | someQ tt (constituent 8 v0) (some description atmospheric) |
| A5 | IA | tt | constituent 4 d0 ∧ constituent 7 d0 ∧ constituent 9 d0 |
| A6 | IA | tt | constituent c* d0, where c* is **the cell blob whose signature is exactly {gas, direct, basement} in the spec being asked** |
| B1 | IB | denotes d0 | constituent 5 d0 (electric) |
| C1 | IC | denotes d0 | constituent 2 d0 (classified along venting) |
| C2 | IC | denotes d0 | ¬ constituent 7 d0 (not direct-vent) |
| D1 | ID | tt | constituent 0 d0 (root) |

## Representation changes

* **RC1, listing extension:** ask all ten questions over **S'**, which lists 36 as well.
  *Hypothesis to test:* `Spec.listing_invariant` covers exactly the questions whose reply over S is marked `listed`.
  Those keep their verdict. The others may change verdict, marker or both.
* **RC2, cell by number versus conjunction of classes:** compare A5 with A6 over S and again over S'. Re-derive c* for S'.
  *Hypothesis to test:* A5 and A6 have the same verdict and different markers. The cell number c* is
  stable under RC1.
* **RC3, perspective reordering:** build `Sp` with perspectives in the order location, fuel, venting. Its classes are in
  the order basement, attic, gas, electric, oil, direct, atmospheric, with `ks = [0,0,1,1,1,2,2]`, the same bearers as S,
  and `cls` permuted to match. Rename every blob number in the questions and in IA's constraint through the induced
  bijection, and ask all ten. *Hypothesis to test:* verdicts are invariant, and markers are invariant up to the renaming
  of blobs and perspectives.

That makes 10 questions × 3 specs (S, S', Sp) = **30 cell-scoped replies**.

## Required adverse controls

* **C1, planted error (must be detected).** Run your independent method once with unlisted bearers placed according to
  `cls`, as if listing did not matter. Show that the comparison against N flags at least one disagreement over S, and
  that the diagnosis names the planted error. Restore it and re-run clean.
* **C2, a blob outside the organization.** Over S, ask IA with body `constituent 20 d0`. Record N's reply verbatim:
  a refusal and its reason. Record the marker returned beside it. The refusal must not be tabulated as an answer, and
  the marker must not be presented as a scope for an answer.
* **C3, malformed input.** Over S, ask a copy of IB with `nDesc = 3` but one candidate list. Record the refusal.

## ACCEPTANCE CRITERIA (identical for both arms)

1. `EXPECTATIONS.md` precedes the first Lean run (recorded time and mtime). For each of the 30 replies it predicts
   the marker kind, and it predicts which RC1 replies change verdict.
2. `RESULTS.jsonl` has exactly 30 rows (spec, question). Each row carries:
   * N's verdict and possible-answer set, N's route and N's marker (with its lists);
   * the independent method's verdict, possible-answer set and marker;
   * an agreement flag over verdict and marker.
3. The independent method meets rule 6 of `README.md`. It builds the cell organization (class blobs, cells, placement)
   and computes the marker from Book II §3.2–3.3 and the declarative definitions, not from `Spec.cellScope`'s code. It
   enumerates admissible interpretations over reference, existence and attribute 0 of the candidate bearers. A ≤ 10-line
   note in RESULT.md states exactly which sources it was written from.
4. Every disagreement is diagnosed as N, independent method, encoding or expectation.
5. The hypotheses of RC1, RC2 and RC3 are each reported as confirmed or refuted, with the replies that changed. For RC1,
   the report must say for each changed reply whether `listing_invariant`'s hypotheses held (they cannot have held).
   c* is reported for S, S' and Sp.
6. C1–C3 are logged as specified, and C1 shows a detected disagreement.
7. **Lean validation (minimum).** `$OUT/T5.lean` imports N only and exits 0. Store the log. It must contain at least:
   * (a) a `#guard` on (verdict, marker) for every row of `RESULTS.jsonl`. This is compiled evaluation and must be labelled as such.
   * (b) one **kernel-checked** instance of `Organization.CellGen.Spec.listing_invariant` for (S, S') and at least one IA
     question. It includes a proof of `Spec.ListingExtension S S'` and discharges both side conditions. Store the
     `#print axioms` output.
8. `RESULT.md` and `MEASURE.json` are present in the form required by `README.md`.

## What counts as extra validation (beyond the minimum)

* A kernel-checked proof that `listing_invariant`'s bearer hypothesis **fails** for IB over S, so that a verdict change
  under RC1 there is not a counterexample to the theorem.
* A kernel-checked instance of `Spec.listing_changes_atom` or `Spec.emptySignature_agree` on this classification.
* A kernel-checked statement that the RC3 renaming carries `S.org` structural facts to `Sp.org` for the class blobs.
* A `semanticAnswer` statement for one reply through `Cascade.askCellScoped_reply` and `Cascade.ask_sound_polar`. Label it compiled if it uses `native_decide`.

## Stop rules

* Stop at the hard cap.
* Encoding errors in your Lean file are yours to fix. Never change N.
* An undiagnosed disagreement after 5 minutes is recorded as such, and you move on.

## Required outputs (in `$OUT`)

* `EXPECTATIONS.md` and `RESULTS.jsonl`.
* The independent method's source.
* `T5.lean` and its log.
* `RESULT.md` and `MEASURE.json` (with `"task": "T5"`).
