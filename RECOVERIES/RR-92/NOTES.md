# RR-92 — Notes: retrospective recovery of Book I Chapter 8 (*Readings of an open parameter*)

Status: **complete** for the stated territory (not stopped by context compaction).

Foundation: Cascade 1.0.1, build `1.0.1+lean4.36.0` (server build `1.0.1+lean4.36.0-1657eb89fad5eb75`).
Workspace `rr92-recovery`, created informally (no commission, no participant), default base. All
output is under `RECOVERIES/RR-92/`:

- `K0/01…25-*.md` — 25 K₀ records;
- `K1.md` — 9 items; `N.md` — 10 items (N1–N9 in Lean, N10 argued); `D.md`; this file;
- `N/ReadingsRecovery.lean` — all new Lean (checked); `N/ReadingsBridge.lean` — empty stub (see
  difficulties).

Nothing was written to research memory; nothing was published; only Cascade Lab tools were used.

## Method

1. Read the whole of `Cascade.Answer.Readings` (source at 1.0.1), Book I Chapter 8 (lines ~783–850
   of `BOOK/BookI.md`), the two `Cascade.Supply` theorems (via `inspect_definition`),
   `Form.JointPotential` (module doc, `crSpace`, adequacy section, `AgreeOn.possible_iff/forced_iff`
   and their two uses), and Book I Chapter 14 §14.1–14.5 with its map.
2. Used `trace_dependencies` (used_by) on `invariant_iff` and `contested` to find where the
   criterion is applied outside the module (`contested_nil_iff`, `listedContested_nil_iff`,
   `slotAdequacy_unresolved`, `listedAdequacy_unresolved`).
3. Searched research memory (`research_on`, `research_search`, `research_get`) for prior records on
   readings, invariance, possible/forced, supply and contracts. Relevant existing records found:
   `2026-12-04-b2a-supply-field-forcing` (RR-06), `2026-12-06-exists-forall-extensions-and-absence`
   and its dependency `2026-12-06-propositional-extensions-image-kernimage-sandwich`,
   `2026-12-04-a07-expanded-supply`, `2026-12-02-n-obl-supply`,
   `2026-12-02-n-live-s3-question-relative-fidelity-supplied`, `2026-12-01-n-oq-joint-adequacy-cost`,
   `2026-12-01-n-oq-contract-relative-essentiality`, `2026-12-01-n-oq-non-slot-needs`. No existing
   record cites any `Cascade.Answer.Readings` declaration or `missing_not_union` (search for the
   name returned nothing), confirming the territory is unrecovered.
4. Individuated K₀ by claim, then looked for structure the sources do not state (K₁), and proved
   what could be proved quickly in Lean (N).

## Individuation decisions (one line each)

- K0-01/K0-02: two separate records — they are independent reasons (union fails; restriction fails) for treating meaning as a parameter.
- K0-03: the reading-space *concept* gets its own `note` record because the Book uses it across §8 and Ch. 14 without a theorem about it.
- K0-04: promoted `possible_of_mem` + `mem_of_forced` (unnamed in the Book) into one "sandwich" claim; it is the structural core of the criterion.
- K0-05/06/07: the Book's single box split in three (contested, criterion, common field) because each is used separately downstream.
- K0-08/09: pointwise sufficiency and its strictness kept apart; the second carries the "pooling" content.
- K0-10: the vacuity remark has no declaration but is load-bearing for Ch. 14's `SuppliedRelative` hypothesis — own record, `argued`.
- K0-11, 13, 14: implication + strictness merged per comparison (one comparison, one record).
- K0-12: existence of fixed readings is a distinct limit, separate from K0-11.
- K0-15: the Book's unformalized link uniform ⇒ fixed gets an `argued` record; N supplies proofs without raising its grade.
- K0-17: `exEmpty` and `exShift_differ` merged as one stated limit (readings change emptiness and determined answers).
- K0-18: the `Verdict.ofPoss` injectivity lemma merged with its consequence `invariant_of_verdicts`.
- K0-19: `verdict_of_invariant` alone; the two verdict-case characterizations put in D (plumbing, and adjacent to the excluded "polar verdicts in general").
- K0-20 vs K0-21: `AgreeOn` lemmas split by what they preserve — outcomes (Readings module) vs the criterion's two pools (Form.JointPotential) — because the procedure needs the second.
- K0-22/23/24: Chapter 14 applications of `AgreeOn` split into semantic (equivalent lists), procedural (response), and supply-congruence; each is a distinct citable claim.
- K0-25: the Adequacy theorem included as the Book-designated application of the criterion ("Chapter 14 applies the criterion"); `stratum_insensitive` bundled because it sits in the same box.
- Example spaces are not separate records; each sits inside the separation it witnesses.

## Classification boundary cases

- K0-15 (uniform ⇒ fixed, strict): Book states it, so K₀ (argued), even though no Lean at 1.0.1 and the strictness witness in the library is degenerate. The non-degenerate witness is K1-02.
- K1-05 (bridge to RR-06): both theorems exist in sources, but no source relates them → K₁.
- K1-08 (extE/extA): the open question record invites exactly this instance but does not supply it → K₁.
- Relations to existing records placed in K₀ frontmatter only where an existing source already
  states the link (e.g. `n-obl-supply` cites `needed_supply`; `n-oq-joint-adequacy-cost` and
  `n-oq-contract-relative-essentiality` are Book §9.4/§14.5 items about the procedure and the
  needed standard). Relations to A07, RR-06, the extE/extA question and N live S3 are in K1.md.

## Difficulties

- `source_read` paths are `LEAN/...` and `BOOK/...` at 1.0.1, while `inspect_definition` reports
  URLs under `NATIVE/`; the first two path guesses failed.
- `Form/JointPotential.lean` exceeds the tool output limit; it was saved and searched locally.
- Research Lean files in a workspace cannot import each other (`import ReadingsRecovery` fails:
  unknown module prefix), so N7 was merged into the main file and `ReadingsBridge.lean` was left as
  an empty, checking stub (files cannot be deleted with the available tools).
- `fin_cases` is not available with only `Cascade.Answer.Readings` imported; replaced by `rcases`
  on `Fin` with `omega`. `Space.field_mem_iff` takes the space explicitly.
- RR-06's Lean lives in an experimental commit not in this workspace; N7 therefore restates the
  shape of `outputs` locally rather than importing `SupplyRecovery.fixed_image_exact_iff`. The
  identification of statements is argued, not checked.
- The territory boundary with Chapter 14 is fuzzy: "the Chapter 14 text that applies [the AgreeOn
  results]" is §14.4–14.5; I also included the §14.3 Adequacy theorem (K0-25) because Chapter 8's
  own text names it as its application. A reviewer may treat K0-25 as out of territory.

## Effort

Approximately 55 tool calls (about 10 Lean checks, ~45 reading, search and write calls) and roughly
1.5 hours of elapsed working time.
