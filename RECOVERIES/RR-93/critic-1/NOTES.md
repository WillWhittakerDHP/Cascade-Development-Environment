# RR-93 critic-1 — Notes

Status: **complete** (every K₀ item has a verdict; context was not compacted).

Workspace `rr93-critic`, created informally (no commission or participant), defaults: Cascade 1.0.1,
build `1.0.1+lean4.36.0`. Output is under `RECOVERIES/RR-93/critic-1/`: `FIDELITY.md`,
`FidelityChecks.lean`, this file. I used only Cascade Lab tools. I made no research-memory writes,
did not publish, and did not edit RR-92's files. I read no workspace other than `rr92-recovery` and my own.

## Method

1. I read RR-92's `NOTES.md`, `K1.md` and all 25 K₀ records.
2. I read the sources at 1.0.1: Book I §8 in full (`BOOK/BookI.md` ~779–846), Book I §14.1–14.5 and
   their map, and the whole of `LEAN/Cascade/Answer/Readings.lean`.
3. I used `inspect_definition` on every cited declaration outside `Readings.lean`: `Supply.missing_not_union`,
   `meaning_change_not_restriction`, `Field.Determined`, `AgreeOn.possible_iff`/`forced_iff`,
   `crSpace`, `ConsEquiv`, `crSpace_agreeOn`, the four `*_repackage` theorems,
   `slotAdequacy_repackage`, `RepackageAgree`, `supply_congr`, `slotAdequacy_supply_congr`,
   `Needed`, `SuppliedRelative`, `CRAdequate`, `CRInvariant`, `jVerdict_eq`, `exists_adequate_iff`,
   `jVerdict_of_adequate`, and `stratum_insensitive`. I also inspected these, which are not cited but bear on the claims:
   `slotAdequacy`, `contestedAns`, `possibleB_iff`, `wf`, and `JointPotentialDemo.malformed_written_form`.
4. I ran `trace_dependencies` (used_by) on `Space.contested` to check K0-05's downstream-use statement.
5. For relations to existing records, I used `research_get` on `n-oq-joint-adequacy-cost`, `n-oq-non-slot-needs`,
   `n-obl-supply` and `n-oq-contract-relative-essentiality`. For the K₁ boundary, I used `research_get` on `exists-forall-extensions-and-absence` and
   `a07-expanded-supply` (claim), plus one `research_search`.
6. Where a claim's wording went beyond a cited statement, I wrote a Lean check
   (`FidelityChecks.lean`, 17 declarations, one `lean_check`, ok, standard axioms only).
7. Judgement standard: the `research_schema` rule for *formal* (claim **as stated** established by
   the referenced declarations). An example description that follows by unfolding a cited
   definition was accepted after checking. A claim that needs an uncited lemma or hypothesis, or that is false as
   worded, is an error. A relation must have its stated link in its cited source. Relation-*type* quibbles
   where the cited source does state a link (`depends_on` used for motivation) are noted but not
   counted, because the schema does not define the relation types precisely enough to rule on them.

## Judgement calls a second reviewer might decide differently

- **K0-21** was counted as an error because the procedure clause relies on `possibleB_iff`/`forcedB_iff` and
  `pres.struct = true`. A lenient reading would treat that sentence as significance, not as claim.
- **K0-15**: I read the Book's "each inclusion is strict" as being about the three kinds of reading.
  Either way, the record's title asserts strictness for every observation, and that is false (constant π).
- **K0-25 / K0-03**: `depends_on` relations whose cited text supports only motivation. Not counted.
  If relation types are held strictly, those two items would become *corrected*, and the error rate would be 6/25.
- **K0-24**: the title's "nor any response" compresses the procedural hypotheses. Not counted. I did not
  check whether `declsOK` can change when an unneeded supply changes.

## Tool calls

Approximately 50: about 25 reading calls (`file_read`/`file_list`/`source_read`/`source_list`), about 25
`inspect_definition`, 1 `trace_dependencies`, 5 research-memory reads or searches, 1 `research_schema`,
1 `lean_check`, 3 writes, and 1 `workspace_create`.
