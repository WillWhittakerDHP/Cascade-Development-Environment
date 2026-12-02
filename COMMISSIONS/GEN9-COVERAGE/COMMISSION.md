# Gen 9 follow-up · Planning passages and unopened archives

Will wants to know whether these sources contain any opportunity, obligation, idea, or provisional plan for a later book that the first recovery missed or misrepresented. Use the Gen 9 folder on Will’s Mac as a read-only source. The first recovery identified 287 items. Its 111 staged records already have destinations in the reconciled Research Register. Start from that work.

## What to read

1. Read `sources/planning/Post_ASI_Pre_Gen9_Plan.md` lines 163–598 in full, with the adjoining paragraphs. The first pass sampled headings and bold theses here. Look especially for what Will proposed, why he proposed it, what he left undecided, and what later writers added.
2. Finish the substantive planning passages that the [later-books coverage note](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/cea985d0b9ab17075c0abd266d73eba9daf8d266/RESEARCH/gen9-recovery/recovery/D_LaterBooks.md) identifies as sampled or truncated. These include the consumer-capability baseline and the long Book IV source-and-reuse table rows. Follow other references from those passages only as far as needed to recover or distinguish a concrete idea.
3. Account for the ten unopened ZIPs identified in [the original return, §1](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/cea985d0b9ab17075c0abd266d73eba9daf8d266/RESEARCH/gen9-recovery/README.md). These comprise five earlier returns under `Claude outputs/`, the launch package, the Setup01 return, and three Governor assessments under `commissions/InferenceCoverageSystem01/basis/assessments/`. Inspect each archive’s contents. Read unique substantive notes, directives, assessments, proof sketches and open questions. A matching filename alone is insufficient to dismiss a duplicate. If a file is missing or unreadable, identify it and finish the others.

## Where to work

Fetch the register before editing. If [PR #5](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/5) is merged, start a fresh branch from current `main`. If it is open, branch from its current head and target that branch for the follow-up diff. The reconciled snapshot is `8f8009e05fd2a922141073b4885628d9220fc588`. If #5 closed unmerged, use that snapshot to account for the existing intake and report the branch situation. Read `RESEARCH/README.md` and search all record statuses, including retired records.

## Register and publication

Will authorizes a public draft PR containing newly recovered mathematical findings from the Mac, including abstract mathematics, research ideas, later-book plans, register edits and Lean source. A finding may appear here for the first time. Use a source anchor that a future researcher can follow, such as a document and section, archive member, or Lean declaration. When an exact locator would disclose protected material, keep that locator in the private return and use a neutral reference in the public entry. Raw archives, private exchanges, case narratives or identifying details, case-module names, prior draws, exposure records and ledger data stay outside public files, logs and PR text.

Amend the existing record when a source adds a qualification, corrects an attribution, or changes a disposition. Add a record when the finding has no home. Preserve tentative proposals and competing formulations, especially Will’s reasons for the provisional later books. For an obligation, identify the claim that depends on it. Give later corrections precedence over earlier paraphrases.

## Paper proofs, historical Lean and new mathematics

Formalize recovered paper proofs in Lean and refactor relevant historical Lean to use the definitions and results of locked Books I–II Version N. Verify the foundation against its pinned archive SHA-256 `023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91`. Put the work in research modules outside the canonical source. Use CascadeLab to find existing declarations and consult the [previous recovery’s Lean work](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/cea985d0b9ab17075c0abd266d73eba9daf8d266/RESEARCH/gen9-recovery/lean) before re-proving a result. If N already proves the intended claim, cite the declaration and explain how its hypotheses and conclusion match the historical claim. Where the translation changes a premise, an interpretation or the conclusion, say exactly what changed.

Work out new mathematical questions that arise naturally from the recovery when the proof or counterexample is within reach. When a result needs a substantial new construction or an unresolved premise, record the precise surviving question in the register. Include what is established, the first obstruction and a useful next test. Link checked declarations to the affected entries. Keep historical conjectures, checked consequences of N, and proposed extensions distinguishable.

## Return to Will

Open a public draft PR for the register edits and research Lean. Run `python3 scripts/research-register.py check` and `python3 -I -B RESEARCH/tests/register_selftest.py` for register changes. For changed Lean, build the affected modules against pinned N and audit their axioms. Give the reproducible command and result, including any unchecked step or admitted premise.

Lead with what the recovered material **adds or changes**, especially in Will’s own thinking. Give the register IDs, the Lean declarations established or reused, and the new mathematics still open. Account briefly for the sampled planning passages and each of the ten archives, including duplicates and unread sources. If the sources confirm the existing account, report that with its evidence. Finish when those gaps are accounted for and each consequential finding has a recorded outcome.
