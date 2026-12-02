# Gen 9 follow-up · Planning passages and unopened archives

Will wants to know whether these sources contain any opportunity, obligation, idea, or provisional plan for a later book that the first recovery missed or misrepresented. Use the Gen 9 folder on Will’s Mac as a read-only source. The first recovery identified 287 items. Its 111 staged records already have destinations in the reconciled Research Register. Start from that work.

## What to read

1. Read `sources/planning/Post_ASI_Pre_Gen9_Plan.md` lines 163–598 in full, with the adjoining paragraphs. The first pass sampled headings and bold theses here. Look especially for what Will proposed, why he proposed it, what he left undecided, and what later writers added.
2. Finish the substantive planning passages that the [later-books coverage note](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/cea985d0b9ab17075c0abd266d73eba9daf8d266/RESEARCH/gen9-recovery/recovery/D_LaterBooks.md) identifies as sampled or truncated. These include the consumer-capability baseline and the long Book IV source-and-reuse table rows. Follow other references from those passages only as far as needed to recover or distinguish a concrete idea.
3. Account for the ten unopened ZIPs identified in [the original return, §1](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/cea985d0b9ab17075c0abd266d73eba9daf8d266/RESEARCH/gen9-recovery/README.md). These comprise five earlier returns under `Claude outputs/`, the launch package, the Setup01 return, and three Governor assessments under `commissions/InferenceCoverageSystem01/basis/assessments/`. Inspect each archive’s contents. Read unique substantive notes, directives, assessments, proof sketches and open questions. A matching filename alone is insufficient to dismiss a duplicate. If a file is missing or unreadable, identify it and finish the others.

## How to use the findings

Fetch the register before editing. If [PR #5](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/5) is merged, start a fresh branch from current `main`. If it is open, branch from its current head and target that branch for the follow-up diff. The reconciled snapshot is `8f8009e05fd2a922141073b4885628d9220fc588`. If #5 closed unmerged, use that snapshot to account for the existing intake and report the branch situation. Read `RESEARCH/README.md` and search all record statuses, including retired records.

You may amend the corresponding register entry directly on your working branch. Add an entry when the idea has no home. Preserve a tentative or competing formulation as such. For an obligation, identify the claim that needs it. For a changed attribution or disposition, give the source and say what it changes. A later correction takes precedence over an earlier paraphrase. If a source adds a meaningful qualification to an existing record, retain it even when it adds no new ID. Capture any relevant paper or Lean result at its demonstrated scope. Further proof development and changes to canonical books are separate work.

Keep exact local source anchors in the private return: relative path, section or lines, and archive member where applicable. The repository is public. Apply Will’s publication instruction in the launch message. Keep raw archives, private exchanges, case material, descriptive case names, draw/exposure information and ledger data out of public files, logs and PR text.

## Return to Will

Lead with what this pass **added or changed**, especially in Will’s own ideas and plans for later books. Give the affected register IDs and a short account of the planning passages and all ten archives: which contributed something, which repeated known material, and which remain unread. Where the material warrants no edits, say so and give the evidence. Run `python3 scripts/research-register.py check` and `python3 -I -B RESEARCH/tests/register_selftest.py` if you edit records. Deliver any authorized public edits in a draft PR and any private-only findings directly to Will. Finish when these identified gaps are accounted for.
