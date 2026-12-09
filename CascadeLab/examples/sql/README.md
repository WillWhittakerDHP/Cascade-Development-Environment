# SQL experiment examples (CE-12)

Run any of them from the repository root with the `lab` tool, e.g. `lab(args=["sql","run","CascadeLab/examples/sql/halves_delete.json"])`,
or locally with `CascadeLab/bin/cascadelab sql run CascadeLab/examples/sql/halves_delete.json`. Each declares its expectations, so exit 0
means every one was met.

| File | What it shows |
|---|---|
| `halves_insert.json` | A family of pairs over a one-point interface, stored whole or as its two halves. From {(0,0)}, inserting (1,1) makes the halves' join return four pairs. `sql explore` selects the ten initially agreeing families (the rectangles) and finds that separation. |
| `halves_delete.json` | Deleting (0,0) from the full rectangle. Recomputing the halves from the source keeps the projections right but not the pairs (3 against 4). Counted halves updated from the deletion request alone go wrong on states that don't contain the pair; counted halves given a supplied "actually removed" fact keep the projections exactly (exhaustive), and still don't determine the pairs. |
| `diagonal.json`, `crossed.json` | Situations for `--situation`: equal counted projections, different counted projections after deleting (0,0). Compare the two runs with `sql diff`. The rectangle's expectations fail on them by design. |
| `leftjoin.json` | Unmatched rows of a left join between two side sets, read as the side values the family does not realize. Under the inside identification they agree; with `--situation leftjoin_identification_fails.json` the identification fails and the verdict is `assumption_failed`, with the raw disagreement kept. A second reading of the NULL padding has no counterpart in the reference and is `not_compared`. |
| `cells.json` | Structure and cell equality are separate choices: one row against two, NULL against NULL, 1 against 1.0, a declared ordering, and an undeclared one. |

Your own experiments go in a workspace under `Research/SQL/<name>/` (the experiment, any custom code or prebuilt
database, and results), published with `workspace_publish`. The format is documented at the top of
`cascadelab/sql/core.py`; exploration at the top of `cascadelab/sql/explore.py`.
