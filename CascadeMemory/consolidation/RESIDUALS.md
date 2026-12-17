# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | blocked | foundation | justified-difference | left by the engine | merged in part | not examined | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| alias_definition | 0 | 0 | 0 | 0 | 9 | 2 | 0 | 0 | 11 |
| converse_implications | 0 | 0 | 2 | 0 | 1 | 1 | 0 | 0 | 4 |
| definitional_copy | 12 | 0 | 22 | 112 | 46 | 5 | 23 | 2 | 222 |
| definitional_copy_loose | 2 | 0 | 9 | 0 | 0 | 0 | 0 | 0 | 11 |
| duplicate_statement | 40 | 0 | 8 | 9 | 24 | 4 | 25 | 0 | 110 |
| duplicate_statement_loose | 1 | 3 | 1 | 0 | 1 | 3 | 0 | 1 | 10 |
| duplicate_statement_reordered | 0 | 5 | 10 | 0 | 0 | 4 | 0 | 0 | 19 |
| duplicate_statement_swapped | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| equivalence_proof | 0 | 1 | 81 | 0 | 9 | 3 | 0 | 0 | 94 |
| half_of_iff | 0 | 0 | 11 | 0 | 5 | 0 | 0 | 0 | 16 |
| relabelled_type | 0 | 0 | 11 | 0 | 0 | 7 | 0 | 0 | 18 |
| special_case | 3 | 5 | 9 | 0 | 2 | 2 | 0 | 0 | 21 |
| **all** | 58 | 14 | 164 | 121 | 98 | 31 | 48 | 3 | 537 |

Deleted declarations with a named survivor: 1972.

