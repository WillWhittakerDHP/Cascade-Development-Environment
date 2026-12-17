# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | blocked | foundation | justified-difference | left by the engine | merged in part | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| alias_definition | 0 | 0 | 0 | 0 | 9 | 0 | 0 | 9 |
| converse_implications | 0 | 0 | 2 | 0 | 2 | 0 | 0 | 4 |
| definitional_copy | 0 | 0 | 23 | 122 | 48 | 32 | 1 | 226 |
| definitional_copy_loose | 2 | 0 | 8 | 0 | 0 | 0 | 0 | 10 |
| duplicate_statement | 0 | 0 | 9 | 8 | 24 | 59 | 0 | 100 |
| duplicate_statement_loose | 1 | 3 | 1 | 0 | 1 | 0 | 1 | 7 |
| duplicate_statement_reordered | 0 | 5 | 14 | 0 | 0 | 0 | 0 | 19 |
| duplicate_statement_swapped | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 |
| equivalence_proof | 0 | 1 | 83 | 0 | 9 | 0 | 0 | 93 |
| half_of_iff | 0 | 0 | 11 | 0 | 5 | 2 | 0 | 18 |
| relabelled_type | 0 | 0 | 16 | 0 | 0 | 0 | 2 | 18 |
| special_case | 3 | 5 | 11 | 0 | 1 | 0 | 0 | 20 |
| **all** | 6 | 14 | 178 | 130 | 100 | 93 | 4 | 525 |

Deleted declarations with a named survivor: 2109.

