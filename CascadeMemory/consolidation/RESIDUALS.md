# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | already-done | justified-difference | merged in part | merged on the foundation candidate | needs-foundation | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| alias_definition | 0 | 0 | 1 | 8 | 0 | 0 | 0 | 9 |
| converse_implications | 0 | 2 | 0 | 2 | 0 | 0 | 0 | 4 |
| definitional_copy | 0 | 121 | 5 | 38 | 0 | 28 | 0 | 192 |
| definitional_copy_loose | 0 | 5 | 3 | 0 | 0 | 0 | 0 | 8 |
| duplicate_statement | 0 | 14 | 0 | 16 | 0 | 46 | 0 | 76 |
| duplicate_statement_loose | 1 | 1 | 1 | 4 | 0 | 0 | 0 | 7 |
| duplicate_statement_reordered | 0 | 13 | 1 | 2 | 1 | 0 | 0 | 17 |
| duplicate_statement_swapped | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| equivalence_proof | 0 | 51 | 0 | 19 | 0 | 0 | 3 | 73 |
| half_of_iff | 0 | 2 | 0 | 12 | 0 | 0 | 0 | 14 |
| relabelled_type | 0 | 13 | 1 | 0 | 0 | 0 | 2 | 16 |
| special_case | 0 | 14 | 0 | 4 | 0 | 0 | 0 | 18 |
| **all** | 1 | 236 | 12 | 106 | 1 | 74 | 5 | 435 |

Deleted declarations with a named survivor: 2350.

