# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | already-done | justified-difference | merged on the foundation candidate | needs-foundation | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|
| alias_definition | 1 | 0 | 8 | 0 | 0 | 0 | 9 |
| converse_implications | 0 | 3 | 2 | 0 | 0 | 0 | 5 |
| definitional_copy | 2 | 129 | 38 | 0 | 28 | 0 | 197 |
| definitional_copy_loose | 0 | 7 | 0 | 1 | 0 | 0 | 8 |
| duplicate_statement | 0 | 15 | 16 | 0 | 46 | 0 | 77 |
| duplicate_statement_loose | 1 | 1 | 4 | 1 | 0 | 0 | 7 |
| duplicate_statement_reordered | 0 | 13 | 2 | 1 | 0 | 0 | 16 |
| duplicate_statement_swapped | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| equivalence_proof | 0 | 51 | 19 | 0 | 0 | 3 | 73 |
| half_of_iff | 0 | 3 | 12 | 0 | 0 | 0 | 15 |
| relabelled_type | 0 | 15 | 0 | 0 | 0 | 2 | 17 |
| special_case | 0 | 16 | 4 | 0 | 0 | 0 | 20 |
| **all** | 4 | 253 | 106 | 3 | 74 | 5 | 445 |

Deleted declarations with a named survivor: 2504.

