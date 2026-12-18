# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | already-done | foundation | justified-difference | merged in part | merged on the foundation candidate | needs-foundation | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| converse_implications | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| definitional_copy | 0 | 0 | 120 | 3 | 0 | 0 | 25 | 0 | 148 |
| definitional_copy_loose | 0 | 0 | 5 | 1 | 0 | 0 | 0 | 0 | 6 |
| duplicate_statement | 0 | 1 | 14 | 0 | 0 | 0 | 33 | 0 | 48 |
| duplicate_statement_loose | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 2 |
| duplicate_statement_reordered | 0 | 0 | 13 | 1 | 0 | 1 | 0 | 0 | 15 |
| equivalence_proof | 0 | 1 | 52 | 0 | 4 | 0 | 0 | 3 | 60 |
| half_of_iff | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 2 |
| relabelled_type | 0 | 0 | 13 | 1 | 0 | 0 | 0 | 2 | 16 |
| special_case | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 0 | 14 |
| **all** | 1 | 2 | 235 | 6 | 4 | 1 | 58 | 5 | 312 |

Deleted declarations with a named survivor: 2368.

