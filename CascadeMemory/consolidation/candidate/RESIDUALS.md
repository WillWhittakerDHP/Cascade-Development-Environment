# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | already-done | foundation | justified-difference | merged on the foundation candidate | needs-foundation | pinned history | untouched | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| converse_implications | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| definitional_copy | 0 | 0 | 128 | 0 | 0 | 25 | 0 | 153 |
| definitional_copy_loose | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 6 |
| duplicate_statement | 0 | 1 | 15 | 0 | 0 | 33 | 0 | 49 |
| duplicate_statement_loose | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 2 |
| duplicate_statement_reordered | 0 | 0 | 13 | 0 | 1 | 0 | 0 | 14 |
| equivalence_proof | 0 | 1 | 51 | 4 | 0 | 0 | 1 | 57 |
| half_of_iff | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| relabelled_type | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 15 |
| special_case | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 16 |
| **all** | 1 | 2 | 250 | 4 | 1 | 58 | 1 | 317 |

Deleted declarations with a named survivor: 2562.

