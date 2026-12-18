# Before and after (CE-36)

Population: the successor tree as first assembled (commit `0c71050092f5`, pinned in `population.json`) together
with the files added to it since from sources outside Git (CE-36 sources: 57 workspace-only files and 7 divergent alternate versions, added at 81f9af80):
831 research Lean files, against the tree now. Written declarations are those of files that compile; generated
declarations are not counted. Regenerate with `finder.py dump && account.py report --before baseline.declarations.json`.

| | before | now | change |
|---|---:|---:|---:|
| Lean files in the tree | 831 | 807 | -24 |
| lines | 250229 | 242287 | -7942 |
| written declarations, in the files that compiled before (kept or removed) | 16958 | 14921 | -2037 |
| written declarations, in 43 files that compile only now | — | 972 | |
| digests carried by several declarations (a duplicate still to settle or a recorded coincidence) | 1215 | 122 | -1093 |
| files that compile | 753 of 831 | 765 of 807 | |

Declarations by kind:

| kind | before | now | change |
|---|---:|---:|---:|
| abbrev | 248 | 231 | -17 |
| definition | 5360 | 4728 | -632 |
| inductive | 217 | 185 | -32 |
| instance | 176 | 136 | -40 |
| opaque | 6 | 6 | +0 |
| structure | 118 | 95 | -23 |
| theorem | 10833 | 10512 | -321 |

Files that compiled before and do not now: 0.
Fewer files compile because fewer exist: 33 files that held declarations were removed once those
declarations were merged into a survivor (`account.json`, `removed_that_held_declarations`).

Names: 1648 names declared before are declared nowhere now; 494 more are declared in fewer
files than before (copies under one name merged); 1136 names are new (a characterization restated
against a survivor, or a renamed declaration). A deleted name is still written in 10
places in compiling files and 0 only in files that do not compile
(`account.names.json`, `still_written`).

Runs and engineers (`ledger/`):

| ledger | result |
|---|---|
| `alt` | {"merged": 16, "blocked": 1, "justified-difference": 2} |
| `c1` | {"justified-difference": 14, "merged": 11} |
| `c2` | {"merged": 39, "untouched": 1, "justified-difference": 3} |
| `c3` | {"merged": 49, "justified-difference": 53, "blocked": 2, "untouched": 4} |
| `foundation` | {"merged": 87, "justified-difference": 85} |
| `lead` | {"merged": 4, "justified-difference": 6, "untouched": 2} |
| `lexicographer-1` | {"merged": 3} |
| `m1` | {"merged": 78, "blocked": 43, "justified-difference": 21} |
| `m2-engine-1` | {"declarations_deleted": 37, "families_merged": 19, "files_removed": 0} |
| `m2` | {"merged": 59, "justified-difference": 20, "blocked": 3, "untouched": 1} |
| `m3` | {"merged": 57, "justified-difference": 30, "blocked": 6, "untouched": 2} |
| `m4-engine-1` | {"declarations_deleted": 0, "families_merged": 0, "files_removed": 0} |
| `m4` | {"merged": 99, "justified-difference": 15, "blocked": 10} |
| `m5` | {"merged": 88, "justified-difference": 15, "blocked": 10} |
| `m6` | {"merged": 90, "justified-difference": 12, "blocked": 2} |
| `maintained` | {"merged": 10, "untouched": 1, "justified-difference": 2} |
| `p2-foundation` | {"justified-difference": 65, "merged": 33, "untouched": 8} |
| `p2-lead-hand` | {"merged": 1, "justified-difference": 4} |
| `p2-lead` | {"declarations_deleted": 2, "families_merged": 2, "files_removed": 0} |
| `p2-r1` | {"merged": 19, "justified-difference": 27, "already-done": 4, "untouched": 1, "needs-foundation": 2} |
| `p2-r2` | {"needs-foundation": 2, "merged": 16, "already-done": 2, "justified-difference": 20} |
| `p2-r3` | {"merged": 18, "already-done": 3, "untouched": 3, "needs-foundation": 1, "justified-difference": 36} |
| `p2-r4` | {"merged": 16, "justified-difference": 20, "needs-foundation": 1, "already-done": 3, "untouched": 1} |
| `p2-x` | {"merged": 22, "needs-foundation": 1, "untouched": 1} |
| `research-copies-1` | {"declarations_deleted": 466, "families_merged": 406, "files_removed": 6} |
| `research-copies-2` | {"declarations_deleted": 139, "families_merged": 124, "files_removed": 2} |
| `research-copies-3` | {"declarations_deleted": 64, "families_merged": 64, "files_removed": 0} |
| `research-copies-4` | {"declarations_deleted": 197, "families_merged": 187, "files_removed": 4} |
| `s2-candidate` | {"merged": 25, "justified-difference": 14} |
| `s2-cov-1` | {"declarations_deleted": 43, "families_merged": 43, "files_removed": 2} |
| `s2-coverage` | {"merged": 82, "justified-difference": 11, "already-done": 1} |
| `s2-f-syntax` | {"merged": 3, "blocked": 1} |
| `s2-f-verdict` | {"merged": 6, "merged (bodies); names retained by the lead's decision": 1, "justified-difference": 2} |
| `s2-f-walks` | {"merged": 3} |
| `s2-lead-candidate` | {"justified-difference": 4} |
| `s2-partials` | {"already-done": 3, "merged": 5, "justified-difference": 8, "needs-foundation": 3, "untouched": 2} |
