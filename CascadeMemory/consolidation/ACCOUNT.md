# Before and after (CE-36)

Population: the successor tree as first assembled (commit `0c71050092f5`, pinned in `population.json`) together
with the files added to it since from sources outside Git (CE-36 sources: 57 workspace-only files and 7 divergent alternate versions, added at 81f9af80):
831 research Lean files, against the tree now. Written declarations are those of files that compile; generated
declarations are not counted. Regenerate with `finder.py dump && account.py report --before baseline.declarations.json`.

| | before | now | change |
|---|---:|---:|---:|
| Lean files in the tree | 831 | 796 | -35 |
| lines | 250229 | 240419 | -9810 |
| written declarations, in the files that compiled before (kept or removed) | 16958 | 15251 | -1707 |
| written declarations, in 11 files that compile only now | — | 355 | |
| digests carried by several declarations (a duplicate still to settle or a recorded coincidence) | 1215 | 158 | -1057 |
| files that compile | 753 of 831 | 736 of 796 | |

Declarations by kind:

| kind | before | now | change |
|---|---:|---:|---:|
| abbrev | 248 | 219 | -29 |
| definition | 5360 | 4707 | -653 |
| inductive | 217 | 177 | -40 |
| instance | 176 | 134 | -42 |
| opaque | 6 | 6 | +0 |
| structure | 118 | 86 | -32 |
| theorem | 10833 | 10277 | -556 |

Files that compiled before and do not now: 0.
Fewer files compile because fewer exist: 29 files that held declarations were removed once those
declarations were merged into a survivor (`account.json`, `removed_that_held_declarations`).

Names: 1244 names declared before are declared nowhere now; 494 more are declared in fewer
files than before (copies under one name merged); 445 names are new (a characterization restated
against a survivor, or a renamed declaration). A deleted name is still written in 11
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
| `research-copies-1` | {"declarations_deleted": 466, "families_merged": 406, "files_removed": 6} |
| `research-copies-2` | {"declarations_deleted": 139, "families_merged": 124, "files_removed": 2} |
| `research-copies-3` | {"declarations_deleted": 64, "families_merged": 64, "files_removed": 0} |
| `research-copies-4` | {"declarations_deleted": 197, "families_merged": 187, "files_removed": 4} |
