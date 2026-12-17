# Before and after (CE-36)

Population: the successor tree as first assembled (commit `0c71050092f5`: 767 research Lean files, pinned in
`population.json`) against the tree now. Written declarations are those of files that compile; generated
declarations are not counted. Regenerate with `finder.py dump && account.py report --before baseline.declarations.json`.

| | before | now | change |
|---|---:|---:|---:|
| Lean files in the tree | 767 | 759 | -8 |
| lines | 236442 | 233454 | -2988 |
| written declarations, in the files that compiled before (kept or removed) | 15694 | 15026 | -668 |
| written declarations, in 5 files that compile only now | — | 243 | |
| digests carried by several declarations (a duplicate still to settle or a recorded coincidence) | 930 | 431 | -499 |
| files that compile | 698 of 767 | 695 of 759 | |

Declarations by kind:

| kind | before | now | change |
|---|---:|---:|---:|
| abbrev | 233 | 227 | -6 |
| definition | 4962 | 4661 | -301 |
| inductive | 196 | 182 | -14 |
| instance | 168 | 138 | -30 |
| opaque | 4 | 4 | +0 |
| structure | 106 | 89 | -17 |
| theorem | 10025 | 9968 | -57 |

Files that compiled before and do not now: 0.

Names: 512 names declared before are declared nowhere now; 149 more are declared in fewer
files than before (copies under one name merged); 233 names are new (a characterization restated
against a survivor, or a renamed declaration). A deleted name is still written in 22
places in compiling files and 0 only in files that do not compile
(`account.names.json`, `still_written`).

Runs and engineers (`ledger/`):

| ledger | result |
|---|---|
| `research-copies-1` | {"declarations_deleted": 466, "families_merged": 406, "files_removed": 6} |
| `research-copies-2` | {"declarations_deleted": 139, "families_merged": 124, "files_removed": 2} |
| `research-copies-3` | {"declarations_deleted": 64, "families_merged": 64, "files_removed": 0} |
