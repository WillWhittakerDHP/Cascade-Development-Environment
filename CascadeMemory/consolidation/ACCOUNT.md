# Before and after (CE-36)

Population: the successor tree as first assembled (commit `0c710500`, pinned in `population.json`) together
with the files added to it since from sources outside Git (CE-36 sources: 57 workspace-only files and 7 divergent alternate versions, added at 81f9af80):
831 research Lean files, against the tree now. Written declarations are those of files that compile; generated
declarations are not counted. Regenerate with `finder.py dump && account.py report --before baseline.declarations.json`.

| | before | now | change |
|---|---:|---:|---:|
| Lean files in the tree | 831 | 823 | -8 |
| lines | 250229 | 247230 | -2999 |
| written declarations, in the files that compiled before (kept or removed) | 16958 | 16283 | -675 |
| written declarations, in 5 files that compile only now | — | 243 | |
| digests carried by several declarations (a duplicate still to settle or a recorded coincidence) | 1215 | 733 | -482 |
| files that compile | 698 of 831 | 751 of 823 | |

Declarations by kind:

| kind | before | now | change |
|---|---:|---:|---:|
| abbrev | 248 | 242 | -6 |
| definition | 5360 | 5057 | -303 |
| inductive | 217 | 203 | -14 |
| instance | 176 | 146 | -30 |
| opaque | 6 | 6 | +0 |
| structure | 118 | 101 | -17 |
| theorem | 10833 | 10771 | -62 |

Files that compiled before and do not now: 0.

Names: 514 names declared before are declared nowhere now; 156 more are declared in fewer
files than before (copies under one name merged); 235 names are new (a characterization restated
against a survivor, or a renamed declaration). A deleted name is still written in 22
places in compiling files and 0 only in files that do not compile
(`account.names.json`, `still_written`).

Runs and engineers (`ledger/`):

| ledger | result |
|---|---|
| `lexicographer-1` | {"merged": 3} |
| `maintained` | {"merged": 6, "untouched": 1, "justified-difference": 2} |
| `research-copies-1` | {"declarations_deleted": 466, "families_merged": 406, "files_removed": 6} |
| `research-copies-2` | {"declarations_deleted": 139, "families_merged": 124, "files_removed": 2} |
| `research-copies-3` | {"declarations_deleted": 64, "families_merged": 64, "files_removed": 0} |
