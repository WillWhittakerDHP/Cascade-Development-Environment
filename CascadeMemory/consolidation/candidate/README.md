# The successor tree against the candidate foundation

Everything in this directory was produced on branch `claude/ce36-on-candidate` with the tools of the parent
directory, reading the **integration candidate** of the foundation and not an adopted release:

| | |
|---|---|
| foundation | `WillWhittakerDHP/Cascade` at `cdcd895dfac99505ea1ae8ad4123fd412a246802` (not adopted, not tagged) |
| foundation build id printed by the tools | `portable-f217d555d67b03c9bbfeadfa9cdc95b3aec02ed8860b7743fff4765e2510f5c3` |
| tree it started from | `3f20db4e7d11a533a0b0b1b6c1541d7270272406` (PR #463, which stays the path for release 1.0.1) |
| Lean | 4.36.0 |

The files one level up (`RESIDUALS.md`, `residuals.json`, `mapping.json`, `ACCOUNT.md`, `COVERAGE.md`, `index/`)
are still the ones made against release 1.0.1 at `3f20db4e`. They do not describe this branch's tree and were
left as they were, so that results for a foundation nobody has adopted stay apart from the account of the adopted
one. From this branch onward the tree builds against the candidate only.

## What is here

| file | what it holds |
|---|---|
| `build.json` | State of every module against the candidate; the first build of the unchanged tree (which files newly failed, with the first error, and which were blocked behind them); the files deleted since. |
| `foundation-diff.json` | Adopted declarations removed and added by the candidate, by name, and the definitions whose body changed under an unchanged type. |
| `RESIDUALS.md`, `residuals.json` | `account.py residuals` on the candidate dump: every family the finder reports, with where it stands. |
| `comparison.json` | The same against `../residuals.json` (1.0.1): families no longer reported, and ids that are new. |
| `families-106.json` | The 106 families the 1.0.1 account marked "merged on the foundation candidate", each as disappeared, shrunk or standing. |
| `uses.json`, `uses.py` | Research files that use the adopted walks, request syntax and verdict definitions, read from elaborated terms. |
| `callers/` | How the callers were moved: `batches.py` (every replacement, grouped by the adopted change it follows), `move_callers.py` (applies it and stops on any text it does not find), `moves.jsonl` (the replacements as applied). |

The ledger of this pass is `../ledger/s2-candidate.json`; its `outside_consumers` lists each adopted name the
candidate removed or reshaped, the research files that used it, and what they use now.

## Reading the numbers

- A family id is a digest of its members' statements. When the candidate changes a declaration that a family's
  members mention, the same members come back under a new id. `comparison.json` lists these; the ledger carries
  the earlier decision to the new id.
- `Inherited/A001/LiftAlgebra.lean` and `Inherited/A001/RegionRoute.lean` are pinned history and do not compile
  against the candidate (`Organization.Lift.comp` / `conv`, `Cascade.Abstraction.zoomRel`). Their declarations
  are therefore not read, and the sixteen "pinned history" families that paired them with their successor
  copies are absent from the candidate account. Nothing was merged there.
- The wording "merged on the foundation candidate, which is not adopted; this dump reads the released
  foundation" in `residuals.json` comes from `account.py` and is wrong for this dump, which reads the candidate.
  The four families so labelled are pairs the candidate keeps on purpose (see `families-106.json`).

## Running it again

```
export CASCADE_CONSOLIDATION_PORTABLE=1 CASCADE_FOUNDATION=<candidate checkout> \
       CASCADE_CONSOLIDATION_BUILD=<empty dir> CASCADE_CONSOLIDATION_DATA=<empty dir>
python3 CascadeMemory/consolidation/tree.py build -j 3 --quiet
python3 CascadeMemory/consolidation/finder.py dump -j 2
python3 CascadeMemory/consolidation/finder.py families
python3 CascadeMemory/consolidation/finder.py coverage
python3 CascadeMemory/consolidation/migrate.py plan
python3 CascadeMemory/consolidation/account.py residuals      # writes under $CASCADE_CONSOLIDATION_DATA/account
python3 CascadeMemory/consolidation/candidate/uses.py $CASCADE_CONSOLIDATION_DATA
```

After a further change of the foundation: build, read `build.json`-style differences against the last status,
add a batch to `callers/batches.py` per adopted change, and run `callers/move_callers.py <checkout> <batch>`.
`uses.json` says which files a change to the walks, the request syntax or the verdict definitions reaches.
