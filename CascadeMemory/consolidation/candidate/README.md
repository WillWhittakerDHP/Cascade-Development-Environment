# The successor tree against the candidate foundation

Everything in this directory was produced on branch `claude/ce36-on-candidate` with the tools of the parent
directory, reading the **integration candidate** of the foundation and not an adopted release:

| | |
|---|---|
| foundation | `WillWhittakerDHP/Cascade` at `75d6f44378cd80608e25fe5ccaa418c00b6d8323` (branch `claude/ce36-integration`; not adopted, not tagged): `cdcd895d` with the shared walks, the common syntax, one verdict of an answer set, `Language.subsets` as `List.sublists'`, the relaxed section adopted and `TwoLoops.struct_P` deleted |
| foundation build id printed by the tools | `portable-2ddee9377aa336fcd7866c4ee1d4f35a5c0d49d7bf56d42306217d668e781ba9` |
| tree | this branch: the second round's head `89a16354` merged with PR #463 at `a83548d57ae13d3ea9997f5601fd029d7f67a269` (which stays the path for release 1.0.1), callers moved |
| Lean | 4.36.0 |

The first round read the candidate at `cdcd895dfac99505ea1ae8ad4123fd412a246802` (build id
`portable-f217d555d67b03c9bbfeadfa9cdc95b3aec02ed8860b7743fff4765e2510f5c3`) on the tree `3f20db4e`; its files
are this directory at commit `2d4cc5b3`. The second round read it at `ac904a063afe1d0a2a0368c5d5a9343503c33a38`
(build id `portable-fc6ba8f61e8adb7c7b658981bf8d318d2bc67e264c4f56724a836f8b4254ceb3`) on the tree `0f04f9f1`;
its files are this directory at commit `89a16354`.

The files one level up (`RESIDUALS.md`, `residuals.json`, `mapping.json`, `ACCOUNT.md`, `COVERAGE.md`, `index/`)
are the ones made against release 1.0.1. They do not describe this branch's tree and were left as they were, so
that results for a foundation nobody has adopted stay apart from the account of the adopted one. On this branch
the tree builds against the candidate only.

## What is here

| file | what it holds |
|---|---|
| `build.json` | State of every module against the candidate, beside the same tree on release 1.0.1; the first build before any caller was moved (which files newly failed, with the first error, and which were blocked behind them). |
| `foundation-diff.json` | Adopted declarations removed and added by the candidate, by name, and the definitions whose body changed under an unchanged type. |
| `RESIDUALS.md`, `residuals.json` | `account.py residuals` on the candidate dump: every family the finder reports, with where it stands. |
| `comparison.json` | The same against `../residuals.json` (1.0.1) and against the previous pinned candidate run: families no longer reported, ids that are new, and standings that changed. |
| `families-candidate.json` | The families the 1.0.1 account marks "merged on the foundation candidate", each as disappeared, shrunk or standing. |
| `uses.json`, `uses.py` | Research files that use the adopted walks, request syntax and verdict definitions, read from elaborated terms. |
| `pin.py` | Writes `build.json`, `comparison.json`, `families-candidate.json` and `foundation-diff.json` and copies the account, from one finished run of the tools. |
| `callers/` | How the callers were moved: `batches.py` (first round, on `3f20db4e` for `cdcd895d`) and `batches2.py` (second round, on `0f04f9f1` for `ac904a06`) and `batches3.py` (third round, on `d927a78b` for `75d6f443`), every replacement grouped by the adopted change it follows; `move_callers.py` (applies a batch file and stops on any text it does not find); `moves.jsonl`, `moves2.jsonl`, `moves3.jsonl` (the replacements as applied). |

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
  The four families so labelled are pairs the candidate keeps on purpose (see `families-candidate.json`).
- One family reads `blocked` (E-e609d0f3bbcc0470, `coarsestStableRefinement` and `omegaApprox` of
  `COMMISSIONS/LIB-P01/CascadeCompanion/Refinement.lean`). The 1.0.1 account keeps the pair as a justified
  difference (specification and computation) with a Mathlib lead "not done"; `ledger/s2-f-verdict.json` then
  records that lead as blocked for the foundation, because both members are research files. Nothing was changed
  in that file on this branch: the standing is the ledgers', and the restatement of the definition through
  `OrderHom.gfp` is open.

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
python3 CascadeMemory/consolidation/candidate/uses.py $CASCADE_CONSOLIDATION_DATA --json CascadeMemory/consolidation/candidate/uses.json
python3 CascadeMemory/consolidation/candidate/pin.py --help
```

To reproduce the tree: on `3f20db4e`, run `callers/move_callers.py <checkout>` and delete the four files listed at
the end of `callers/batches.py` (this gives the first round's tree); merge PR #463 at `f53ecb8b`; run
`callers/move_callers.py <checkout> callers/batches2.py` (the second round's tree); merge PR #463 at `a83548d5`
and add `ledger/s2-f-verdict.json` (commit `d927a78b`); run `callers/move_callers.py <checkout> callers/batches3.py`.

After a further change of the foundation: build; read the difference from the last status (`pin.py` writes it
into `build.json`); add a batch file per adopted change and run `callers/move_callers.py <checkout> <batch>`;
rerun the tools and `pin.py`. `uses.json` says which files a change to the walks, the request syntax or the
verdict definitions reaches.
