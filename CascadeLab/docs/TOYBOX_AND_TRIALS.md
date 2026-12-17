# The Toy Box and implementation trials

Two Lab tracks, told apart by purpose, not size. Either can hold a five-minute experiment or years of maintained work.

| | **Toy Box** (`cascadelab toy`) | **Implementation trials** (`cascadelab trial`) |
|---|---|---|
| for | developing mathematical understanding | developing working machinery that implements mathematics |
| who | A, B and C investigators, D | D, and anyone building a tool |
| holds | small databases, functions, generators, comparators, their witnesses | versioned rival alternatives of one capability, a reference, a demand, workloads, regressions, grounds |
| paperwork | none for scratch work; `toy keep` only when a run supports a claim | a `TRIAL.json`; every run recorded with digests |
| lives | anywhere; retained runs in `Research/Toys/<name>/` | maintained: `CascadeLab/trials/<capability>/`; your own: `Research/Trials/<capability>/` |

Run everything from the repository root (on the server: the `lab` tool, e.g. `lab(args=["toy"])`).

## Toy Box

```sh
cascadelab toy                                            # the entrance: what to try
cascadelab sql run CascadeLab/examples/sql/halves_delete.json --situation CascadeLab/examples/sql/crossed.json --out crossed.json
cascadelab toy determine CascadeLab/examples/toybox/counts_after_delete.json   # what this evidence determines
cascadelab toy witness crossed.json --compare "counts whole~counted-requested"  # first disagreement, raw rows
cascadelab toy keep CascadeLab/examples/sql/halves_delete.json crossed.json --name my-claim \
    --claim "..." --interpretation "..." --by lead          # retain, only when a run supports a claim
cascadelab toy reinterpret Research/Toys/my-claim --by critic-1 --text "another reading"
```

- `toy determine` enumerates every situation over a small declared set of rows, keeps those consistent with the
  evidence, and reports for each target a **determination** (one value) or **exact alternatives** (each with a
  witness situation). With `find` it returns a **witness** acceptable to *your* check, a **certified obstruction**
  (every situation examined), or **stopped** (budget ran out: never read as an obstruction).
- `toy keep` copies the inputs verbatim with digests, plus the raw result (which already carries access, steps,
  versions, raw observations, errors and comparisons), under a behaviour digest. Interpretations go to
  `INTERPRETATIONS.jsonl` and never change the behaviour; another reader adds a different one with `toy reinterpret`.
- Sealed and protected material: `toy keep` refuses reader packets, bank snapshots and the bank companion (the same
  markers `workspace_publish` refuses). Cite a draw by its request id instead.

## Implementation trials

```sh
cascadelab trial list                                     # every trial, with active and retired versions
cascadelab trial show counts-under-deletion               # manifest, lineage, status, evidence, tradeoffs, limits
cascadelab trial run counts-under-deletion [--alt fn-rows@1] [--workload crossed]
cascadelab trial status counts-under-deletion             # current verdicts; stale ones say which digest changed
cascadelab trial replay CascadeLab/trials/counts-under-deletion/runs/<run>.json
cascadelab trial branch counts-under-deletion fn-rows@1 [--as NEW] [--demand D] [--note TEXT]
cascadelab trial retire counts-under-deletion counts-only@1 --reason TEXT --by WHO
cascadelab trial witness RUN.json                         # minimal failing input + the disputed promise
cascadelab trial regress counts-under-deletion WITNESS.json --as NAME
cascadelab trial grounds counts-under-deletion [--check] [--accept ID --by WHO]
cascadelab trial find TERM                                # search manifests, witnesses, regressions, run names
cascadelab trial new NAME                                 # scaffold Research/Trials/NAME/
```

**A trial is its directory.** `TRIAL.json` (format at the top of `cascadelab/trial.py`) names:

- **demands**: statement, lawful inputs, what the method may read, operations, promised continuations, the query,
  and the success criterion (`equal` to the reference; `check`: a caller-supplied function accepts the witness, so
  different witnesses can all pass; `kind`). An optional `precondition` narrows the lawful inputs; a workload that
  breaks it is `not_applicable` for that demand, never a pass.
- **reference**: explicit finite semantics, independent of the alternatives. It judges; it is not an alternative.
- **alternatives**: each version is its own file and is never edited once a run cites it. Change one with
  `trial branch` (records `inherits`); keep rivals side by side; `trial retire` keeps files and runs replayable.
  A version may record what `changed` when a result gets easier: evidence, demand, access, representation,
  procedure or resources.
- **workloads** and **regressions**: a workload may reuse a Lab fixture by reference
  (`"initial": {"situation": "../../../examples/sql/crossed.json"}`); `trial regress` brings a witness back.
- **grounds**: evidence specific to an alternative (e.g. a Lean proof about a model of its updater). It imports the
  theory; the theory never imports it. It does not verify the executable code.
- **tradeoffs, limits, costs, rebuild**: kept current by whoever changes the trial.

**What a verdict means.** Each run records the digests of the demand entry, the alternative file, the reference,
the workload (and fixture), the trial's support code (reference, check and what they load), the Lab code that runs
and judges, and the effective limits and timeout. `trial status` reports a verdict only when every key matches the
current files and the workload's own limits with the default timeout (runs with `--limits` or `--timeout`
overrides are kept as variants, never as the current verdict); otherwise the row is `stale` with the keys that
changed. `trial run` exits 0 only when every run passed or was not applicable. So a changed demand, reference
or alternative can never inherit an earlier pass. A `stopped` outcome is `inconclusive`; an obstruction counts only
with a certificate of exhaustive search over the declared domain.

**Access and limits.** The runner starts each alternative in its own process and passes it only the initial state
and limits (once), then each operation, then the query name: no reference, no demand, no source after loading.
Enforced: what is passed, a wall-clock timeout (reported as `stopped`), the SQLite authorizer for SQL alternatives.
Assumed: that an alternative does not read files on its own (the server's job sandbox confines it to the workspace)
and honours its own search budget. Costs in runs are observations on one machine, not bounds.

## Formats at a glance

A **python alternative** (and the reference) is a file with
`make(initial, limits) -> state`, `apply(state, op) -> state`, `observe(state, query) -> outcome`, and optionally
`size(state) -> int`. The reference may add `lawful(precondition, state, op) -> bool`. Outcomes are JSON objects
with a `kind` (`cascadelab/outcomes.py`), e.g. `{"kind": "determination", "value": [[0, 1], [1, 1]]}`.

A **SQL alternative** is `NAME.sql.json`:

```json
{"ddl": "CREATE TABLE g(x INTEGER NOT NULL, y INTEGER NOT NULL, PRIMARY KEY (x, y)) STRICT;",
 "load": {"sql": "INSERT INTO g(x, y) VALUES (?, ?)"},
 "ops": {"delete": "DELETE FROM g WHERE x = ? AND y = ?"},
 "observe": {"counts": "SELECT x, COUNT(*) FROM g GROUP BY x ORDER BY x"},
 "outcome": "determination"}
```

A **workload** is a file listed under `workloads` in TRIAL.json (add it there by hand; `trial regress` does it
for witnesses):

```json
{"schema": "CASCADELAB-TRIAL-WORKLOAD-1", "note": "what it exercises",
 "initial": [[0, 0], [1, 1]]  or  {"situation": "../../../examples/sql/diagonal.json", "relation": "G"},
 "ops": [["delete", 0, 0], ["delete", 0, 0]], "limits": {"budget": 100}}
```

A demand stated relative to another names it with `"extends"`: changing the parent's text then makes the child's
verdicts stale too. Version files are immutable by convention, not by lock: editing a cited file shows every run of
it as `stale` with `changed: ["alternative"]`; make a new version with `trial branch` instead. A run that can no
longer be replayed here (its demand or files changed) records its `git_head`: replay it in a workspace created
from that commit.

To add an operation (say, insertion), change the reference and the demand first (a new demand, or a new version of
the reference with every affected verdict going stale), then branch the alternatives that should support it.

## Connecting the tracks

- A toy fixture is reused by reference in a trial workload (both acceptance workloads use `examples/sql/*.json`).
- A trial failure reduces to a toy: `trial witness` gives the smallest initial state and operation prefix on which
  the alternative still diverges, with the disputed promise. That witness is toy-sized input for `toy determine`
  or `sql run`, and `trial regress` brings it back as a regression for every version.
- The judging apparatus (reference, check, demand, runner) is kept apart from the alternatives being judged.

## Where things go

- General mathematical claims, algorithms, lower bounds, correctness results: CascadeResearch cards and buildable
  theory. A trial cites them (`grounds`, `limits`); it never replaces them.
- Engineering evidence (runs, witnesses, regressions, costs): the trial directory and Git. No research card is
  needed per implementation or benchmark; `trial show` and `trial find` are the search.
- A mathematical discrepancy found by a trial returns as its witness (`trial witness`): the minimal input, both
  outcomes and the disputed promise, ready to record or hand to a Critic.

## Succession

Everything a successor needs is in the trial directory and Git: start with `trial list`, `trial show`, then
`trial status` and `trial replay` on a saved run. Nothing depends on an author's conversation; after a compaction
stop, a fresh session resumes from these files.
