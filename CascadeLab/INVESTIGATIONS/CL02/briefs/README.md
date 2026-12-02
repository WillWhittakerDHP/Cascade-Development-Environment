# Sealed investigation briefs, round 2: paired evaluation over Cascade Version N

Frozen at **2026-12-01T15:04:16Z** (UTC, from `date -u`). Written by an independent brief author who had no access to the toolkit
under evaluation. Integrity: run `sha256sum -c SHA256SUMS` in this directory.

Both arms get the same briefs, budgets, acceptance criteria and measurement rules. The tasks are new. They share
no model, input or question with round 1 (T1–T3), so no round-1 solution can be replayed.

| file | kind | task | target | hard cap |
|---|---|---|---|---|
| `P0_practice.md` | onboarding (counted separately, not compared) | Book I polar questions through N's CLI on a two-description input, one independent check, one adverse control | ≤ 15 min | 20 min |
| `T4_BookI.md` | Book I | Polar and `which` questions over an *interpreted organization*: a partitioned house with a separate shed, blob edges, definitional laws and three report policies. Three representation changes (collapsing orthogonal components, refining an atomic blob, inlining laws), each with a stated hypothesis. Checked against an independent enumerator that has its own organization evaluator. | 20–30 min | 40 min |
| `T5_BookII.md` | Book II | A classification of fixtures under three perspectives, turned into a cell organization by N's generator and asked through `Cascade.askCellScoped`. Verdicts and listing markers are checked by an independent reading of Book II §3.2–3.3. Covers listing extension, cell-number versus class-conjunction readings, and reordering of perspectives. A kernel-checked instance of listing invariance is required. | 20–30 min | 40 min |
| `T6_transfer.md` | unfamiliar transfer | A nondeterministic buffer with a jam state and silent events, seen by two observers under rival record semantics (separate, merged, timed). Asks what the records determine, and where the pair of records knows more than the intersection of what each observer knows alone. Two independently organized methods. A timed-record witness is encoded as a Book I chain over N, and N's verdicts are checked in Lean. This task does **not** settle any Book III question. | 20–30 min | 40 min |

## Common rules (all tasks)

1. **N is read-only.** N is at `/home/claude/rt/work/N/NATIVE`: `README.md`, `BOOK/`, `LEAN/`. Do not modify, rebuild or
   write anywhere under it. It is already built.
   * Lean 4.35.0: `export PATH=/home/claude/rthome/toolchains/lean-4.35.0-linux/bin:$PATH`.
   * Checking a Lean file: `cd /home/claude/rt/work/N/NATIVE/LEAN && lake env lean /ABS/PATH/File.lean`. The file must live in your
     output directory.
   * CLI: `/home/claude/rt/work/N/NATIVE/LEAN/.lake/build/bin/cascade [--strict] [--reference] FILE.json …`. The JSON schema
     is in `LEAN/Cascade/Json.lean` and the driver in `LEAN/Main.lean`. The CLI expresses only Book I polar and
     `which` questions. Every other setting is asked from Lean through `Cascade.ask` (or the scoped entries).
2. **`$OUT`** is the output directory assigned to you for the task. Everything you write goes there, including
   scratch files, JSON inputs, scripts, Lean files and logs.
3. **Expectations before runs.** Where a brief asks for expectations, write them to a file **before** the first
   N or Lean run of that task. Record the UTC time of writing in the file, and preserve the file's mtime.
4. **Refusals are not answers.** A parser-boundary error, a validation refusal (`refused: invalid`) or an
   all-routes-declined refusal is never tabulated as a verdict. `noAdmissible` and `underdetermined` *are* answers.
5. **Full replies.** Compare the whole reply wherever it exists. For polar questions that means the verdict
   *and* the possible-answer set. For `which` questions it means every description's status. For cell-scoped replies
   it means the verdict and the listing marker. Record the route as well. Routes are not required to be invariant,
   so they are not compared.
6. **Independence.** "Independent method" means your own code, which neither calls N nor imports or ports N's
   procedures. It may read the books and the *declarative* definitions (for example `Cascade.fsem`, `Cascade.Admissible`,
   `FinHigraph.ConstituentOf`) as its specification. Say in RESULT.md what it was written from.
7. **Lean validation terms.**
   * *Kernel-checked*: a `theorem` or `example` with no `sorry` and no `native_decide`. `#print axioms` shows only
     `propext`, `Classical.choice` and `Quot.sound`, or a subset of them.
   * *Compiled evaluation*: `#guard`, `#eval`, or `native_decide`. `native_decide` adds an axiom named
     `…native_decide.ax…` to `#print axioms`. Label every compiled-evaluation result as such in RESULT.md.
   * Note from the brief author's feasibility probe: `Cascade.ask` does **not** reduce in the kernel (`decide` fails
     on it). Kernel-checked results must therefore come from library theorems or hand proofs about the inputs, or from
     `decide` on small executable organization facts, which does work.
   * Put your own Lean definitions in a namespace of your own. Some short names, such as `O1`, already exist under `Cascade`.
8. **Budgets.** Wall-clock time runs from your first action to your last file. The **target** is what a competent agent
   should need. At the **hard cap**, stop, write RESULT.md and MEASURE.json with what is unfinished, and do not
   continue. The soft tool-call cap is 60 for T4–T6 and 25 for P0. You may exceed it, but you must report it.
9. **No solution sharing.** Do not read other tasks' outputs or any earlier round's outputs.

## Required outputs (every task, in `$OUT`)

* `RESULT.md` maps each numbered acceptance criterion of the brief to **met / partly / not met**. Each entry gives the
  evidence paths (files in `$OUT`) and the exact commands that reproduce it. A final section covers the controls, any
  extra validation beyond the minimum, and what was skipped.
* `MEASURE.json` is one JSON object with at least these keys:

```json
{"task": "T4", "start_utc": "...", "end_utc": "...", "wall_minutes": 0,
 "tool_calls": {"total": 0, "by_kind": {}},
 "loc_authored": {"<file>": 0},
 "loc_repaired_preexisting_tools": {"<file>": 0},
 "n_cli_runs": 0, "lean_runs": 0, "lean_successes": 0,
 "errors": [{"error": "...", "resolution": "..."}],
 "coverage": {"criteria_total": 0, "met": 0, "partly": 0, "not_met": 0},
 "extra_validation": ["..."],
 "skipped": ["..."],
 "tokens": {"value": null, "kind": "actual|estimated|unknown"}}
```

  `loc_repaired_preexisting_tools` counts lines changed in tools that existed before the task started, whatever
  their origin. Use `{}` if there were none.

## Provenance of the briefs

Every cited N declaration was checked to exist with `#check` against the built library. Each task was
probed for feasibility in a separate directory, not in this one:
* T4 and P0: the inputs are accepted by the CLI in default and `--reference` modes, and the malformed controls are refused at validation.
* T4: a Lean encoding of the base input elaborates and `#guard`s.
* T5: `askCellScoped` replies for the spec, and an instance of `Spec.listing_invariant`, elaborate with standard axioms only.
* T6: a timed record chain is accepted by the CLI, and its Lean encoding elaborates.

The tasks were not solved, and no solution files are included.
