# CascadeLab 1.19.0 — start here

Research instruments over an **exact Cascade foundation**: in the repository, the adopted Books I–II source
recorded in `../VERSIONS.json` (its `cascade.active_release`; `bin/cascadelab status` names it); `bin/cascadelab --foundation N ...` selects original N for
historical reproduction; a standalone Lab works with the original-N archive in `INPUTS/`. The Lab is versioned
separately and is not mathematics. The foundation's Lean definitions are authoritative. Below, "N" names that
native source, whichever foundation is selected. The Lab calls it, or challenges it with independently organized
bounded methods, and preserves every answer, refusal and failure. Working policy: `PROCEDURE.md` (verbatim).

## 1. Start (one command)

In the repository, `scripts/provision-session.sh` does all of this for the adopted foundation and
`scripts/session-check.sh` reports readiness. By hand:

```sh
export CASCADELAB_WORK=$PWD/work                  # scratch: foundation copies, runs, bank working copies
bin/cascadelab up --bundle /path/to/runtime-bundle     # offline from the foundation's CascadeRuntime bundle (≈2 min)
#   or: bin/cascadelab up --network                     # official sources (Lean asset, Lake pins, Mathlib cache)
bin/cascadelab selftest --lean                          # all tests; exit 2 if Lean/N unavailable (never "skipped = passed")
```

`up` does the following:
1. Extracts the selected foundation's exact archive into `$CASCADELAB_WORK/foundations/<id>-<manifest16>/`
   and verifies every native file against its manifest (the count is in `VERSIONS.json`; 374 for original N). Any file that is not
   listed fails, including a stray `lakefile.lean`.
2. Provisions the Lean, Mathlib and compiled build named in that foundation's runtime lock (`CascadeRuntime/locks/`)
   through **CascadeRuntime**, passing it that foundation's runtime lock. It looks for the kit at
   `../CascadeRuntime` or `$CASCADE_RUNTIME_KIT`.
3. Reports readiness.

If Lean and the foundation are already built elsewhere, set `CASCADELAB_LEAN_BIN` and `CASCADELAB_N` instead
(`CASCADELAB_N` moves the location only: the tree must still verify as the selected foundation).
Directory indexes, records and traces name the foundation they were made with; an index or trace of another
foundation is refused, with the `--foundation` option that would select it.
Requires Python ≥ 3.10 (standard library only). Never write into `INPUTS/` or N.

**On the research server** none of this is needed: a workspace has its build mounted, and the first `lab` command
that reads the foundation extracts and verifies its scratch copy (1.3.0). Run `lab selftest --lean` there, or
`lab selftest --lean ID` for one instrument (ids are in `CAPABILITIES.md`). The `lab` tool runs from the
repository root, so paths start `CascadeLab/…`; the index's examples are written that way.

**Is an instrument fresh?** `lab freshness [ID]` (1.4.0) answers from receipts, never from the index: `current`
(the latest receipt for this exact source on the active build passed), `unchecked` (none for this source there),
`incompatible` (the latest failed) or `historical` (passed on an earlier build, and the entry is pinned to that
foundation). A receipt is written by `lab selftest --lean --receipt` into `CascadeLab/receipts/<build>/`; it
records the build, Lean/Mathlib/Python and dependency versions, and each instrument's outcome under release rule 1
(pass · skip on recorded inapplicable grounds · fail) with a digest of the source it tested: the instrument's own
files and the Lab code they import. Edit an instrument, or shared code it imports, and it is unchecked until a new
receipt covers the new source. Receipts travel with the Lab pull request that made them.

## 2. Find the instrument

**Two tracks, told apart by purpose** (1.18.0, CE-24; guide: `docs/TOYBOX_AND_TRIALS.md`):
- **Toy Box** — toys and tools for developing mathematical understanding. `cascadelab toy` shows the entrance; try a
  small database (`sql run`) or function, ask what evidence determines (`toy determine`), isolate a disagreement
  (`toy witness`), and only when a run supports a claim, retain it (`toy keep`; others add readings with
  `toy reinterpret`). Scratch work needs no paperwork.
- **Implementation trials** — rival, versioned working alternatives of machinery that implements mathematics, judged
  against a stated demand and an independent reference. `cascadelab trial list`, then `trial show CAPABILITY`.
  Worked example: `trials/counts-under-deletion` (SQL and function realizations, a counts-only shortcut that fails
  and its narrowing, a minimal witness brought back as a regression, a Lean ground).

`bin/cascadelab capabilities` (or `CAPABILITIES.md`) lists every instrument by purpose. Each entry has a
checked example, its bounds and its Lean boundary. The common ones:

| I want to… | run |
|---|---|
| ask N a Book I polar/`which` question | `bin/cascadelab ask F.json [--strict \| --reference]` |
| challenge N with an independent enumeration | `bin/cascadelab oracle F.json` (N's parser decides admissible input) |
| N vs oracle, one row per question, with representation changes | `bin/cascadelab book1-diff --files F.json --rows out.jsonl --transforms relabel_bearers:map:0=2,2=0` |
| generate seeded or full-grammar families | `bin/cascadelab gen small OUT.json --seed S` · `book1-diff --fuzz 0:50` |
| a question over a finite relational family (Book II/III) with a kernel proof | `bin/cascadelab relational SPEC.json --kernel` (format: `cascadelab/lean/relational.py`) |
| is a linear system observable, or a linear target recoverable, and by which routes? (exact; with result-level warrant) | `bin/cascadelab observability SPEC.json` (format: `cascadelab/finite/observability.py`) |
| do two database designs answer the same questions, before and after changes? (raw rows; explicit structure × cell equality; what each update could see) | `bin/cascadelab sql run EXP.json` · `sql replay R.json` · `sql diff R1 R2` (format: `cascadelab/sql/core.py`; examples: `examples/sql/`) |
| does a SQL query compute a mathematical operation under an explicit encoding, and where do realizations that agree now separate later? | `bin/cascadelab sql run EXP.json` (interpretations against the reference algebra) · `bin/cascadelab sql explore EXP.json` (every situation, every step word up to a length) |
| rival observation notions on a finite update system | `bin/cascadelab history --system S.json --obs trace,final_key,each_key` |
| run any Lean file against N (kept outside N) | `bin/cascadelab lean FILE.lean` |
| Gen 9 case bank | `bin/cascadelab bank init WD` → `selftest` → `import-history` → `status` (see §4) |
| what does this evidence determine (now, or after updates)? a witness by my own check, or a certified obstruction? | `bin/cascadelab toy determine SPEC.json [--budget N]` (examples: `examples/toybox/`) |
| compare rival implementations of one capability against a demand and a reference; replay, branch, retire | `bin/cascadelab trial list` · `trial show CAP` · `trial run CAP` (trials: `trials/`, your own `Research/Trials/`) |
| check bytes | `bin/cascadelab verify-n` · `bin/cascadelab verify-lab` |
| find earlier mathematics (source-bound) | `bin/cascadelab dir build` once, then `dir find TERM` · `dir show NAME` · `dir uses/used-by NAME` · `dir cites` · `dir same-type` · `dir passage` |
| does this definition or statement already exist under another name, in adopted or research Lean, and where does its family of equivalents stand? (read-only; from the committed consolidation index, which names its revision and date) | `bin/cascadelab existing name DECLARATION` · `existing file PATH.lean` · `existing family ID` · `existing residuals` · `existing coverage` |
| record how a later claim relates to earlier mathematics | `bin/cascadelab trace template` → `trace validate T.json [--run]` (identity, not truth) |
| continue the case-bank ledger anywhere | `bank restore SNAPSHOT NEWWD --trust HEAD` · `bank export WD OUT --handoff` · `bank branch`/`reconcile` (companion at `$CASCADE_HOME/protected/`; see `../ledger/README.md`) |

From Python: `from cascadelab.finite import relational, history, relations`, `from cascadelab.book1 import oracle, transform, differential`, `from cascadelab.lean import client`.

## 3. What a result means (read before citing one)

- **N answer** (`class: answer`): N's certified route answered. It is correct under its setting's
  contract *about the parsed input*. The route label is reported but is not part of correctness.
- **Not answers:**
  - A **refusal** (`invalid`, or `allDeclined` with every route and reason).
  - A `resource` decline (an allowance ran out; this never means impossible).
  - A **parser boundary** or **file rejected** (N's JSON adapter never reached a setting).
  - Any execution failure (nonzero exit, timeout, `env_error`).
- **Native authority:** the oracle evaluates only queries that N's own parser **accepted**. Every other
  query is `not_evaluated` and the command exits 4. `oracle --unvalidated` is exploratory and labels
  every reply as such. Never cite one of those replies as an answer about N's input.
- **Independent agreement** (oracle, relational enumeration, word vs pair methods) is evidence on the
  tested bounded inputs only. The relational enumeration reads the *same spec* as N, so an encoding
  mistake is invisible to it.
- **`kernel_checked`** (`relational --kernel`): Lean proved `q.verdict family.denote = v` for that exact
  declared family, via `decide +kernel` and `askWith_sound_relational`. Axioms are listed, and
  `sorryAx` counts as failure. Whether the family encodes your record faithfully is *your* claim.
- **Book I has no kernel route through `ask`** (MATH_RETURN O-2). Cite `#eval`/`#guard` results as
  compiled evaluation, or prove from N's definitions.
- **CLI exit codes:** 0 ok/agree · 1 disagreement or failing check · 2 execution failed or unperformed ·
  3 bank or runtime refusal, resource unavailable · 4 invalid input/spec. Never read a printed answer
  from a nonzero exit.
- Generated families and transforms are **experiments**. They are never case-bank draws or native
  regressions.

## 4. Case bank (Gen 9)

1. `bank init WD` copies the exact companion to `WD/original/` (read-only) and makes a working
   collection.
2. `selftest` runs the original 34 tests.
3. `import-history` imports the *partial* known draw history through the original `note-use` (23
   uses) and excludes 80 families.
4. `prereg FILE` must come before `select`.

While D1/D2, the D3 registration/reservations and the maintained Mac ledger are unresolved, every draw
is **exploratory**. This status is fixed in the code. Editing `LEDGER.json` breaks its hash chain, and
`status` flags any drift. The Lab never reads narratives except to copy an opened batch into a reader packet.

**Since 0.3.0 the authoritative ledger is portable** (`docs/PORTABLE_LEDGER.md`):
- **Continue it.** Start from the latest snapshot you were handed: `bank restore SNAPSHOT NEWWD --trust HEAD`.
- **Hand it on.** At the end of a session: `bank export WD OUT.json --handoff`.
- **Isolated agents** draw on branches (`bank branch`), and the coordinator reconciles them (`bank reconcile`).
- **Every role may draw.** Lead, subagent, critic and reviewer may each register (`role`, `participant_id`) and draw
  their own families. Readers get `bank reader-packet`.
- **Demo:** `examples/ledger_demo/run_demo.sh OUT` (SYNTHETIC).

## 5. Changing the Lab

Follow `PROCEDURE.md` §3:
1. Make the smallest isolated change.
2. Add a fixture with its expected behaviour, and an adverse control.
3. Regenerate the manifest
   (`python3 -B -c "from cascadelab.env import write_lab_manifest; write_lab_manifest()"`).
4. Run `bin/cascadelab selftest --lean`.
5. Bump `VERSION` and `cascadelab/__init__.py`, and keep the previous ZIP.

A change to N or to mathematical meaning is never a Lab update.

More: `ASSESSMENT.md` · `CHANGES.md` · `docs/CRITIQUE.md` (CL-01) and `docs/CRITIQUE_CL02.md` (each with
its disposition) · `docs/BOOK_III_INTEGRATION.md` · `docs/EXTENSION_DOCKET.md` · `docs/MATH_RETURN.md` ·
`INVESTIGATIONS/` (CL-01 and CL-02 paired rounds).
