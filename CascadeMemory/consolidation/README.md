# Consolidation of Cascade's Lean (CE-36)

One definition, one name, every caller migrated, the duplicate deleted. This directory holds the tools that
find duplicate mathematics across Cascade's Lean and execute its consolidation in the successor tree, and the
ledger of what was done.

## What is where

| | |
|---|---|
| `../Successor/` | The successor tree: the live version of every research Lean file, in one buildable tree. A file's module name is its path under the tree, so any file can import any other. Consolidation happens here. |
| `population.json` | The fixed population the tree was assembled from: every research `.lean` path over all fetched branches, the commit of its live version, alternates, and what was excluded and why (`assemble.py`). |
| `tree.py` | `normalize`, `graph`, `build`, `status`: the tree's import graph and an incremental parallel build against the adopted foundation. |
| `finder.py`, `Dump.lean`, `families.py`, `equivalences.py`, `coverage_report.py` | The finder: reads every compiled declaration (foundation, maintained subjects, successor tree) and groups them into families — definitional copies, duplicate statements, proved equivalences between definitions, aliases, and lower-ranked leads. Nothing is read from names or text except constructor and field labels. |
| `migrate.py` | The engine: executes the merges that need no judgment and proves they changed nothing but names. |
| `ledger/*.json` | What each run or engineer merged, deleted, took back or left, with reasons. |
| `baseline.build.json`, `baseline.declarations.json` | Build status and written declarations of the tree as first assembled. |
| `account.py`, `ACCOUNT.md`, `RESIDUALS.md`, `mapping.json`, `residuals.json` | The before/after account; every family the finder still reports with where it stands; every deleted declaration with its survivor. |

## Continue a run

Use the existing Lab workspace and its pinned build, or create a workspace from the exact published CE-36
revision. Record the workspace name, current source revision and working-tree state, published branch and commit,
and the full build ID reported by the Lab. In the examples, pass your own `commission` and `participant_id`.
The ordinary workspace already supplies Lean, the foundation, and compiled Mathlib.

Run these stages in order in the same workspace. The scripts and arguments below are the `script` and `args` fields
of `python_script`. Keep the default directories for the whole sequence.

| Purpose | Script under `CascadeMemory/consolidation/` | Arguments |
|---|---|---|
| Compile the successor tree | `tree.py` | `["build", "-j", "4", "--quiet", "--expect-build", "<build-id>"]` |
| Compile a batch and every module that depends on it | `tree.py` | `["build", "--only", "Research/B005", "--dependents", "--expect-build", "<build-id>"]` |
| Read the current build totals | `tree.py` | `["status"]` |
| Read compiled declarations | `finder.py` | `["dump", "--expect-build", "<build-id>"]` |
| Group families and read coverage | `finder.py` | `["families"]`, then `["coverage"]` |
| Inspect a proposed family | `finder.py` | `["show", "<family-id>"]` |
| Plan a migration | `migrate.py` | `["plan"]` |
| Report residual families | `account.py` | `["residuals"]` |

The default output is `.work/ce36`, which Git ignores. `build/BUILD.json` records the exact foundation ID,
the Lean and Lake pins, the source and tool hashes, the selected modules (including dependency closure), and
the digest of `build/STATUS.json`. Git metadata can be outside the job sandbox. In that case the checkout field
is empty and the receipt identifies the source by content. Keep the Lab's workspace identity alongside it.
`dump/INDEX.json` ties elaborated declarations back to that build and the maintained-source input hash.
Families and coverage carry this provenance. `server-ordinary` identifies the foundation named by the checkout's
adopted release. An explicitly selected alternate workspace pin produces `server-alternate` evidence. The
successor tree and any proposed changes to it are candidate work in either workspace.

Use the job result and the matching completed receipt to confirm a stage finished. A client timeout leaves the job's
outcome open. Check for its completion before retrying. Server jobs have time and resource limits. A build retry
reuses only matching compiled rows, and reruns failed compiles. Use `--only` batches and keep the same workspace
and output directories between jobs. Keep separate evidence directories for separately reviewed revisions or
foundations. Archive the completed build receipt and matching output before reusing its directory for other inputs.

`migrate.py run --label NAME --expect-build BUILD_ID` changes the successor tree. Begin from a verified checkpoint
and a complete current build and dump. When the sandbox has no Git metadata, confirm the working tree through
the Lab before passing `--dirty`. Review the ledger and resulting branch as candidate evidence. Use
`migrate.py verify DUMP_BEFORE DUMP_AFTER` to compare two saved dumps.

## Acquire inputs or replay saved ones

Git-only operations require a full clone holding the history they read. For a fresh population, fetch all branch
heads and tags, then run `assemble.py pin --out FILE` in that clone. For replay, use the saved `population.json`
and resolve its exact ref commits and admitted blob IDs. `assemble.py tree --population FILE --root DIR` writes
the pinned files without fetching or running Lean. Use a clean assembly directory and normalize imports before
compiling a freshly assembled tree. A continuation of the consolidated tree starts from its published Git revision.
To prepare the before/after account for the sandbox, run `account.py base-stats --base FULL_SHA --out FILE` in
the Git clone holding that baseline. Run `account.py report --before SAVED_DECLARATIONS --base-stats FILE` in
the workspace holding the current build and dump. Account files are written under `.work/ce36/account`.

Acquiring new workspace-only sources requires the authorized Lab read transport and the pinned Git history.
Use the configured session proxy where available. An existing `CASCADE_LAB_TOKEN` from the CLI environment
can authenticate the read calls against the production Lab API. The sweep rejects endpoint overrides when
using that token and does not follow redirects. Computation stages use the Lab workspace's own tool permissions.
`sources.py --sweep-dir DIR workspaces` saves the listing. `sources.py --sweep-dir DIR sweep --commission ID
--participant-id ID` saves one receipt per workspace and private workspace-only blobs by SHA-256. Resume with
the same saved listing and population. Choose a new directory for a new read. The receipts describe the
individual reads, whose source workspaces may have changed during collection. Retain the listing, input receipt,
workspace receipts and blob directory together in protected storage. Replay `include` and `alternates` as
Git-only assembly steps against those inputs. Keep the raw inputs and unreviewed assembled workspace contents private.

For reconciliation use a saved CE-35 recovery snapshot. `sources.py citations` takes that snapshot's
`objects.json` and saved Lab status, and `finder.py coverage --sweep FILE` reads the exact saved `sweep.jsonl`.
Retain these inputs with the receipts for the run. Coverage that cannot resolve an experimental commit's blob has
only a name and path for comparison. A sweep foundation member can be matched only against the same adopted build.

Independent CI or deliberate portable reproduction can opt in with `CASCADE_CONSOLIDATION_PORTABLE=1` and
an absolute `CASCADE_FOUNDATION` path to a prebuilt project. Put its installed toolchain on PATH and keep
its output distinct using `CASCADE_CONSOLIDATION_DATA` (default `.work/ce36`) or
`CASCADE_CONSOLIDATION_BUILD` (default `build` under the data directory). Portable receipts identify the
compiled inputs by content and are labeled `portable`.

## The rule

Every equivalence proof found or made is an invitation to consolidate: unify, move all dependencies, delete
the duplicate.

1. **One survivor.** An adopted foundation declaration survives a research copy, and a maintained subject's
   declaration (`../Corpus/`) survives a research copy: the research file imports `CascadeMemory.Corpus.…` and
   the tree build compiles that file alongside. The pinned copies under `../Inherited/` and `../bridges/` are
   historical sources, like the branches the tree was assembled from: nothing is moved onto them and they are
   not edited. Among research files the
   survivor is the original the copies were taken from: the file earlier in the import order, least like a copy,
   most used. The survivor keeps its name unless the name is a copy or version marker.
2. **Callers move.** A file that used the deleted name imports the survivor's module and reaches it by
   `open Survivor.Namespace (name)` or by the survivor's qualified name. No `abbrev old := new`, no `export`,
   no forwarding theorem, no `@[deprecated]` spelling.
3. **The duplicate goes**, and so do theorems that existed only to connect the two (`old ↔ new`, `old = new`).
   A characterization worth having is kept as a theorem about the survivor; an alternative proof worth having is
   kept as a proof of the survivor's statement.
4. **Technical cases.** Two definitions that differ only in a technical case become one definition with the
   cases explicit, under one name. If only theorem hypotheses differ, the cases go in the theorem. A failed
   unconditional substitution alone does not justify keeping two definitions.
5. **Real scope.** A conditional equivalence is used at its condition. An isomorphism whose two sides have
   different computational uses, a relabelled type with its own vocabulary, a closed example value that happens
   to coincide with another: these are recorded as justified differences, with the reason.
6. **Nothing is lost silently.** Prose, counterexamples and open questions stay. A file that fails to build, a
   source that is missing, a caller that could not be moved is unfinished work, recorded with its evidence.

## What the engine does, and its two checks

`migrate.py` merges members of one family when no judgment is needed: the same construction or statement (equal
canonical digest) under the same last name, or under another name when it is a theorem or a function, predicate
or type of some size; never a small shape shared by unrelated files, a closed example value, a private-only
family, or two files that declare one name differently. A merge is made only if every copy it is stated over is
merged too. Then:

* every file that compiled before must compile — a file that does not is given the `open` its errors ask for,
  and failing that the merges its errors name are taken back, to a fixpoint;
* every surviving declaration must have the canonical digest it had before — a merge may change which constant
  a statement names, never what it says.

Merges that need a proof to change (replacing a definition by an equivalent one, unifying technical cases,
reconciling diverged versions of one file) are made by hand, by the Lexicographer or an engineer, with the same
build check; there the digests of dependents change by design, and the evidence is the build, the absence of
`sorry` and of new axioms, and the ledger entry.

## Ledger

`ledger/<label>.json`, one per engine run (`CASCADE-CONSOLIDATION-LEDGER-2`: `plan`, `result`, `families` with
`survivor`, `deleted`, `taken_back` and reasons, `aliases`, `left_to_judgment`) or per engineer
(`CASCADE-CONSOLIDATION-LEDGER-HAND-1`, a list of entries):

```
{"family": "E-…", "class": "equivalence_proof", "decision": "merged" | "justified-difference" | "blocked" | "untouched",
 "scope": "unconditional" | "conditional: …",
 "survivor": {"name": "…", "file": "…"},
 "deleted": [{"name": "…", "file": "…", "kind": "definition"}],
 "bridges_deleted": ["…"], "retained": [{"name": "…", "why": "…"}],
 "callers_rewritten": {"file": count}, "why": "one line", "commit": "sha"}
```
