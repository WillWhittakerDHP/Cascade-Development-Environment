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

## Running it

Everything runs in a session provisioned by `scripts/provision-session.sh --full` (Lean, the compiled
foundation and Mathlib). Two environment variables choose where builds and data go; the defaults are
`~/.cascade/consolidation/build` and `~/.cascade/consolidation`.

```
export CASCADE_CONSOLIDATION_BUILD=~/.cascade/consolidation/build-NAME
export CASCADE_CONSOLIDATION_DATA=~/.cascade/consolidation/NAME
python3 CascadeMemory/consolidation/tree.py build -j 4 --quiet        # whole tree, incremental (first time ≈ 11 min on 4 cores)
python3 CascadeMemory/consolidation/tree.py build --only Research/B005 --dependents   # some files and all that import them
python3 CascadeMemory/consolidation/tree.py status                    # failures with their first error
python3 CascadeMemory/consolidation/finder.py dump                    # read the compiled declarations (≈ 30 s, incremental)
python3 CascadeMemory/consolidation/finder.py families                # families/families.json, SUMMARY.md
python3 CascadeMemory/consolidation/finder.py show E-655c46617fcef5d0 # one family in full
python3 CascadeMemory/consolidation/migrate.py plan                   # what the engine would merge; what it leaves to judgment
python3 CascadeMemory/consolidation/migrate.py run --label NAME       # do it (optionally --only FILES…, --only-file LIST)
python3 CascadeMemory/consolidation/migrate.py verify DUMP_BEFORE DUMP_AFTER
python3 CascadeMemory/consolidation/account.py report --before CascadeMemory/consolidation/baseline.declarations.json   # ACCOUNT.md
python3 CascadeMemory/consolidation/account.py residuals             # RESIDUALS.md, residuals.json, mapping.json
```

In a Lab workspace the same build runs on the server's ordinary build:
`python_script("CascadeMemory/consolidation/tree.py", ["build", "-j", "8", "--quiet", "--out", ".build"])`
(a job outlives the 60-second call; read `.build/STATUS.json` for the result).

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
