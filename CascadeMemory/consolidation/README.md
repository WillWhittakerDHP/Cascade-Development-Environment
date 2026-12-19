# Consolidation of Cascade's Lean

One definition, one name, every caller migrated, the duplicate deleted. This directory holds the tools that
find duplicate mathematics across Cascade's Lean, answer what already exists, and execute a consolidation in the
research tree, with the ledger of what was done.

Two kinds of use are kept apart. **Asking** reads a stored index and changes nothing: anyone with a research
workspace can do it. **Changing mathematics** builds, migrates and verifies candidate sources in a workspace, by
someone with authority over those sources. After changing a definition, a file or a module, one call says where
it stands and another carries out what the engine can: [the consolidation routine](#the-consolidation-routine).

## Ask what already exists (read-only)

Run `existing.py` with the Lab's `python_script` in any research workspace: `script` is
`CascadeMemory/consolidation/existing.py` and `args` the words below. The Lab lists the same reader in its
capability index as `existing`: `lab(args=["existing", ...])`, or `CascadeLab/bin/cascadelab existing ...` in a
checkout, passes the same words to this script and returns its answer unchanged.

| Question | `args` | Cost |
|---|---|---|
| Is there already a declaration equal or proved equivalent to this one? Where does its family stand, which member survives, who calls it? | `["name", "Cascade.Observation.Resolves"]` (add `"--callers"` for callers by file; a last component such as `"Resolves"` also works; a deleted name answers with its survivor) | about a second, no Lean |
| Does the file I am writing restate something that exists? | `["file", "Research/Mine/Draft.lean"]` (several files allowed; `"--all"` also lists declarations with no match; `"--summary"` gives the totals and one line per declaration) | elaborates only those files and the workspace files they import: 3 s for a file over the foundation, plus 30 s once per workspace to compile the reader |
| Show one family in full: members, evidence, survivor, callers, standing with its reason | `["family", "E-021f805225de6b8f"]` (the start of an id is enough; ids come from `name`, `file` and `residuals`, and a family that was merged whole leaves the index) | about a second |
| Which families remain, and why? | `["residuals"]`, narrowed with `"--class"`, `"--standing"`, `"--limit"`, `"--offset"` | about a second |
| What does the search cover, from which revision and build, and what did consolidation remove? | `["coverage"]`; the same account is the generated [index/REPORT.md](index/REPORT.md) | about a second |

Reading an answer:

- `was_consolidated_into` (from `file`) and `deleted` (from `name`) say that the declaration existed and was merged:
  they give its survivor, the ledger and the reason. A draft is matched to a deleted declaration by the digest that
  declaration last had; each refresh of the index carries those digests forward for what it removes, for as long
  as the foundation build and the digest tools stay the same. Write the survivor.
- `file` matches a whole declaration as Lean elaborates it, so the order of its binders counts as well as its
  body. A notion written out afresh, or an existing definition applied to arguments under a different signature,
  is not matched. When `file` is silent, ask `name` with the word you would call the notion (a deleted name
  answers too), and `search_theorems(match="shape")` for statements of the same form.
- The server's structural sweep (`sweep_candidates`, and `structural_leads` on `inspect_definition`) is a separate
  instrument. It proposes candidates from the statements of the adopted build and of published research commits
  and records whether each was examined. It does not read this index, and this index does not read it.
- `copies` and `already_exists_as` have the same *canonical digest*: the same construction or statement once
  every Cascade constant is identified by what it is, not what it is called. That is structural identity.
- A *family* adds what a compiled theorem relates (`equivalence_proof`, `alias_definition`) and lower-ranked
  leads (`definitional_copy_loose`, `relabelled_type`, `converse_implications`, `half_of_iff`, reordered or
  swapped statements, `special_case`). `special_case` and `alias_definition` are where an existing more general
  declaration shows. A lead is something to read, never a finding.
- `standing` says what was decided about a family and why: merged in part, merged on the foundation candidate
  (it takes effect when that candidate is adopted), a justified difference with its separating reason, blocked,
  needs-foundation, left by the engine, pinned history, untouched, not examined.
- For statements of the adopted build, the server's `search_theorems(match="related")` gives generalizations and
  specializations by instantiation, and `trace_dependencies` gives users; both complement this index.
- An empty answer says only what the index holds. Every answer carries the tree revision, foundation build and
  date of the index, and one line when units were left out of it.
- The Lab returns the end of what a script prints. A long `file` answer therefore ends with a `totals` block that
  repeats its counts and the indexed revision, and `file --summary` is short enough to arrive whole.
- `after_a_change`, in a `file` answer and in a `name` answer whose family nobody has settled, is the call to make
  once the mathematics has changed: `consolidate.py plan <file>`, read-only,
  [the consolidation routine](#the-consolidation-routine).

## The index, and how it is refreshed

[index/](index/) is generated by `index.py build` and committed, so a fresh workspace has it. It holds the
canonical digest of every declaration read, the families with their standing, deleted names with their
survivors, coverage and compression, and `META.json` with the provenance: tree revision, foundation build,
date, digests of the dump, families and account it was built from, and the hashes of the tools a digest
depends on (`Dump.lean`, `families.py`, `equivalences.py`). Never edit it. `index.py check` refuses an index
that was edited, was built by other versions of those tools, belongs to another foundation build, or no longer
matches the tree's Lean files, or the workspace's dump, families or account; its `compared` line says which of
these it could compare where it ran (a checkout without the tree compares the first three).

Refresh it whenever the tree, the foundation build or those tools change. In a workspace on the revision to be
indexed, after the stages of [Continue a run](#continue-a-run) have produced the build, dump, families, coverage,
account and residuals, run these through `python_script`:

| Step | Script | Arguments |
|---|---|---|
| Write the index into the checkout | `index.py` | `["build", "--source-revision", "<full commit of the tree>", "--workspace", "<workspace name>"]` |
| Verify it against the workspace | `index.py` | `["check"]` |
| Try it | `existing.py` | `["coverage"]` |

Then commit `CascadeMemory/consolidation/index/` from the workspace (`workspace_publish`, or read each file
with `file_read`: every file is under the 2 MB limit and `META.json` lists their digests). A build takes about
half a minute to a minute on a population of 63,000 declarations; the stages before it are the expensive part and are not needed
for an ordinary question.

**Unpublished sources.** Files that reached the tree only from an unpublished Lab workspace are listed by
`population.workspaces.json` and `alternates.json` (their `successor` entries). `index.py build` leaves those
units out by default: no name, path, digest or statement of a declaration whose only source is one of them is
written, families and survivor records that would name one are dropped or reduced, and `META.json` (`left_out`)
counts what was left out. `--include-unpublished` writes everything, from the same inputs. A build stops when it
finds neither list and was not told to include everything.

## Settings

The tree root, the scratch directory and the index directory are settings, read by `tree.py`:

| Setting | Default | Environment |
|---|---|---|
| `tree_root` | `CascadeMemory/Successor` | `CASCADE_CONSOLIDATION_TREE` |
| `data` | `.work/consolidation` (git-ignored); a workspace that already holds `.work/ce36` keeps using it | `CASCADE_CONSOLIDATION_DATA` |
| `index` | `CascadeMemory/consolidation/index` | `CASCADE_CONSOLIDATION_INDEX` |
| `pinned` | `["Pinned/"]`: paths under the tree root (a directory ends with `/`) | `CASCADE_CONSOLIDATION_PINNED` (comma-separated) |

`pinned` names material brought into the tree at a verified pin and kept as it came. The engine and the routine
never delete a declaration from a pinned file, never rewrite one and never move a caller onto one: a pinned
declaration takes no part in a merge, as copy or as survivor. A family whose other members are all pinned stands
as `pinned history`, which is settled, not actionable and not blocked. A merge whose caller is in a pinned file
is left to judgment, and `migrate.py run` stops before writing anything if a pinned file would change.

A Lab job starts with an empty environment, so in a workspace the settings are changed by a `settings.json`
beside the tools (`{"tree_root": "CascadeMemory/Corpus"}`); the environment variables serve portable runs. When
the research Lean moves to another root, that one entry changes and the index is refreshed.

## Corpus integrity

`memory.py check corpus` (run by `memory.yml` on pull requests into main and pushes to main, never on a `lab/*`
push alone) runs `integrity.py check` over the tree root above and the maintained subjects' directories:

| Check | Refuses | Decided from |
|---|---|---|
| `sorry` | a declaration whose transitive axioms include `sorryAx` | record or dump |
| `axioms` | an axiom outside the standard three, with one dependency path to it | record or dump |
| `duplicates` | a declaration name with two home modules; a module name (any letter case) with two files | files; record or dump |
| `final_names` | a corpus module or declaration whose `Cascade.` final name collides with the foundation plan's (`relocate.final_name_check`, plan `foundation-plan.json`) | record or dump |
| `labels` | a module path or namespace component that is a registered commission label in any spelling, or one followed by a non-digit (`ci/commission-labels.json`, `COMMISSIONS`, `RECOVERIES`) | files; record or dump |

`integrity.json` says which checks are enforced; a reported check never fails the run, an enforced one fails on a
finding or when it could not run. *Could not run* covers a stale or missing record, a labels file that lacks a
commission whose `COMMISSIONS/<ID>` directory the check can see, a missing plan and an absent
`relocate.final_name_check`; a file that did not compile leaves the declaration checks *incomplete*. Role words
(`role_words`) are listed as Lexicographer leads, never refused.

The record (`integrity.record.json` and its shards) holds each corpus file's sha256, its declarations and the
non-standard axioms with their paths, and the foundation's names; CI reads it without Lean. Where Lean is, after a
build and dump of the current sources:

```
integrity.py record --dump .work/consolidation/dump          # refuses a dump that is not current; commit the result
integrity.py check --dump .work/consolidation/dump --compare-record
integrity.py labels [--accept-stale-labels] [--report-out FILE]   # labelled components grouped by label
```

# Changing mathematics

Everything below builds or edits candidate sources. It runs in a workspace on those sources, by someone with
authority to change them, and never as part of a question.

The candidate tree (the `tree_root` setting), its ledgers and its account travel with the tree's own branch. A
checkout without them has the tools and the read-only part above.

## What is where

| | |
|---|---|
| `../Successor/` | The successor tree: the live version of every research Lean file, in one buildable tree. A file's module name is its path under the tree, so any file can import any other. Consolidation happens here. |
| `population.json` | The fixed population the tree was assembled from: every research `.lean` path over all fetched branches, the commit of its live version, alternates, and what was excluded and why (`assemble.py`). |
| `tree.py` | `normalize`, `graph`, `build`, `status`: the tree's import graph and an incremental parallel build against the adopted foundation. |
| `finder.py`, `Dump.lean`, `families.py`, `equivalences.py`, `coverage_report.py` | The finder: reads every compiled declaration (foundation, maintained subjects, successor tree) and groups them into families — definitional copies, duplicate statements, proved equivalences between definitions, aliases, and lower-ranked leads. Nothing is read from names or text except constructor and field labels. |
| `migrate.py` | The engine: executes the merges that need no judgment and proves they changed nothing but names. |
| `consolidate.py` | [The routine](#the-consolidation-routine): one call over the tools above and below, read-only by default, with a verdict. |
| `negative_controls.json` | Optional. Tree files that are meant to fail, each with the error it must fail with; the routine counts them apart. |
| `ledger/*.json` | What each run or engineer merged, deleted, took back or left, with reasons. |
| `baseline.build.json`, `baseline.declarations.json` | Build status and written declarations of the tree as first assembled. |
| `account.py`, `ACCOUNT.md`, `RESIDUALS.md`, `mapping.json`, `residuals.json` | The before/after account; every family the finder still reports with where it stands; every deleted declaration with its survivor. |
| `index.py`, `index/` | The stored index an ordinary question reads, generated from the dump, families and account, with its provenance. |
| `existing.py` | The reader: by name, by file being written, by family; residuals and coverage. Read-only. |

## The consolidation routine

`consolidate.py` is the one call to make after changing a definition, a file or a module, or for the whole tree.
It runs the stages of [Continue a run](#continue-a-run) in order, only as far as their inputs have changed, and
ends with one verdict. It implements none of them: the build is `tree.py`, the reading and grouping `finder.py`,
the merges and their proof `migrate.py`, the standing of each family `account.py`, the stored index `index.py`.

Run it with the Lab's `python_script` in a research workspace that holds the tree: `script` is
`CascadeMemory/consolidation/consolidate.py`, and `args` are:

| Purpose | `args` |
|---|---|
| **Plan** (the default; edits no tracked file): where does this stand, and what would `apply` do? | `["plan", "Research/B005/Scope.lean"]`. The target is a file or directory of the tree (with or without the tree's prefix), a module name or prefix (`"Research.B005"`), or a declaration name (`"Cascade.Observation.Resolves"`); several are allowed; `"--whole-tree"` takes everything. `"--no-build"` reports from the results already in the workspace and marks what is stale or missing. `"--no-widen"` does not ask the stored index about copies in files outside the built set. `"--json"` gives one JSON document. |
| **Apply**: carry out the supported merges, in rounds, until none is left | `["apply", "--label", "b005-scope", "--commission", "C001", "Research/B005/Scope.lean"]` (or `"--whole-tree"`); `"--max-rounds", "N"` (default 8), `"--participant", "ID"`. In a Lab job, which has no git, add `"--source-revision", "<the workspace's base commit>"` so that the refreshed index can name the tree. |
| Continue a label after a stop or an interruption | `["apply", "--label", "b005-scope", "--resume"]`; with `"--whole-tree"` it widens the label to the whole tree |
| What is running now, the last finished result and the checkpoints | `["status"]`, or `["status", "--label", "b005-scope"]`; `"--json"`; `"--expect-build", "<build id>"` to be sure the answer is that build's |

The other options of `plan` and `apply`: `"-j", "N"` compiles N files at a time (default 4); `"--fresh"` does not
reuse a recorded clean result. Of `apply` only: `"--out", "DIR"` writes the account and the index under DIR
instead (never inside the live directories for a build that is not the adopted one); `"--workspace", "NAME"`
records the Lab workspace in the index; `"--base-stats", "FILE"` gives the saved baseline figures the
before/after account needs where there is no git; `"--include-unpublished"` is passed to `index.py build` and
keeps in the index what the lists of [unpublished sources](#the-index-and-how-it-is-refreshed) would withhold, so
use it only for an index that is not published.

On another foundation than the adopted one, add `"--expect-build", "<build id>"`; the routine passes it to every
stage. Against a candidate foundation it is started as `candidate.py run --commit <sha> -- consolidate.py ...
--expect-build <candidate build id>` and runs unchanged: see
[Building against a candidate foundation](#building-against-a-candidate-foundation).

**What a plan covers.** The affected set is the target's files, every file that imports one of them, directly or
not, and what all of those import. For that set the scratch build, the dump and the families are brought up to
date (a file whose text and imports are unchanged is not compiled again), and the report gives: coverage (`ok`,
`failed`, `blocked`, `stale`, `missing`), the families touching the set, the merges the engine supports, the
families it cannot merge with the reason, and what `apply` would rewrite. A changed foundation build or a changed
tool makes every earlier result stale. A file that compiles and that the finder could not read (its reader
failed on it) is in no family and is compared with nothing: it is named, and the verdict is `incomplete`.

**Copies in files that are not built here.** A plan of part of the tree compares the target with the files it
builds, and a copy of one of the target's declarations can sit in a file that neither imports the target nor is
imported by it. The plan therefore asks the stored index, with `existing.py`'s own lookup, about every declaration
of the target files, and adds to the affected set each tree file outside it that the index names as holding a
copy (same digest, or a loose copy), with what that file imports: `Added N file(s) that the stored index says
hold copies of the target's declarations: ...`. They are built, read and compared like the rest, so the merge
shows as supported and `apply` can make it. The index asked is this build's own where the routine has written
one, else the one in the checkout; it must be whole, made by the same digest tools, on this foundation build and
for this tree. When there is none, or it is another build's, the report says that the lookup was **not made**
and why, and a plan of part of the tree is then never `clean`: it is `incomplete`, or `actionable` when the files
it did build hold supported merges, with the same sentence among the reasons. `--whole-tree` builds and compares
everything, and `--no-widen` (like `--no-build`) asks nothing, adds nothing and says in the verdict line that
copies in the other files were not looked for. Nothing is asked when every tree file is already built here, since
the comparison is then with all of them, or when no file of the target compiles, since there is then no
declaration to look up and the failure is what the report gives. `apply` takes the same files in. The index
describes the revision it was made from: a copy written since, in a file not built here, is not in it, and the
report says when the tree has changed since.

**The files it counts.** The report gives the number of tree files, and `tree.py status` counts a few more: the
files of the import graph, which are the tree's own and the maintained files a tree file imports (compiled with
the tree, shown as `../Corpus/...`). The maintained subjects as a whole (`CascadeMemory/Corpus`, `Inherited`,
`bridges`) are not tree files: `finder.py dump` compiles every one of them at each dump, whatever the target,
and reads them like tree files. The routine counts and names them in every report (`Maintained subjects ...: 20
file(s): ok 19, failed 1`). One that fails, or is blocked behind one that fails, keeps the verdict from `clean`
exactly as a tree file does, unless `negative_controls.json` declares it. A bridge imports tree files; in a plan
of part of the tree where those are not built, the bridge could not be compiled, which is said (`not judged
here`) and is not held against it. A round of `apply` after which a maintained file that compiled no longer does
is not kept.

**Negative controls and declared history.** `negative_controls.json`, when present, declares two kinds of tree
file that do not compile on purpose:
`{"schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1", "controls": [{"file", "reason", "expected_error"}],
"history": [{"file", "reason"}]}`; `history` is optional. A tree file is named by its path under the tree root
(the tree's prefix may be written); a maintained file outside the tree, such as a bridge kept as it came, by its
path in the repository (`CascadeMemory/bridges/B007Bridge.lean`).

- A **control** is meant to fail. One that fails with its recorded error is expected and is counted apart from
  the failures. One that fails otherwise is a failure. One that compiles is a failed check, and so is one that
  is recorded and not in the tree (renamed or removed), whatever the target: the check it makes is not made.
- **History** is a snapshot that is kept and not maintained. A listed file that fails, and every file blocked
  only behind listed files, is *excluded*: counted as `excluded`, named in every report, and said to be **not
  compared** in the report and in the verdict line (`... clean ...; 4 negative control(s) failing as expected; 38
  file(s) excluded as declared history (not compared)`). Excluded files are never counted as covered. A file
  blocked behind a listed file and behind an ordinary failure as well stays `blocked`, and the verdict
  `incomplete`. A listed file that compiles is a notice to remove the exclusion, and is compared like any file.

Anything else that fails keeps the verdict `incomplete`.

**Verdicts.** The last line of `plan` and `apply` is `VERDICT <word> (exit N): <reasons>`, and the exit status is
the verdict's. Only `clean` is a pass. `status` only reads what was recorded: it shows the last verdict line, with
the exit that run had, and itself exits 0, so read its line and not its exit. With `--expect-build` it exits 3,
and shows nothing, when the place it was asked in is not on that build.

The report a person reads is short: every list of names shows the first few and says how many more there are
(`A, B, C +35 more (--json)`), a whole-tree result stays well under 3000 characters, and the verdict is the last
line. The Lab returns the end of
what a script prints, so a longer report would lose its beginning. `--json`, and `status --json`, list everything.

| Verdict | Exit | Meaning |
|---|---|---|
| `clean` | 0 | Every file of the affected set and every maintained file compiles (expected negative controls and declared history aside, both named in the line), every result is current, nothing to merge, no family unsettled, and for part of the tree the stored index was asked about copies elsewhere (or `--no-widen` said not to, which the line states). After `apply`, also: the account and the index describe the tree as it is. |
| `actionable` | 10 | The engine supports merges; `apply` would make them. |
| `incomplete` | 11 | Results are stale or missing, a compiled file was not read by the finder, the lookup of copies outside the built set could not be made, a file of the tree or of the maintained subjects fails or is blocked by a failing import, or the account and index could not be refreshed. |
| `blocked` | 12 | A family needs a merge the engine cannot carry out, and no ledger has settled it as a justified difference, as pinned history or as already done. A hand merge with its ledger, or an entry in `ledger/kept.json`, settles it. A family merged on a foundation candidate that is not adopted, or asked of the foundation, also counts, and is reported as waiting on the foundation: on the released foundation its members still stand. Also: every merge the engine would plan was already tried by an `apply` on this same tree, with the same tools and ledgers, and taken back; the report names the label, the round, the engine's reason and the checkpoint. |
| `stopped` | 13 | A failed check (a negative control compiles or is not in the tree, `migrate.py verify` found a changed declaration, a file that compiled no longer does, a rewritten file the finder cannot read, a control that no longer fails as recorded, a changed pinned file, a deleted name still there), an error of the routine itself, no progress, or `--max-rounds`. |
| `refused` | 14 | The call did not start. `plan` or `apply`: another plan or apply is at work in this workspace (`status` says which, since when and at what stage). `apply`: no commission; uncommitted changes it cannot tell from its own; a git repository that cannot answer; without git, a checkpoint of this label that the tree no longer matches (and no `--resume`); an interrupted round of this label without `--resume`, or of another label; another apply at work in the workspace; a checkpoint from another foundation build; `--out` inside the live directories. |
| | 2, 3 | A usage error; a tool that could not run (no tree in this checkout, no Lean environment, a stage that failed). |

When several hold, the verdict is the first of: a failed check, stale or missing results, supported merges,
failing files (and a lookup that was not made, or an account and index not refreshed), unsettled families or
merges already tried; the line names the others. Families that are only leads (something to read)
do not block.

**Who may run `apply`.** `apply` edits Lean sources and deletes declarations, so it belongs to whoever holds
authority over those sources under a commission: the Archivist carrying out a DIGEST or an ENACT, the Phase C
consolidator, an engineering lead, or a specialist the lead of that commission has dispatched to do it (the
dispatch is the authority; pass the specialist's participant id with `--participant`, and it is recorded with
the commission). It confers no authority and refuses to start without `--commission`, which it
records in each round's ledger (`authority`) and in the checkpoint. It starts only on a working revision whose
state it can tell. With git, the tree and the ledgers must hold no uncommitted change that is not this label's
own, and a repository that is there and cannot answer (damaged, or one git will not read) is a refusal, never
taken for "no git". Without git, as in a Lab job, the first run of a label records the tree's content digest,
and a later run of that label without `--resume` is refused when the tree or the ledgers are no longer as its
checkpoint left them. One apply runs in a workspace at a time, and no plan beside it: a run holds a lock that the
tools it starts inherit, so an engine that outlives a killed run still holds it and the next call is refused
until that engine has ended.
No label starts or resumes while another label has an interrupted round, because that round's unverified edits
are in the tree. It never commits, pushes or publishes: the edits stay in the working revision for the caller to
review and to commit with their ledgers.

**A round, and what stops it.** Each round plans, copies aside the files the engine can rewrite (the files
losing a declaration and every file that imports one of them), runs `migrate.py run --label LABEL-rN`, runs
`migrate.py verify` on the dump before and after, and then checks, in this order: every file that compiled still
compiles; every maintained file outside the tree that compiled and was read still is (a bridge or a corpus file can
name what the round deleted); every file the finder read before the round, and every file the round could
rewrite, is read after it (the comparison speaks only for what was read); every negative control still fails as recorded; no pinned file
changed, and no file beyond the round's reach changed while it ran; every deleted name is gone from its file and
from every file that could see it. Only then is the round kept and recorded. A `migrate.py verify` that does not
finish is a tool failure, not a changed declaration, and an error of the routine itself inside a round is caught
and reported as `stopped`, with its traceback in the logs.

**What a rollback does.** A round that fails a check, is interrupted, or meets an error is undone file by file:
only the files its engine could rewrite are put back as they were before it. No file is removed. No other file
is touched: a file changed, added or removed elsewhere since the round began is named and left as it is. Before
a file is put back, the text it has (the round's edits, and any edit made by hand since) is copied to
`overwritten/` in the round's directory, so nothing written by hand is lost; the report names the files and that
directory. The round's ledger is moved into the checkpoint. Every stop says how many verified rounds are kept,
that their edits (and nothing else of the label) are in the working tree, and the exact command that continues.
A round that deletes nothing, or a plan that already failed on the same tree with the same tools and ledgers,
stops as no progress. The checkpoint keeps the merges of such a round, and a later `plan` on the same tree, tools
and ledgers does not count them as supported: it lists them as `tried in LABEL round N and taken back: <the
engine's reason>` and ends `blocked`, because each needs a hand merge or an entry in `ledger/kept.json`. A change
to any Lean file of the tree, to a ledger, to `negative_controls.json` or to the tools makes them count as
supported again. When no supported
merge is left, the account and the index are refreshed.

**What a stop leaves unsaid elsewhere.** A run that stops, or that holds only part of the tree, does not refresh
the stored index and the account, and says so in its last lines: they describe the tree before the deletions the
label has kept, so `existing.py name` still shows the deleted names as live declarations until an apply over the
whole tree runs to its end (it refreshes them whatever its verdict). Every apply that kept a round also lists the
files it rewrote. The engine changes declarations and the names their callers use and nothing else: the prose
and the headers of those files were not edited, and they should be read.

**While it runs.** A plan or an apply of a large target takes minutes, and a client stops waiting after about
one: that is normal. The job goes on, and a client timeout stops nothing. `status` answers at once and says which
of three holds. *Running*: `RUNNING: apply --label L has been running since T; stage: round 2: the engine at work
on the tree (since T2)`; a second plan or apply is `refused` until it ends. *Finished*: the last result with its
verdict line. *Interrupted*: the run ended without a result (its process and its tools are gone), at the stage
named; what it built is kept, a plan is simply run again, and an apply continues with `--resume`. Running is told
from interrupted by a lock the run and its tools hold, never by a process id. What `status` prints ends with what
matters most, because the Lab returns the end: the checkpoints come first (one line each, the most recent in
full), then the last finished result with its verdict line, then the `RUNNING` or `INTERRUPTED` lines when there
are any. A candidate foundation's runs keep
their marker, results and checkpoints in the candidate's own scratch directory, so ask `status` the way the run
was started (`candidate.py run ... -- consolidate.py status --expect-build <id>`).

**Checkpoints.** Everything the routine keeps is in the scratch directory, under `consolidate/`: `last.json` (the
last result), `running.json` and `RUN.lock` (the run at work, removed when it ends), `results/` (clean results
and the inputs they were found on), `logs/` (each stage's output), `lookup/` (what the lookup in the stored index
read) and `apply/LABEL/` (`state.json`; per round, `pre/` with the text of every file the round changed as it was
before the round, `overwritten/` with the text a rollback replaced, and the ledger of any round that was not
kept). `status` reads them. A clean result is reused, without building, as long as the files of its affected set,
the dump they were compared in (so a file elsewhere that was built since, perhaps with a copy), the maintained
subjects, the foundation build, the tools, the settings, `negative_controls.json`, the lists that cut the index
(`population.json`, `population.workspaces.json`, `alternates.json`), the stored index that was asked about
copies elsewhere and the ledgers are what they were; an
`apply` reuses its result only for the same index directory, the same `--include-unpublished` and `--workspace`,
and the same revision. `--fresh` asks again.

**Whose index.** Only the adopted ordinary build (`server-ordinary`) writes the committed `index/` and the
account files beside the tools. Any other build writes them to a directory of its own, named by its build id
under the scratch directory (`candidates/<build id>/`), a candidate foundation to the index directory
`candidate.py` gives it, or to `--out DIR`; none of them can be the live directories. The index names a revision:
the last commit of the tree, with a note when that commit is not the whole story: the routine's edits are not
committed yet (run `apply` again after committing and the note goes), or, in a Lab job, the revision was named
by whoever ran the routine as the workspace's base. The final lines quote the note. It is refreshed only when the build holds the whole tree; otherwise the routine
says so, ends `incomplete`, and gives the `--resume --whole-tree` command that builds the rest. `index/REPORT.md`
then carries the routine's last result, so a reader with no tools sees the verdict. Only the account files this
run made are copied: `account.py residuals` is run again for the refresh, and `ACCOUNT.md`, `account.json` and
`account.names.json` are copied, and given to the index, only when this run made them with `account.py report`.
What an earlier run left in the scratch directory, which every build of the workspace shares, is moved to
`account/not-current/` there. If the destination already holds a before/after account that this run could not
make again, the verdict is `incomplete` and says so.

**What is not automatic.** Nothing runs at session start, on a hook or as part of a question. The routine does
not decide a family the engine leaves: a merge under another name, a justified difference and a hand migration
remain a person's decision, recorded in a ledger. It does not commit, publish, adopt or release, does not change
the foundation, and does not publish the refreshed index (commit `index/` as
[the refresh steps](#the-index-and-how-it-is-refreshed) say). The before/after account needs
`baseline.declarations.json`, and in a job without git also `--base-stats FILE`.

**Its tests.** `tests/consolidate_test.py` makes a small checkout of its own in a temporary directory (the tools,
a tree of nine files, a foundation of one module compiled on the spot, a git repository) and runs the routine
there, one process per call: plan, apply, reuse and what ends it, a failing file, a negative control (failing,
compiling, absent), a file the finder could not read, a blocked family, an interrupted round, each check of a
round failing in turn (through the real engine with one planted fault), an engine that outlives the routine, a
hand edit before a resume, two labels, a git that cannot answer, declared history, pinned material, a checkout
without git, stale account files, a plan after a round that was taken back, a copy in a file that is not built
(found through the stored index, and what is said without one), a maintained file outside the tree that fails,
is declared, or is broken by a round, and `status` while a run is at work. It needs only `lean` on the PATH (or a
Lab foundation) and git, takes about twenty minutes, and skips that part elsewhere; its checks of where results
go, of the rollback, of the pinned guard, of the maintained files' coverage, of running against interrupted, of
the report's length and of what is said without a tree or without Lean run anywhere, CI included.

**Where the tree is.** The routine reads the tree named by the `tree_root` setting, a directory of the checkout
that holds these tools. A checkout without that directory has no tree, and `plan` says so and points to
`existing.py`. A repository that holds only Lean does not carry these tools: the routine runs on it when it is
placed inside a checkout of this repository and named by `tree_root`. Its module names are then its paths under
that root, and its own git answers for its state. The foundation's own Lean is not a tree in this sense; a
candidate foundation is used through `candidate.py`.

## Continue a run

Use the existing Lab workspace and its pinned build, or create a workspace from the exact published revision
of the tree. Record the workspace name, current source revision and working-tree state, published branch and commit,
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

`tree.py`'s own header lists `--keep-going` for `build`. The build takes no such option and rejects it: it always
goes on past a file that fails, records the failure and marks what imports it `blocked`.

The default output is `.work/consolidation`, which Git ignores (an existing `.work/ce36` is used instead). `build/BUILD.json` records the exact foundation ID,
the Lean and Lake pins, the source and tool hashes, the selected modules (including dependency closure), and
the digest of `build/STATUS.json`. Git metadata can be outside the job sandbox. In that case the checkout field
is empty and the receipt identifies the source by content. Keep the Lab's workspace identity alongside it.
`dump/INDEX.json` ties elaborated declarations back to that build and the maintained-source input hash.
Families and coverage carry this provenance. `server-ordinary` identifies the foundation named by the checkout's
adopted release. An explicitly selected alternate workspace pin produces `server-alternate` evidence. The
successor tree and any proposed changes to it are candidate work in either workspace.

Use the job result and the matching completed receipt to confirm a stage finished. A client timeout leaves the job's
outcome open. Check for its completion before retrying. For the routine a client timeout is normal on a `plan` or
an `apply` of any size: the job continues, and `consolidate.py status` says whether it is running (since when,
at which stage), finished (with its verdict) or interrupted. Server jobs have time and resource limits. A build retry
reuses only matching compiled rows, and reruns failed compiles. Use `--only` batches and keep the same workspace
and output directories between jobs. Keep separate evidence directories for separately reviewed revisions or
foundations. Archive the completed build receipt and matching output before reusing its directory for other inputs.

`migrate.py plan` and `run` take `--touching-file LIST` (one tree path per line): only merges whose copy or
research survivor is in a listed file, and the merges those are stated over, are planned, and `run` requires and
rebuilds only the files that could be rewritten and what they import. The routine uses it for a target smaller
than the tree.

`migrate.py run --label NAME --expect-build BUILD_ID` changes the successor tree. Begin from a verified checkpoint
and a complete current build and dump. When the sandbox has no Git metadata, confirm the working tree through
the Lab before passing `--dirty`. Review the ledger and resulting branch as candidate evidence. Use
`migrate.py verify DUMP_BEFORE DUMP_AFTER` to compare two saved dumps.

## Building against a candidate foundation

A research workspace is created on one of the server's registered builds. A foundation commit that is not adopted
(an integration branch of Cascade, a release candidate before its build is registered) is not one of them, so
`candidate.py` compiles it inside the workspace: Cascade's `NATIVE/LEAN` at that commit goes into the workspace's
git-ignored scratch area and is compiled there, module by module, against the workspace build's own toolchain and
packages. Nothing on the server changes, nothing is published, and no permission beyond an ordinary research
workspace is used. The candidate must pin the same `lean-toolchain` and `lake-manifest.json` as the workspace's
build (so Mathlib is exactly the one it names); otherwise it is refused, and needs a registered build.

The sequence, for candidate commit `SHA` of Cascade and workspace `WS` (a research workspace created from the exact
revision of the tree to build). Step 1 runs where a checkout of Cascade is; the rest are `python_script` calls in
`WS`, script `CascadeMemory/consolidation/candidate.py`. Steps 1 to 4 are also one command from that machine:

    python3 CascadeMemory/consolidation/candidate.py prepare --workspace WS --cascade <Cascade checkout> \
        --commit SHA --commission C --participant-id P

It sends, stages and compiles, asks again while the build runs, and prints the build ID and the arguments of step 5.
Add `--with-tools` when the workspace's revision predates `candidate.py`: it first writes this checkout's `tree.py`,
`candidate.py` and `index.py` into the workspace as uncommitted files. The Lab calls it makes are `file_write` and
`python_script`, with a cloud session's own credentials or `CASCADE_LAB_TOKEN`.

| Step | Where | Command or arguments |
|---|---|---|
| 1. Send the sources | a machine with Cascade checked out | `python3 CascadeMemory/consolidation/candidate.py upload --workspace WS --cascade <Cascade checkout> --commit SHA --commission C --participant-id P` prints the source digest and the arguments of step 2 |
| 2. Stage them | `WS` | `["stage", "--commit", "SHA", "--tree-sha256", "<digest>"]` |
| 3. Compile the candidate | `WS` | `["build", "--commit", "SHA", "-j", "6"]` prints `build_id` when complete |
| 4. Read its build ID again | `WS` | `["id", "--commit", "SHA"]` |
| 5. Run any stage against it | `WS` | `["run", "--commit", "SHA", "--", "tree.py", "build", "-j", "8", "--quiet", "--expect-build", "<candidate build id>"]`, and likewise `finder.py dump`, `tree.py status`, `finder.py families`, and the rest of the table above |

- **The digest in step 2 is the content pin.** It is `release_check`'s `lean_tree_sha256` (every `.lean` file of the
  project by content and path). `upload` computes it from the commit; when a probe workspace of the same commit has
  a `RELEASE_CHECK.json`, compare the two, because that receipt is where the candidate's own rules (imports, books,
  `sorry`, axioms, the Audit) are checked. Staging is refused unless the uploaded sources have the stated digest.
- **Step 3 is the tree builder on the candidate's own files.** It compiles the libraries among the lakefile's default
  targets (their globs, with what they import) and writes `CANDIDATE.json` only when every one compiled. It is
  incremental; a request cut off by the gateway leaves the job running, so ask again (a second job answers
  `the build directory is in use` while the first runs) or read the state with step 4. Executables are not linked.
- **The build ID** is `candidate-<12 of SHA>-<16 hex>`: a digest over the declared commit, the source digest, the pins,
  every compiled artifact, the workspace build whose packages were used and the compiler. `tree.lean_env` recomputes
  all of it on every use and reports the kind `server-candidate`; any difference is a refusal.
- **A candidate is never the default.** A tool sees it only when started through `run` (which sets
  `CASCADE_CONSOLIDATION_CANDIDATE` for that one command) and given `--expect-build` with the candidate's ID. The
  same tools started directly in the same workspace use the workspace's adopted build as before. With a candidate
  selected the adopted Cascade is not on Lean's path at all: a module the candidate lacks is an error, not a fallback.
- **Results stay with the candidate.** Under `run` the scratch directory is `.work/candidate/<12 of SHA>/data` and the
  index directory `.work/candidate/<12 of SHA>/index`; `lean_env` refuses a candidate whose results would go to
  `.work/consolidation`, `.work/ce36` or the committed `index/`. Receipts, dump and families carry the candidate's
  build ID and kind, and `families.py` treats only `server-ordinary` as the adopted foundation.
- **A later commit of the candidate** repeats steps 1 to 5 with the new `SHA`: it gets its own directory and build
  ID, and the earlier candidate and its results are untouched. A candidate belongs to the workspace it was compiled
  in, so a new revision of the tree in a new workspace prepares it again (about ten minutes for Cascade today).
- **A changed tool is a changed build.** The tree builder's receipts carry the hash of `tree.py`; after replacing it
  in a workspace, the tree is compiled again. A completed candidate is not: `build` checks and reports it.

What this establishes: the research tree and the maintained subjects elaborate, or fail to, against the candidate's
compiled libraries on the server. What it does not: it is not a Lake build, a native check or an adoption, and the
committed index and the ordinary directories still describe the adopted build.

Other routes, and where they stop today:

- `workspace_create(build=…)` takes only a build registered in `VERSIONS.json` and installed by a deploy
  (`build … is not present on this server`). A registered candidate build is the Owner's step; with one, a
  workspace created on it is the existing `server-alternate` kind and needs none of this.
- A probe workspace (`release_workspace_create(probe=true)`, `release_check`) builds the candidate with Lake and
  checks its rules, and `python_script` runs there, but its checkout is Cascade's: the tree and tools would have to
  be written into it file by file, would enter the source patch every later receipt keeps, and its build ID
  (`release-<Mathlib shelf>`) names no foundation. Use the probe for the receipt, and this route for the tree.
- `release_check` with default targets links Cascade's executable, which needs native objects of every Mathlib
  module it imports; the shelf holds those of the adopted release only. A candidate that imports a further Mathlib
  module passes with library targets (`["Books", "Cascade", "Organization", "Audit"]`) and fails on the executable
  until a build for it is registered.

## Acquire inputs or replay saved ones

Git-only operations require a full clone holding the history they read. For a fresh population, fetch all branch
heads and tags, then run `assemble.py pin --out FILE` in that clone. For replay, use the saved `population.json`
and resolve its exact ref commits and admitted blob IDs. `assemble.py tree --population FILE --root DIR` writes
the pinned files without fetching or running Lean. Use a clean assembly directory and normalize imports before
compiling a freshly assembled tree. A continuation of the consolidated tree starts from its published Git revision.
To prepare the before/after account for the sandbox, run `account.py base-stats --base FULL_SHA --out FILE` in
the Git clone holding that baseline. Run `account.py report --before SAVED_DECLARATIONS --base-stats FILE` in
the workspace holding the current build and dump. Account files are written under `account/` in the data directory.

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

The server has no store made for such inputs, so they are kept as untracked files of a Lab workspace that is
never published: the sealed backup carries the untracked files of live workspaces, and nothing git-ignored
(`.work/` included). The inputs of the population indexed here are in workspace `eng-do-not-publish-ce36-inputs`
under `private-inputs/ce36-sweep/`; its `DO-NOT-PUBLISH.md` says what they are and `private-inputs/verify.py`
checks their digest. Reassemble them into a git-ignored directory of the workspace where the tools run.

For reconciliation use a saved CE-35 recovery snapshot. `sources.py citations` takes that snapshot's
`objects.json` and saved Lab status, and `finder.py coverage --sweep FILE` reads the exact saved `sweep.jsonl`.
Retain these inputs with the receipts for the run. Coverage that cannot resolve an experimental commit's blob has
only a name and path for comparison. A sweep foundation member can be matched only against the same adopted build.

Independent CI or deliberate portable reproduction can opt in with `CASCADE_CONSOLIDATION_PORTABLE=1` and
an absolute `CASCADE_FOUNDATION` path to a prebuilt project. Put its installed toolchain on PATH and keep
its output distinct using `CASCADE_CONSOLIDATION_DATA` (default `.work/consolidation`) or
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
