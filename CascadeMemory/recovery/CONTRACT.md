# Recovery map: shared contract (CE-35)

Working contract between the stages of the population-wide recovery map (design §12, issue #458). The lead owns this
file; a stage that needs it changed asks the lead. It is replaced by `README.md` when the map is assembled.

## Rules for every stage

- Read-only towards every source: research memory, the case bank, workspaces, subjects, the foundation. A stage
  writes only under the data directory and its own files here. No `research_record`, `research_maintain`, `bank_*`
  writes, `sweep_mark`, workspace publishing or deploys.
- Deterministic. Standard library Python 3 only (as `memory.py`). No model call, no network after `pull`. The same
  snapshot gives byte-identical output: sort everything, no timestamps inside outputs (only in `pins.json`).
- Never guess. A thing that could not be read, resolved or classified is reported as such with the reason
  (`unknown`, `unread`, `unresolved`), and counted separately. An absent citation or failed read settles nothing.
- Exact pins everywhere: memory commit, record `revision`, repository commit + path, release tag, workspace + branch.
- Card text and generated evidence stay out of this public repository. Code, tests with synthetic fixtures and
  aggregate counts may be committed. Real card ids may appear in code and tests only where the design or an issue
  already names them.
- Acquisition calls that accept attribution carry the explicitly supplied commission and participant. Calls that read the status of a selected commission keep that commission argument. See [acquisition and replay](README.md).

## Layout

```
CascadeMemory/recovery/            code (this repository)
  common.py                        lead: paths, canonical JSON, ids, finding writer (do not fork these helpers)
  pull.py                          engineer-1: snapshot of every input
  account.py, baseline.py          engineer-1: reconciliation of totals; §12 fixed-population measures
  objects.py (+ helpers)           engineer-2: Lean objects, names, uses, dependencies, duplicate candidates
  text.py (+ helpers)              engineer-3: residue, in-record items, material without Lean, vocabulary
  names.py                         engineer-4: environment names, consumers, release effects (§13)
  decide.py, view.py               engineer-7: decision queue and the one navigable view
  run.py                           lead: runs the stages in order, rerun and changed-input checks
  tests/                           each stage's own test file, synthetic fixtures only

$CASCADE_RECOVERY_DATA             explicit private durable storage, never committed
  snapshot/<snapshot-id>/          unique sealed acquisition, written by pull.py only
    manifest.json                  SHA-256 inventory of captured inputs and pins
    history.git/                   standalone Git history for the captured refs and cited commits
    repo/, foundation/             captured repository and selected foundation inputs
    pins.json                      every pin and input digest; the only file with wall-clock times
    records.jsonl                  one record per line, every record in the memory at the pin (see below)
    sweep.jsonl, expindex.json, workspaces.json, lab_status.json, ...   other server inputs, as pulled
  map/<snapshot-id>/
    <stage>.json                   the stage's tables and measures
    findings/<stage>.jsonl         the stage's findings (format below)
    decisions.json, index.html, SUMMARY.md       decide.py / view.py
```

`records.jsonl`, one JSON object per line, sorted by `id`:

```
id, kind, grade, state, version, version_flag, concepts[], title, body (full Markdown),
frontmatter{} (complete, as stored), relations_out[] (from frontmatter), inbound[],
citations[] ({decl, source, build, path, ...} exactly as the record cites its Lean; [] if none),
revision (the record's revision id), revisions[] (id, when, why, by: metadata; text optional), reviews[],
former_ids[], origin_commissions[], source_commissions[], file,
current (bool: is it a current card at the pin), retired/superseded_by where the memory says so,
maintained (the server's generated field, if any), read: "ok" | "unread:<reason>"
```

A field the server does not give is absent, never invented; `pins.json` lists which fields were available.

`<stage>.json` carries at least the following, so the view can show any stage without knowing it (a stage may add
its own keys beside them for other stages to read):

```
stage, snapshot (memory commit), inputs {name: digest or pin},
measures  [{name, value, unit, status: measured | estimate | unknown, note}]      an unknown has value null
tables    [{id, title, columns[], rows[][], note}]     rows sorted; cells are strings, numbers or
                                                       {card: id} / {decl: name} / {file: path, pin} links
unknowns  [{what, why, count}]                         what the stage could not read, resolve or classify
```

Every stage's command line: `python3 CascadeMemory/recovery/<stage>.py [--snapshot ID] [--out DIR]`. Use `run.py replay --snapshot ID` for a verified full map
from a sealed acquisition. Individual stages exit 0 with their counts.

## Findings

Every stage reports what it found in one format, so the decision queue can be generated from facts.
`findings/<stage>.jsonl`, one object per line, sorted by `id`:

```
id        common.finding_id(kind, members): stable across reruns while kind and member keys are the same
stage     objects | text | names | account | ...
kind      the stage's own vocabulary, e.g. identical-statement, copied-definition, differing-hypotheses,
          name-collision, synonym-candidates, historical-residue, missing-evidence, unplaced-inquiry,
          account-boundary, env-name, release-effect
class     identity | conditional | similarity | residue | evidence | placement | naming | release | accounting
          identity: same statement or definition, checked exactly (say how: elaborated types, normalized text)
          conditional: equivalent under stated assumptions, or one a special case of the other: name them
          similarity: wording or shape only. A similarity never licenses a merger
members   [{type: card|decl|file|name|subject|workspace|commission, key, pin, label}]
grounds   {…} exactly the content this finding rests on (revisions, statement text hashes, pins).
          common.grounds_digest(grounds) decides whether a retained decision reopens: keep it minimal and exact
summary   one plain sentence
evidence  [{what, source (exact pin or path), excerpt}]   excerpts short; full text stays in the snapshot
example   a distinguishing example or counterexample if one is at hand, else absent
reach     {cards, decls, callers, subjects, …}  counts of what a choice here touches
at_risk   what could disappear or be lost if this were consolidated carelessly (text), or absent
work      mechanical | specialist | owner | unexamined
group     a key shared by findings that ask the same choice (repeated cases are decided once)
needs     [finding ids or group keys that should be decided first]   optional
```

## Decisions (engineer-7, with the lead)

A decision is generated from a group of findings. Its id comes from the group key; its grounds digest from its
members' grounds. A choice already made is read from where it lives, never from a file kept by hand here:

- a research record of kind `decision` whose body carries a line
  `recovery-decision: <decision id> grounds=<digest> choice=<option>` (read from `records.jsonl`);
- a subject's `legacy.json` disposition for a card (`CascadeMemory/subjects/*/legacy.json`);
- a sweep candidate's mark (`sweep.jsonl` state: promising, examined, rejected).

A retained choice whose recorded grounds digest still matches is shown as decided and left alone; one whose digest
differs is shown reopened with what changed. Tests use a synthetic records file, never a second register.

## Counting rules (baseline)

Design §12 "Establish the baseline": pin the population, treatment revisions, foundation, exclusions and counting
rules; separate authored text from generated output; count shared material once; report estimates, validated
replacements and realized reductions separately; an unread source stays unknown. No reduction target.
