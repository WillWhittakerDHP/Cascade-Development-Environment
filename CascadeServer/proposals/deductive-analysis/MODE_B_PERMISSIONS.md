# Mode B (real substitution): permission model

*Decision sheet D2 (#251). Enabled by the engineering closeout of 8 December 2026 (probes with `lean`, one release build slot by default); the differences from #251 are listed at the end.*

## What Mode B is

Mode B gives an investigator a release-shaped checkout of Cascade itself, called a **probe**. In it they can replace a declaration with a candidate, rebuild, and get the same release receipt a real candidate gets. That verifies, or refutes, what `lab dir compare` (Mode A) predicted. It is a general experimental capability, not only for consolidation.

## Who may do what

| Action | Permission | Notes |
|---|---|---|
| Create a probe: `release_workspace_create(ws, "probe/<name>", probe=true, commission=…, participant_id=…)` | `lean` | `lean` is the same permission that already creates research and release workspaces. No new grant is needed, and none is added. The probe starts at the adopted release's tag (`tag:v1.0.1` today, from VERSIONS.json); `base` may instead name a branch, `tag:<name>` or a full commit. It records its commission, participant, base and base commit. |
| Edit and build it: `file_*`, `lake`, `beam`, `lean_snippet`, `release_check` | `lean` | `release_check` is serialized with all other release builds. |
| Publish it | **nobody** | `release_publish` refuses a probe *before* checking permissions, so even the Owner's `release` connection cannot publish one. |
| Retire it | as for any workspace, and automatically | The gateway retires a probe after **14 days unused**, checking at start and every six hours. Files are kept under `.retired`, and every run's receipt is kept in the gateway's state (`release-receipts/<ws>/`). Release (candidate/port) and research workspaces are not retired this way. |

A probe gains no release-publishing authority and no adoption authority. Adoption remains a separate act by the Owner, and nothing in Mode B registers, verifies or adopts a build.

## Why a probe can never be published: four mechanisms, not only its name

1. **Metadata flag.** The workspace record carries `probe: true` and `publishable: false`. `release_publish` and the internal `push` both refuse when they see the flag, and they look at the flag first. Renaming the branch to `candidate/*` in the record does not get past it; a test covers that case.
2. **Branch rule.** A probe branch must be `probe/<name>`. The pattern for publishable branches (`candidate/*`, `port/*`) excludes `probe/*`, and `push` refuses any branch outside that pattern.
3. **No push URL.** The probe's private git directory has its push URL set to `no-push://…`. A push that somehow got past the checks above would still fail.
4. **Probes are never pushed anywhere.** A `probe/*` branch exists only on the server, never on GitHub.

Investigators have no git shell in a workspace. `lake`, `beam` and `lean_snippet` cannot run `git`, and the git directory is not inside the sandbox.

## Verification reused, and one receipt that cannot be misread

`release_check` builds the probe's default targets, which include Cascade's own `Audit` (route links, route independence, the axiom audit, compiler substitutions). After a successful build it also runs the following on probes and candidates alike:

- `check_imports.py`, the import rules R1–R6, on the compiled import graph (`scripts/ModGraph.lean`), giving the total and up to 200 violations listed;
- `check_books.py`, the Book I/II boundary;
- `book_partition.py`, which places each module in Book I, Book II or combined, with counts (reported, not judged);
- a count of `sorry` warnings (both Lean wordings);
- **the per-declaration axiom comparison with the adopted build**, below.

The receipt (`CASCADE-RELEASE-CHECK-2`) separates these so that a successful build cannot be read as a passed check:

| Field | Meaning |
|---|---|
| `build_ok` | The build alone succeeded. |
| `rules` | `imports`, `books` and `no_sorry`, each `passed`, `failed` or `unchecked`, with why. A rule that could not run is `unchecked`, never `passed`. After a failed build every rule is `unchecked`. |
| `ok` | True only when the build succeeded **and** every rule in `rules` passed. |
| `outcome` | The same in words, e.g. "not passed: the build succeeded, but failed: imports; unchecked: books". |

### Per-declaration axiom comparison (automated)

One extractor (`CascadeServer/sandbox/axiom_map.py`) lists `#print axioms` (Lean's `collectAxioms`) for every theorem, definition, opaque constant and axiom of the build's own library modules. Deploy step 55 runs it once on each verified foundation build, giving the adopted build's baseline in `shared/directory/<build_id>/axioms/`, with a digest. `release_check` runs the same extractor on the probe after its build: 16,010 declarations in about 4 s on 1.0.1.

The receipt's `axiom_comparison` then names:

- the baseline (build id, digest, extractor);
- every declaration whose axioms changed, with what it gained and lost;
- declarations the probe adds, and declarations it no longer has;
- any axiom beyond `propext`, `Classical.choice` and `Quot.sound` (e.g. `sorryAx`).

The receipt lists up to 200 of each, and the kept receipt has them all. The comparison is reported as unchecked, with the reason, when the baseline is missing, does not match its digest, or came from another extractor version. This is the comparison that verifies what Mode A (`lab dir compare`) predicted about downstream axioms. The investigator no longer runs `#print axioms` by hand.

## Resources

- Release builds, probes and candidates alike, are **serialized**: one at a time by default (`CASCADE_RELEASE_BUILD_SLOTS=1`).
- When the slot is busy, the call returns at once and builds nothing. The reply names what is running: the workspace, whether it is a probe, who started it, its commission and when it started. Builds are not queued, so no tool call waits for an hour.
- Each receipt records `build_secs`, total `secs` and `resources`:
  - `largest_process_rss_mb`, the peak resident memory of the largest single process (from getrusage of the job's children);
  - `cpu_secs`.

  Lake runs Lean processes in parallel, so the job's total peak can be higher than the largest process. The job's cgroup limit still applies.
- **Measured, 7 Dec 2026.** A cold release build of Cascade `main` (1.0.1, Lean 4.36.0) against the shelf took **440 s**: 3,852 Lake jobs, no fetch, every check passing.
- The slot count should be raised only from the resource fields of real receipts.

## Also fixed in passing

`release_check` counted `sorry` warnings with Lean 4.35's wording only. Lean 4.36 prints the name in backticks, so every 1.0.1 receipt reported `sorry_warnings: 0` whatever the build contained. The count now matches both wordings.

## Differences from the model approved in #251

| Approved (#251) | As built | Why |
|---|---|---|
| Created with `experiment` | Created with `lean` | The closeout handoff (8 Dec) specifies `lean`. `lean` already creates research and release workspaces, and a probe can publish nothing. |
| A separate `probe_check` | `release_check` on a probe | The same build, Audit, rules and receipt as a candidate's. The receipt says `probe: true`. |
| One build at a time, with the queue position shown | One build at a time, refused at once, naming the running build | A queued tool call would wait up to an hour. Nothing is queued, so there is no position. |
| Not retired while the creating commission is open (optional) | Not implemented: 14 days unused retires a probe whatever its commission | Optional per the Owner. Any use (a check, a file write) resets the clock. |
| Peak memory per receipt | Largest single process's peak memory, plus CPU and wall time | Measured inside the job, without new privileges. The cgroup total is not read. |

## The decision this needs

Adoption stays the Owner's. Nothing in Mode B registers, verifies or adopts a build.

If any row above should follow #251 as written, say so. Otherwise this is the model deployed.
