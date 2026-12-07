# Mode B (real substitution): permission model

*Decision sheet D2. The Owner asked for this report before Mode B is enabled. The code is on PR `eng/mode-b`; nothing here is deployed until that PR is merged and deployed.*

## What Mode B is

Mode B gives an investigator a release-shaped checkout of Cascade itself, called a **probe**. In it they can replace a declaration with a candidate, rebuild, and get the same release receipt a real candidate gets. That verifies, or refutes, what `lab dir compare` (Mode A) predicted. It is a general experimental capability, not only for consolidation.

## Who may do what

| Action | Permission | Notes |
|---|---|---|
| Create a probe: `release_workspace_create(ws, "probe/<name>", base, probe=true)` | `lean` | `lean` is the same permission that already creates research and release workspaces. No new grant is needed, and none is added. |
| Edit and build it: `file_*`, `lake`, `beam`, `lean_snippet`, `release_check` | `lean` | `release_check` is serialized with all other release builds. |
| Publish it | **nobody** | `release_publish` refuses a probe *before* checking permissions, so even the Owner's `release` connection cannot publish one. |
| Retire it | as for any workspace | The 14-day idle retirement applies, files are kept under `.retired`, and receipts are kept. |

A probe gains no release-publishing authority and no adoption authority. Adoption remains a separate act by the Owner, and nothing in Mode B registers, verifies or adopts a build.

## Why a probe can never be published: four mechanisms, not only its name

1. **Metadata flag.** The workspace record carries `probe: true` and `publishable: false`. `release_publish` and the internal `push` both refuse when they see the flag, and they look at the flag first. Renaming the branch to `candidate/*` in the record does not get past it; a test covers that case.
2. **Branch rule.** A probe branch must be `probe/<name>`. The pattern for publishable branches (`candidate/*`, `port/*`) excludes `probe/*`, and `push` refuses any branch outside that pattern.
3. **No push URL.** The probe's private git directory has its push URL set to `no-push://…`. A push that somehow got past the checks above would still fail.
4. **Probes are never pushed anywhere.** A `probe/*` branch exists only on the server, never on GitHub.

Investigators have no git shell in a workspace. `lake`, `beam` and `lean_snippet` cannot run `git`, and the git directory is not inside the sandbox.

## Verification reused (no new checks)

`release_check` builds the probe's default targets, which include Cascade's own `Audit` (route links, route independence, the axiom audit, compiler substitutions). For both probes and candidates it now also runs Cascade's own scripts on the compiled import graph (`scripts/ModGraph.lean`):

- `check_imports.py`, the import rules R1–R6, giving the total and up to 200 violations listed;
- `check_books.py`, the Book I/II boundary;
- `book_partition.py`, which places each module in Book I, Book II or combined, with counts.

If a script cannot run, the receipt says "unchecked", never "passed".

To compare against Mode A, the investigator runs `release_check` on a probe of the base and on the substituted probe, then reads the two receipts. Per-declaration axioms after the substitution come from `#print axioms` through `lean_snippet` on the probe.

## Resources

- Release builds, probes and candidates alike, are **serialized**: one at a time by default (`CASCADE_RELEASE_BUILD_SLOTS=1`).
- A second build is refused at once with a message to retry, rather than queued, so that no tool call waits for an hour.
- **Measured, 7 Dec 2026.** A cold release build of Cascade `main` (1.0.1, Lean 4.36.0) against the shelf took **440 s**: 3,852 Lake jobs, no fetch, every check passing. That is about 7½ minutes, well inside the job's one-hour limit, and later builds are incremental. Memory was not measured separately. The server has 12 GB, and nothing else was running.
- The slot count should be raised only from measured memory and CPU under real use, not from today's allocation (the server has 12 GB).

## Also fixed in passing

`release_check` counted `sorry` warnings with Lean 4.35's wording only. Lean 4.36 prints the name in backticks, so every 1.0.1 receipt reported `sorry_warnings: 0` whatever the build contained. The count now matches both wordings.

## The decision this needs

Enable Mode B as described: probes for every `lean` connection, never publishable, builds serialized one at a time.

The code is ready behind the deploy. If you approve, engineering merges and deploys it, with e2e covering creating a probe and the refusal to publish one. If you want probes restricted further, for example to an `experiment` grant instead of `lean`, say so before the merge.
