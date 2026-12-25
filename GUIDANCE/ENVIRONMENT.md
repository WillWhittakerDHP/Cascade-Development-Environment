# Environment and verification

[Repository front door](../README.md) · [Source and evidence](SOURCE_AND_EVIDENCE.md) · [Lab capabilities](../CascadeLab/CAPABILITIES.md)

CascadeLab supplies research instruments; CascadeRuntime supplies pinned Lean, Mathlib and compiled resources. Their versions and source selections are recorded in [VERSIONS.json](../VERSIONS.json).

## Ordinary research: the research server

Ordinary work runs on the persistent [research server](../CascadeServer/README.md). There, Lean, the full Mathlib library, the compiled adopted release, Lean Beam, CascadeLab and the case bank are already in place. Open a workspace and work over MCP or the `cascade-lab` client. The client can orchestrate Git and edit software. Mathematical work, including engineering on the corpus, uses a persistent server workspace.

**Which mathematics.** Adopted mathematics is versioned as Cascade releases in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade). `VERSIONS.json` → `cascade.active_release` is the one pointer to it, resolved by [`scripts/cascade_versions.py`](../scripts/cascade_versions.py). **The active release is <!-- pointer:active_release -->1.0.1<!-- /pointer -->**, ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->` (Lean 4.36.0, Mathlib v4.36.0). A release can have several computational builds, and ordinary work uses the one the release names as its `ordinary_build`, which must be verified. A build's status records how its build went and never selects it, so marking a build verified adopts nothing; changing `ordinary_build` is an adoption, the Owner's. Experimental mathematics is compiled and compared on branches and is never adopted by being built.

Everything else — CascadeLab, CascadeRuntime, the session scripts, the research runner and CI — works on **the same one foundation**: the source of `cascade.active_release`, resolved through [`scripts/foundation.py`](../scripts/foundation.py). Nothing needs to be set for ordinary work; another registered foundation is used only when a command names it with `--foundation ID`.

**Where work starts.** A commission works in a workspace of its own, which its lead makes and its participants share. First ask `workspace_list(commission=…, participant_id=…)`. Resume only a workspace based on the current repository. After replacement, preserve unpublished work separately and create a fresh workspace from the new main. For a current workspace, use `workspace_create` under its name: `workspace_status` then shows its branch, build, head and local changes, and its files are there to read before you edit. Otherwise `workspace_create(workspace="cascade-research", commission=…, participant_id=…)` makes one from the present `main`, on the commission's own branch. When that name is in use by other work the refusal lists the others (`cascade-research-2` and on); take the next one, and use that name from then on. Coordinate edits with the other participants. A workspace holds Lean, instruments and data. It takes no prose file, and one that a job leaves behind goes when the workspace is taken up again. Comments in unfinished Lean do pass to whoever leads the commission next: the server cannot tell them from the work. Another commission's workspace is not read from yours. Work without a commission uses the same calls without the two fields, and its workspace opens only by the `ws` that `workspace_create` returned, a name and a key; without the key it is lost to you. Once a workspace's work is published, or its commission has ended, it is handed on by itself. Use `cascade-probe` for Mode B tests. After checking the intended changes, `workspace_publish` pushes the workspace to its own branch. Mathematics reaches the corpus through a commission's [revision](README.md#where-a-phase-a-b-or-c-commissions-work-lives).

**Usage is recorded.** The gateway records every tool call: tool, connection, workspace, commission and participant (when the call gives them), the Lab instrument, outcome and duration, never text or bank arguments. `lab_usage` reports it. Inside a commission, leads and specialists pass `commission` and `participant_id` on reads too, so the record shows which instruments served which investigation.

## Portable verification and reproduction

Use the local setup for deliberate independent verification, reproduction or disaster recovery.

```sh
scripts/session-check.sh            # check an existing portable installation
scripts/provision-session.sh        # restore the verified portable artifacts
```

The check names the selected foundation and confirms that its archive, scratch source, Lean toolchain, package pins, compiled build key, directory index and the Lab's own sources all agree. Add `--strict` for a nonzero exit when something is not ready. State lives in `$CASCADE_HOME` (default `~/.cascade`), outside the checkout. `scripts/provision-session.sh --full` adds the full pinned Mathlib cache for imports beyond the foundation's own import closure; the research runner does this itself when asked for `--full`.

## Which foundation, and where it is recorded

`VERSIONS.json` registers each foundation once — its exact archive, native manifest, file count, runtime lock and compiled resources — and `cascade.active_release` names the release whose `source` is in force (there is no second pointer). [`scripts/foundation.py`](../scripts/foundation.py) is the single resolver every tool uses:

```sh
python3 -I -B scripts/foundation.py show     # the selected foundation and its identities
python3 -I -B scripts/foundation.py list     # every registered foundation
python3 -I -B scripts/foundation.py check --all   # archives, lock digests and build keys agree
```

Each foundation keeps its own scratch source (`$CASCADE_HOME/lab-work/foundations/<id>-<manifest>/`), compiled build, directory index and bundle directory, so selecting another one never reuses a cache that belongs to a different source. A mismatching tree, lock, index or build key is refused with the command that repairs it; no tool falls back to another foundation.

**Reproduction.** Every entry point accepts `--foundation ID`: for example `scripts/provision-session.sh --foundation ID`, `cascadelab --foundation ID selftest --lean`, `scripts/cascade-verify.sh routine --foundation ID`. Outputs name the foundation they were made with.

**Adopting a future foundation.** Register it first: add the exact archive under `sources/`, add its runtime lock under `CascadeRuntime/locks/` (same toolchain and pins unless they change), publish its compiled `n-build` and native `closure` as release assets with a `BUNDLE.json` whose artifacts name their releases, and add a `foundations` entry with those digests. `scripts/foundation.py check --all` recomputes the build key from the lock and confirms the bindings. Adoption is then a new Cascade release naming it as its `source` and its `ordinary_build`, and the one-line change of `cascade.active_release`. Adopting another build of the same release is the one-line change of that release's `ordinary_build`. Sessions, the Lab, the runtime, the research runner and CI follow it; every source-bound cache and CI cache key changes with it.

## Claude Code cloud setup

Repository startup runs the commission and compaction hooks. `scripts/cloud-setup.sh` exits successfully without preparing a local runtime. Existing environment settings that invoke it can clear that setup command in the cloud environment itself. Service connections and any other external environment settings are managed by the client or its operator.

## What verification checks

| Path | What runs | Meaning |
| --- | --- | --- |
| [Routine integration](../.github/workflows/cascade-integration.yml) | Registry consistency for every foundation; the adopted foundation's verified cached runtime, Lab self-test, directory checks and source integrity | Checks tool integration; does not freshly check the foundation's proofs |
| [Foundation verification](../.github/workflows/cascade-release-verify.yml) | The foundation compiled fresh, every module replayed with `leanchecker`, native checks and negative controls, Lab and integrity checks | Fresh verification of the selected foundation; pinned Mathlib remains trusted from its official cache |
| [Toolchain smoke](../.github/workflows/lean-smoke.yml) | A separate small Lean/Mathlib project | Checks the toolchain and action, not Cascade mathematics |

Routine integration has path filters for its source and tooling. Foundation verification runs by manual dispatch or a push to `verify/canonical/**`. Both accept a `foundation` input for reproduction (empty means adopted). Session equivalents are `scripts/cascade-verify.sh routine` and `scripts/cascade-verify.sh release`, each with an optional `--foundation ID`.

A cached restore preserves its recorded verification provenance; it is not a fresh proof check. Each compiled cache comes from a pinned release job whose receipt's digest is recorded in `VERSIONS.json`.

## Tool references

For instrument schemas, commands and their limitations, use [Lab capabilities](../CascadeLab/CAPABILITIES.md). Source lookup is described in the [inheritance guide](../CascadeLab/docs/INHERITANCE_REVIEWER.md). Tool maintenance lives in the [Lab procedure](../CascadeLab/PROCEDURE.md) and [runtime guide](../CascadeRuntime/START_HERE.md); their manifests, locks and build keys identify delivered versions. Research methods and case draws are discussed in the [phase guides](README.md). Protected case material and session access to it are described in the [ledger guide](../ledger/README.md).
