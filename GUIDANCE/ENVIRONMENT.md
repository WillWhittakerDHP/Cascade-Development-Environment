# Environment and verification

[Repository front door](../README.md) · [Source and evidence](SOURCE_AND_EVIDENCE.md) · [Lab capabilities](../CascadeLab/CAPABILITIES.md)

CascadeLab supplies research instruments; CascadeRuntime supplies pinned Lean, Mathlib and compiled resources. Their versions and source selections are recorded in [VERSIONS.json](../VERSIONS.json).

## Ordinary research: the research server

Ordinary work runs on the persistent [research server](../CascadeServer/README.md). There, Lean, the full Mathlib library, the compiled adopted release, Lean Beam, CascadeLab and the case bank are already in place. Open a workspace and work over MCP or the `cascade-lab` client. The client can orchestrate Git and edit software. Mathematical work, including engineering on the corpus, uses a persistent server workspace.

**Which mathematics.** Adopted mathematics is versioned as Cascade releases in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade). `VERSIONS.json` → `cascade.active_release` is the one pointer to it, resolved by [`scripts/cascade_versions.py`](../scripts/cascade_versions.py). **Cascade 1.0.0 is exactly N-r2.** **The active release is <!-- pointer:active_release -->1.0.1<!-- /pointer -->**, ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->` (1.0.1, adopted by the Owner on 4 December 2026, is 1.0.0 carried to Lean 4.36.0 / Mathlib v4.36.0 with every statement unchanged). A release can have several computational builds (`1.0.0+lean4.35.0` verified; `1.0.0+lean4.36.0` [incompatible](../CascadeServer/MIGRATION_4.36.md)), and ordinary work uses the one the release names as its `ordinary_build`, which must be verified. A build's status records how its build went and never selects it, so marking a build verified adopts nothing; changing `ordinary_build` is an adoption, the Owner's. Historical identities (N, N-r1, N-r2) keep their names and exact pins. Experimental mathematics is compiled and compared on branches and is never adopted by being built.

Everything else — CascadeLab, CascadeRuntime, the session scripts, the research runner and CI — works on **the same one foundation**: the source of `cascade.active_release`, resolved through [`scripts/foundation.py`](../scripts/foundation.py). Nothing needs to be set for ordinary work; earlier foundations (original N) stay available with an explicit `--foundation N` for reproduction.

**Where work starts.** Resume the shared `cascade-research` workspace. Use `workspace_list(name_prefix="cascade-research")` and check `workspace_status` for its branch, build, head and local changes. Coordinate edits with other participants. If absent, create it once with `workspace_create(workspace="cascade-research")` from main. A matching repeat preserves the checkout. If the server specifies another slot, use that name. For older work, find its original checkout with `workspace_list(commission=…)` and inspect its files before continuing. Use `cascade-probe` for Mode B tests. After checking the intended changes, `workspace_publish` pushes there, and records cite the published commit (`exp:<commit>` with a path), which `source_read` and `inspect_experimental` read at that commit. Nothing is merged back into a shared research branch. [research/book-iii](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/research/book-iii) is frozen history: the earlier research sources (its [source guide](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/SOURCES.md)) and the earlier register, readable at their commits.

**Usage is recorded.** The gateway records every tool call: tool, connection, workspace, commission and participant (when the call gives them), the Lab instrument, outcome and duration, never text or bank arguments. `lab_usage` reports it. Inside a commission, leads and specialists pass `commission` and `participant_id` on reads too, so the record shows which instruments served which investigation.

## Portable verification and reproduction

Use the local setup for deliberate independent verification, historical reproduction or disaster recovery.

```sh
scripts/session-check.sh            # check an existing portable installation
scripts/provision-session.sh        # restore the verified portable artifacts
```

The check names the selected foundation and confirms that its archive, scratch source, Lean toolchain, package pins, compiled build key, directory index and the Lab's own sources all agree. Add `--strict` for a nonzero exit when something is not ready. State lives in `$CASCADE_HOME` (default `~/.cascade`), outside the checkout. `scripts/provision-session.sh --full` adds the full pinned Mathlib cache for imports beyond the foundation's own import closure; the research runner does this itself when asked for `--full`.

## Which foundation, and where it is recorded

`VERSIONS.json` registers each foundation once — its exact archive, native manifest, file count, runtime lock and compiled resources — and `cascade.active_release` names the release whose `source` is in force (there is no second pointer). [`scripts/foundation.py`](../scripts/foundation.py) is the single resolver every tool uses:

```sh
python3 -I -B scripts/foundation.py show     # the selected foundation and its identities
python3 -I -B scripts/foundation.py list     # every registered foundation and the recorded historical routes
python3 -I -B scripts/foundation.py check --all   # archives, lock digests and build keys agree
```

Each foundation keeps its own scratch source (`$CASCADE_HOME/lab-work/foundations/<id>-<manifest>/`), compiled build, directory index and bundle directory, so selecting another one never reuses a cache that belongs to a different source. A mismatching tree, lock, index or build key is refused with the command that repairs it; no tool falls back to another foundation.

**Historical reproduction.** Every entry point accepts `--foundation ID`: for example `scripts/provision-session.sh --foundation N`, `cascadelab --foundation N selftest --lean`, `scripts/cascade-verify.sh routine --foundation N`. Outputs name the foundation they were made with. `research-lean.py --historical B3-A01-patched-runtime` reproduces the patched-runtime route the B3 research checks used before this selection existed; `VERSIONS.json` records that route and the CascadeLab 1.0.0 / CascadeRuntime 1.0.0 default (original N) under `historical_selections`. Historical receipts keep the identities they name.

**Adopting a future foundation.** Register it first: add the exact archive under `sources/`, add its runtime lock under `CascadeRuntime/locks/` (same toolchain and pins unless they change), publish its compiled `n-build` and native `closure` as release assets with a `BUNDLE.json` whose artifacts name their releases (the [N-r2 cache release](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-nr2-foundation-1) is the model), and add a `foundations` entry with those digests. `scripts/foundation.py check --all` recomputes the build key from the lock and confirms the bindings. Adoption is then a new Cascade release naming it as its `source` and its `ordinary_build`, and the one-line change of `cascade.active_release`. Adopting another build of the same release is the one-line change of that release's `ordinary_build`. Sessions, the Lab, the runtime, the research runner and CI follow it; every source-bound cache and CI cache key changes with it.

## Reproduce Book III research checks

For a deliberate local reproduction, replace `BASE_COMMIT` with the starting commit from the original check and run from the repository root:

```sh
python3 -I -B scripts/research-lean.py plan --base BASE_COMMIT
python3 -I -B scripts/research-lean.py check --base BASE_COMMIT [--full]
```

`plan` previews the selection without provisioning. `check` includes changed research Lean, new untracked research files, relevant local dependencies and affected importers. Repeated `--file PATH` options select particular existing modules. The runner checks current research against the adopted foundation. It reuses the session's verified foundation when one is ready; otherwise it provisions it from the same pinned artifacts. `--full` provides Mathlib imports outside the foundation's closure and reuses an already full installation. Historical preparation, evidence and repair files are excluded from automatic selection and reported; deliberate checks of them use `--foundation` or `--historical`.

An empty selection reports a skip. A successful research check establishes fresh elaboration of the reported files against the named foundation; it does not recheck every inherited proof. Integration success says nothing about a new Book III proof.

## Claude Code cloud setup

Repository startup runs the commission and compaction hooks. The legacy `scripts/cloud-setup.sh` exits successfully without preparing a local runtime. Existing environment settings that invoke it can clear that setup command in the cloud environment itself. Service connections and any other external environment settings are managed by the client or its operator.

## What verification checks

| Path | What runs | Meaning |
| --- | --- | --- |
| [Research](../.github/workflows/research-lean.yml) | Selection and runner controls, register structure, adopted-foundation preparation or reuse, selected research elaboration | Checks the reported research scope; an empty selection skips runtime preparation |
| [Routine integration](../.github/workflows/cascade-integration.yml) | Registry consistency for every foundation; the adopted foundation's verified cached runtime, Lab self-test, directory checks and source integrity | Checks tool integration; does not freshly check the foundation's proofs |
| [Foundation verification](../.github/workflows/cascade-release-verify.yml) | The foundation compiled fresh, every module replayed with `leanchecker`, native checks and negative controls, Lab and integrity checks | Fresh verification of the selected foundation; pinned Mathlib remains trusted from its official cache |
| [Toolchain smoke](../.github/workflows/lean-smoke.yml) | A separate small Lean/Mathlib project | Checks the toolchain and action, not Cascade mathematics |

Research runs on PRs to `main` or `research/**`, pushes to `verify/research/**`, and manual dispatch. Routine integration has path filters for its source and tooling. Foundation verification runs by manual dispatch or a push to `verify/canonical/**`. Both dispatched workflows accept a `foundation` input for historical reproduction (empty means adopted). Session equivalents are `scripts/cascade-verify.sh routine` and `scripts/cascade-verify.sh release`, each with an optional `--foundation ID`.

A cached restore preserves its recorded verification provenance; it is not a fresh proof check. The N-r2 compiled cache was generated from the exact adopted source by a pinned release job whose receipt is the `FOUNDATION_RECEIPT.json` asset; its digest is recorded in `VERSIONS.json`.

## Tool references

For instrument schemas, commands and their limitations, use [Lab capabilities](../CascadeLab/CAPABILITIES.md). Source lookup and inheritance traces are described in the [inheritance guide](../CascadeLab/docs/INHERITANCE_REVIEWER.md). Tool maintenance lives in the [Lab procedure](../CascadeLab/PROCEDURE.md) and [runtime guide](../CascadeRuntime/START_HERE.md); their manifests, locks and build keys identify delivered versions. Research methods and case draws are discussed in the [phase guides](README.md). Protected case material and session access to it are described in the [ledger guide](../ledger/README.md).
