# Environment and verification

[Repository front door](../README.md) · [Source and evidence](SOURCE_AND_EVIDENCE.md) · [Lab capabilities](../CascadeLab/CAPABILITIES.md)

CascadeLab supplies research instruments; CascadeRuntime supplies pinned Lean, Mathlib and compiled resources. Their versions and source selections are recorded in [VERSIONS.json](../VERSIONS.json).

## Ordinary research: the research server

Ordinary work runs on the persistent [research server](../CascadeServer/README.md). There, Lean, the full Mathlib library, the compiled adopted release, Lean Beam, CascadeLab and the case bank are already in place. Open a workspace and work over MCP or the `cascade-lab` client; nothing is provisioned per session. The portable setup below remains for independent verification, historical reproduction and disaster recovery.

**Which mathematics.** Adopted mathematics is versioned as Cascade releases in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade). `VERSIONS.json` → `cascade.active_release` is the one pointer to it, resolved by [`scripts/cascade_versions.py`](../scripts/cascade_versions.py). **Cascade 1.0.0 is exactly N-r2.** A release can have several computational builds (`1.0.0+lean4.35.0` verified; `1.0.0+lean4.36.0` [incompatible](../CascadeServer/MIGRATION_4.36.md)), and ordinary work uses the first verified one. Historical identities (N, N-r1, N-r2) keep their names and exact pins. Experimental mathematics is compiled and compared on branches and is never adopted by being built.

The portable setup paths below differ because **the 1.0.0 environment defaults to original N, while Book III research resolves to the active release (N-r2)**.

The continuing Book III workspace is [research/book-iii](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/research/book-iii). Its [source guide](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/SOURCES.md) opens the collected research returns and explains their local imports and separate build scopes. Temporary investigations can branch from this workspace and bring their mathematical and register contributions back to it. Common environment improvements remain available on `main` and can be brought into the research branch as needed.

## Select the source you mean to use

| Work | Entry point | Source |
| --- | --- | --- |
| Book III research Lean | The research server's `lean_check`, or `scripts/research-lean.py` and the [N-r2 setup guide](../COMMISSIONS/B3-A01/R2_SETUP.md) | The active release (1.0.0 = locked N-r2), with its own archive, manifest and build key |
| Original-N reproduction and Lab integration | `scripts/session-check.sh`, `scripts/provision-session.sh` | Original N, selected by the default `source` in `VERSIONS.json` |
| Historical preparation or another candidate | The source and setup identified with that material | Its recorded foundation; neither path above silently substitutes for it |

The [foundation lock](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) gives N-r2's exact identities and verification qualifications. The directory name `N-r2-candidate` preserves the repair's original name; its adoption is recorded in that lock.

## Check Book III research proofs

From the repository root, replace `BASE_COMMIT` with the starting commit for the work:

```sh
python3 -I -B scripts/research-lean.py plan --base BASE_COMMIT
python3 -I -B scripts/research-lean.py check --base BASE_COMMIT
```

`plan` previews the selection without provisioning. `check` includes changed research Lean, new untracked research files, relevant local dependencies and affected importers. Repeated `--file PATH` options select particular existing modules. `--full` provides Mathlib imports outside the minimal closure. The runner verifies and reuses a matching isolated N-r2 foundation or prepares one; it respects `CASCADE_HOME`, `CASCADE_RUNTIME_HOME` and `CASCADE_BUNDLE`.

The [setup guide](../COMMISSIONS/B3-A01/R2_SETUP.md) retains a concrete B3-A03 command, the manual source extraction and runtime-lock patch, build-key checks, and a downstream import check. Historical preparation, evidence and repair files are excluded from automatic research selection and reported as such; deliberate reproduction uses their identified foundation.

An empty selection reports a skip. A successful research check establishes fresh elaboration of the reported files against N-r2; it does not recheck every inherited proof. Original-N integration success says nothing about a new Book III proof.

## Prepare the original-N environment

These commands use the original-N default in `VERSIONS.json`:

```sh
. scripts/env.sh
scripts/session-check.sh
scripts/provision-session.sh
```

`session-check.sh` reports what is ready and gives a repair command when needed; provision only when that report calls for it. State lives in `$CASCADE_HOME` (default `~/.cascade`), outside the checkout. The normal path restores verified Lean, Mathlib and N artifacts without recompiling N. Use `scripts/provision-session.sh --full` for Mathlib imports beyond the minimal closure. The optional Lean-backed Lab self-test is:

```sh
python3 -I -B CascadeLab/bin/cascadelab selftest --lean
```

[Runtime release assets](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-runtime-1.0.0) are bound by `BUNDLE.json` and the [runtime lock](../CascadeRuntime/RUNTIME_LOCK.json). A cached restore preserves its recorded verification provenance; it is not a fresh proof check.

## Claude Code cloud setup

The working setup recorded for the `cascade` cloud environment uses trusted network access and the repository's setup script:

```bash
#!/bin/bash
cascade_setup=$(ls -d /home/*/*/scripts/cloud-setup.sh /root/*/scripts/cloud-setup.sh /workspace/*/scripts/cloud-setup.sh 2>/dev/null | head -1)
if [ -n "$cascade_setup" ]; then
  bash "$cascade_setup"
else
  echo "cascade: setup script not found (session-check will report)"
fi
exit 0
```

The setup script downloads the public runtime assets; no secret is needed for that route. If setup is unavailable, in-session provisioning remains available. The [SessionStart hook](../.claude/settings.json) checks the default source and runtime on arrival. This prepares original N; Book III still uses the explicit N-r2 research path above.

If public asset access is unavailable, authenticated in-session retrieval is an alternative.

## What verification checks

| Path | What runs | Meaning |
| --- | --- | --- |
| [Research](../.github/workflows/research-lean.yml) | Selection and runner controls, register structure, source-bound N-r2 preparation or reuse, selected research elaboration | Checks the reported research scope; an empty selection skips runtime preparation |
| [Routine integration](../.github/workflows/cascade-integration.yml) | Original-N identity, verified cached runtime, Lab self-test, directory checks and source integrity | Checks tool integration; does not freshly check N's proofs |
| [Canonical verification](../.github/workflows/cascade-release-verify.yml) | Original N compiled fresh, every N module replayed with `leanchecker`, native checks and negative controls, Lab and integrity checks | Fresh verification of original N; pinned Mathlib remains trusted from its official cache |
| [Toolchain smoke](../.github/workflows/lean-smoke.yml) | A separate small Lean/Mathlib project | Checks the toolchain and action, not Cascade mathematics |

Research runs on PRs to `main` or `research/**`, pushes to `verify/research/**`, and manual dispatch. Runtime preparation occurs only for selected research Lean. Routine integration has path filters for its source and tooling. Canonical verification runs by manual dispatch or a push to `verify/canonical/**`. Original-N session equivalents are `scripts/cascade-verify.sh routine` and `scripts/cascade-verify.sh release`.

## Runtime resources and tool references

An [N-r2 foundation cache](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-nr2-foundation-1) is published, but the delivered setup commands do not yet use that bundle. The commands above retain their existing source selection and preparation behavior; the research runner can still repeat provisioning for a full-cache request.

For instrument schemas, commands and their limitations, use [Lab capabilities](../CascadeLab/CAPABILITIES.md). Source lookup and inheritance traces are described in the [inheritance guide](../CascadeLab/docs/INHERITANCE_REVIEWER.md). Tool maintenance lives in the [Lab procedure](../CascadeLab/PROCEDURE.md) and [runtime guide](../CascadeRuntime/START_HERE.md); their manifests, locks and build keys identify delivered versions. Research methods and case draws are discussed in the [phase guides](README.md). Protected case material and ledger access are described in the [ledger guide](../ledger/README.md).
