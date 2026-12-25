# CascadeRuntime 1.1.5 — start here

Exact execution resources for a **Cascade foundation**: Lean, Mathlib
and every pinned dependency at the versions its lock names, their compiled caches, and the foundation's own compiled build.
Separately versioned. **Not mathematics and not a dependency of the canonical books**: they build without it.

## Which foundation: the runtime lock

A lock binds one exact native source (archive, manifest, file count), the toolchain and package pins, and the
digests of the artifacts made from that source. Locks: `locks/1.0.1.json` (Cascade 1.0.1 on Lean 4.36.0 `611c117b`, Mathlib `fc4f59e5`; bundle release `cascade-1.0.1-foundation-1`, built by `scripts/publish-foundation.py`), the one of each registered foundation (`VERSIONS.json` lists them), and `RUNTIME_LOCK.json`, the active release's lock again, for a kit with no repository beside it. Selection, in order: `--lock PATH` · `$CASCADE_RUNTIME_LOCK` · inside the repository the foundation
chosen by `--foundation ID` / `$CASCADE_FOUNDATION` / the source of `VERSIONS.json` `cascade.active_release`, whose lock digest is checked against
`VERSIONS.json` · standalone, `RUNTIME_LOCK.json`. Every report carries the lock in use (`"lock": {...}`). In the
repository the home defaults to `$CASCADE_HOME/runtime-home`, as `scripts/env.sh` sets it.

**The source it accepts** is the whole `NATIVE/` tree, or `NATIVE/LEAN` alone beside `NATIVE_MANIFEST.sha256`, which is what CascadeLab extracts. Either is checked byte for byte against the manifest.

**Kernel checks.** `verify --export-check DIR` runs Lean's own kernel over the whole exported environment (`lake check` with `LAKE_CHECK_EXPORT=1`, then `lake check --from-export`), and `--replay-advisory` records the `leanchecker` replay without letting it decide. The release tier gates on the export check and keeps the batched `leanchecker` replay as advisory: on 1.0.1, `leanchecker` from Lean 4.36 segfaults on 21 modules that every export-based kernel accepts.

**Batched replay.** `verify --replay-batch N` replays N modules per `leanchecker` process, and a batch killed by a signal is replayed module by module, so a checker crash names its module (the release tier uses 40, under an unlimited stack).

**Archive owners.** Extraction never applies an archive's owners (a bundle packed on a CI runner records uid 1001; extracted by root, git refused the package checkouts as "dubious ownership"), and `pack` records owner 0.

## One command

```sh
# In the repository: scripts/provision-session.sh (fetch, verify, provision, index) — or by hand:
bin/cascade-runtime --bundle DIR provision --minimal --project /path/SOURCE/NATIVE/LEAN   # adopted foundation's lock
bin/cascade-runtime --foundation ID --bundle DIR provision --project /path/ID/NATIVE/LEAN   # another registered foundation
bin/cascade-runtime smoke --project /path/SOURCE/NATIVE/LEAN   # CLI, kernel theorem, negative control, new import
```
From CascadeLab: `bin/cascadelab up --bundle DIR` does both for the Lab's selected foundation.
`scripts/fetch-runtime.sh [--foundation ID]` fetches a foundation's bundle: its `BUNDLE.json` lists each artifact
with the release it lives in, and artifacts already present with the pinned digest are reused.

Order, every time: **discover** a compatible local Lean (`$CASCADE_RUNTIME_LEAN_BIN`, the runtime home,
`~/.elan`, `PATH`; version + commit + Lake checked) → **verify** the source's files and pins against the
selected lock (mismatch → refused, exit 1) → **install from local bundle** (whole-artifact SHA-256 checked
against the lock before extraction; parts reassembled; dependency resources already installed under the same
lock and profile are kept) → **network only with `--network`** (official Lean release, Lake's pinned fetch,
Mathlib's cache; bounded retries; 401/403/404/407 are not retried) → `lake build` (normally nothing to compile).
A successful provision records the dependency profile (`minimal` or `full`) in
`.lake/cascade-runtime-profile.json`; `status` reports it.

Paths: `--home` / `$CASCADE_RUNTIME_HOME`. Python ≥ 3.10 standard library; zstd via the `zstd` CLI, Python's
`zstandard`, Python 3.14's `compression.zstd`, or the vendored wheels in `vendor/` (cp310–cp313). Linux x86_64,
glibc ≥ 2.17.

## Artifacts (`BUNDLE.json` lists file, SHA-256, size, parts, key)

| kind | content | size |
|---|---|---|
| `lean` | the official Lean release archive, byte-identical, 2 parts | 594 MB |
| `deps-src` | pinned package checkouts (with `.git`, without build dirs) | 79 MB |
| `mathlib-cache` | Mathlib's own 9,031 `.ltar` cache files (all of Mathlib + dependencies), 2 parts | 472 MB |
| `deps-native` | compiled C objects of dependency modules linked into N's `cascade` executable | 22 MB |
| `closure` | build artifacts of exactly the foundation's import closure (2,907 modules; one per foundation) — for `--minimal` | 270 MB |
| `n-build-<key>` | the foundation's compiled `.lake/build`, keyed by its manifest + Lean commit/target + pins | 169 MB |

Each file is ≤ 398 MB (380 MiB): under the documented claude.ai chat upload limit (500 MB per file, 20 files per chat) and the desktop bridge's 400 MB staging limit per file.
`--minimal` uses `closure` instead of `mathlib-cache` (smaller, faster; Mathlib modules outside N's
closure then fail to import until you run `provision` again without `--minimal`).

## What a successful run means

("N" below names whichever foundation's source the selected lock binds.)

- `verification_kind: cached` — N's oleans were restored and Lake's trace check accepted them;
  **N's proofs were not re-checked by the kernel in that run**. For fresh verification use
  `provision --fresh` (recompiles N, ~14–22 min on 2 cores) or `verify --replay MODULES`
  (leanchecker replays the named modules' declarations through the kernel; imports are trusted).
- Mathlib and dependencies are always cached (official cache or this bundle), as in N's closeout.
- A refusal (exit 1) is a mismatch, never a reason to substitute; exit 3 names the missing resource.

Commands: `status`, `provision [--minimal|--fresh|--reinstall]`, `verify [--replay M,…]`, `smoke`,
`pack` (re-create bundles from a provisioned tree). Tests: `tests/adverse_tests.py` (see its header).
Licenses: `LICENSES/` (Lean and third-party
notices from the release, each package's licence, zstandard's BSD-3-Clause).
