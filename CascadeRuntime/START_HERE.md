# CascadeRuntime 1.0.0 — start here

Exact execution resources for **Cascade Version N**: Lean 4.35.0 (commit `eb6cafb7…`), Mathlib
`56a00585…` and every pinned dependency, their compiled caches, and a compiled N cache. Separately
versioned. **Not mathematics and not a dependency of the canonical books**: N builds without it.

## One command

```sh
# N extracted somewhere (exact archive 023f045e…); bundle files (BUNDLE.json + parts) in DIR
bin/cascade-runtime --bundle DIR provision --project /path/N/NATIVE/LEAN    # offline from the bundle
bin/cascade-runtime smoke --project /path/N/NATIVE/LEAN                     # CLI, kernel theorem, negative control, new import
```
From CascadeLab: `bin/cascadelab up --bundle DIR` does both (the Lab looks for this kit at
`../CascadeRuntime` or `$CASCADE_RUNTIME_KIT`).

Order, every time: **discover** a compatible local Lean (`$CASCADE_RUNTIME_LEAN_BIN`, the runtime home,
`~/.elan`, `PATH`; version + commit + Lake checked) → **verify** N's 374 files and pins against
`RUNTIME_LOCK.json` (mismatch → refused, exit 1) → **install from local bundle** (whole-artifact SHA-256
checked before extraction; parts reassembled) → **network only with `--network`** (official Lean
release, Lake's pinned fetch, Mathlib's cache; bounded retries; 401/403/404/407 are not retried) →
`lake build` (normally nothing to compile).

Paths: `--home` / `$CASCADE_RUNTIME_HOME` (default `$XDG_DATA_HOME/cascade-runtime`); no fixed home.
Python ≥ 3.10 standard library; zstd via the `zstd` CLI, Python's `zstandard`, Python 3.14's
`compression.zstd`, or the vendored wheels in `vendor/` (cp310–cp313). Linux x86_64, glibc ≥ 2.17.

## Artifacts (`BUNDLE.json` lists file, SHA-256, size, parts, key)

| kind | content | size |
|---|---|---|
| `lean` | official `lean-4.35.0-linux.tar.zst`, byte-identical (SHA-256 `7289597a…`), 2 parts | 594 MB |
| `deps-src` | pinned package checkouts (with `.git`, without build dirs) | 79 MB |
| `mathlib-cache` | Mathlib's own 9,031 `.ltar` cache files (all of Mathlib + dependencies), 2 parts | 472 MB |
| `deps-native` | compiled C objects of dependency modules linked into N's `cascade` executable | 22 MB |
| `closure` | build artifacts of exactly N's import closure (2,907 modules) — for `--minimal` | 270 MB |
| `n-build-<key>` | N's compiled `.lake/build`, keyed by N manifest + Lean commit/target + pins | 169 MB |

Each file is ≤ 398 MB (380 MiB): under the documented claude.ai chat upload limit (500 MB per file, 20 files per chat) and the desktop bridge's 400 MB staging limit per file.
`--minimal` uses `closure` instead of `mathlib-cache` (smaller, faster; Mathlib modules outside N's
closure then fail to import until you run `provision` again without `--minimal`).

## What a successful run means

- `verification_kind: cached` — N's oleans were restored and Lake's trace check accepted them;
  **N's proofs were not re-checked by the kernel in that run**. For fresh verification use
  `provision --fresh` (recompiles N, ~14–22 min on 2 cores) or `verify --replay MODULES`
  (leanchecker replays the named modules' declarations through the kernel; imports are trusted).
- Mathlib and dependencies are always cached (official cache or this bundle), as in N's closeout.
- A refusal (exit 1) is a mismatch, never a reason to substitute; exit 3 names the missing resource.

Commands: `status`, `provision [--minimal|--fresh|--reinstall]`, `verify [--replay M,…]`, `smoke`,
`pack` (re-create bundles from a provisioned tree). Tests: `tests/adverse_tests.py` (see its header).
Measured evidence and limits: `RUNTIME_REPORT.md`. Licenses: `LICENSES/` (Lean and third-party
notices from the release, each package's licence, zstandard's BSD-3-Clause).
