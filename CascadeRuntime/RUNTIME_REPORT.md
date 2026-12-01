# CascadeRuntime 1.0.0 — measured evidence and limits (CL-02)

Machine: Linux x86_64 VM with 2 CPUs and 7 GB RAM. Kernel `6.18.44-fc-v1045` (same class as N's and the
closeout's sandbox), glibc 2.39, Python 3.13.18. All times are wall-clock. Where other work ran at the same
time, the row says so. Logs: `EVIDENCE/runtime/`.

## 1. Provenance and identity

- **Lean 4.35.0: official release asset, not a source build.**
  - This session could download `lean-4.35.0-linux.tar.zst` from GitHub: 594,481,375 bytes in 55 s.
  - SHA-256 `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`. Lean publishes no checksum file (a
    `SHA256SUMS` asset returns 404). The digest is the one recorded at download, and `--githash` is checked on every use.
  - `lean --version` = `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
  - `lake --version` = `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)`.
  - The target triple is present. The closeout's source build lacked it.
  - The binaries link only to the bundled libraries and to glibc (symbols ≤ GLIBC_2.17).
  - The release ships `leantar`. No separate cargo build is needed, unlike the closeout.
- **Pins.** Lake materialized all 9 packages of N's `lake-manifest.json` at their exact pinned revisions. Each HEAD
  was checked: mathlib `56a00585…`, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries,
  Cli `c24fe607…`.
  - Correction to my own procedure: the fetch was triggered with `lake update --keep-toolchain`, which *can* move
    pins. Afterwards `lake-manifest.json` and all 374 N files verified unchanged. The kit never calls `lake update`;
    its network path uses `lake exe cache get`, which follows the manifest.
- **Mathlib cache.** `cache.mathlib.org` served all 9,031 files in this session (93.6 s, including the dependency
  clones).
- **N build from source with the official toolchain (cached Mathlib).**
  - 2,502 jobs, 0 errors.
  - The multiset of 799 `info`/`warning`/`error` lines (792 warnings) is **identical** to the closeout's build log,
    which used a source-built toolchain at the same commit.
  - This is a source-bound cross-check between the official binary and an independent build of the same commit.
    It is not a clean source rebuild of Lean, which was not warranted.
  - 1,316 s, but contended: for about 7 minutes I was running compression benchmarks on the other core. CL-01's
    uncontended build took 813 s.

## 2. Artifacts (`BUNDLE.json`; every digest pinned in `RUNTIME_LOCK.json`)

| kind | file(s) | compressed | installed | packing |
|---|---|---|---|---|
| (a) Lean/Lake runtime | official `.tar.zst`, byte-identical, 2 parts | 594 MB | 3.0 GB | copy + split 1.6 s |
| (b) pinned sources | `deps-src.tar.gz` (9 checkouts incl. `.git`) | 79 MB | 197 MB | 6 s |
| (c) full compiled dependency cache | `mathlib-cache.tar` (9,031 Mathlib `.ltar`), 2 parts + `deps-native.tar.gz` (1,042 compiled C objects for N's executable) | 472 + 22 MB | 7.0 GB unpacked | 9 s + 2 s |
| (d) N import-closure cache | `closure.tar.gz`: 2,907 modules (1,025 from dependencies), lib + IR | 270 MB | 1.1 GB | 45 s |
| (e) compiled N, keyed | `n-build-b599a8ba….tar.gz`: key = SHA-256 of (N manifest digest, Lean commit, target, pins) | 169 MB | 690 MB | 17 s |

All 9 files together are 1.60 GB, and each is ≤ 398 MB (parts re-split at 380 MiB after the final suite, so each fits the desktop bridge's 400 MB staging limit; whole-artifact digests unchanged; reassembly re-tested by T3/T4/T12). Comparisons:
- N's closure is 746 of Mathlib's 8,643 modules. Its compiled dependency artifacts are 812 MB of 6,447 MB.
- **(d) is an option, not the default.** It cannot import Mathlib outside N's closure (T11s). Offline expansion to
  full Mathlib is the same command without `--minimal` (T11x).

## 3. Tests (`tests/adverse_tests.py`; JSON results in `EVIDENCE/runtime/`)

- **How "offline" was enforced:** each command ran inside `unshare -n`, a fresh network namespace with no
  interfaces. Control C0: HTTPS to github.com fails inside it.
- **Clean environment:** `PATH=/usr/bin:/bin` and a fresh `$HOME`, so there is no `~/.elan` and no `~/.cache/mathlib`.
- **Paths:** all contain spaces.

| test | what | result |
|---|---|---|
| T1 | fresh **offline** provisioning from the bundle, paths with spaces | **pass, 146 s**; peak disk +12.2 GB; Lean from the bundle (2 parts reassembled, digest = official); deps, cache, native objects and N build restored; `lake build`: **0 jobs compiled**, 2,502 up to date |
| T1s | offline smoke | pass: native CLI answer; relational kernel theorem (`labK_semantic`: propext, Classical.choice, Quot.sound); **negative control** (false verdict) fails elaboration; **`import Mathlib.Analysis.SpecialFunctions.Gamma.Basic`** (outside N's closure) with N: `Real.Gamma 1 = 1` checked |
| T1v | offline verify + kernel replay | pass: identity, pins, N-cache key, `lake build --no-build`; `leanchecker Cascade.Answer.Which` exit 0 |
| T2 / T2s | **relocation**: whole tree moved | pass (verify 1.6 s; smoke 4.4 s) |
| T3 | one byte flipped in a Lean part | refused before extraction (exit 1); nothing installed |
| T4 | a part missing | exit 3, path named |
| T5a/b/c | wrong version · right version with wrong commit · `lean` that fails to run | each rejected with its reason (exit 3 when nothing else is compatible) |
| T7 | one N source byte changed | refused (exit 1), no cache restored |
| T8 | N build stamped with a wrong key | quarantined (renamed aside) and restored from the keyed artifact |
| T9 | `--network` with the network unreachable | exit 3 after bounded retries, 6 s |
| T10 | nothing local, no bundle, no network | exit 3 with the remedy, no download attempted |
| T11 / T11s / T11x | `--minimal` offline | 41–43 s, peak +5.3 GB, 0 jobs compiled. The Gamma import **fails** (documented limitation). Expansion to full Mathlib offline then passes (70 s). |
| T12 | site-packages hidden and no `zstd` CLI | the vendored wheel decompresses Lean offline (15 s) |
| T13 | **network fallback** from nothing (`--network`, no bundle) | pass, 1,348 s: official asset, Lake's pinned fetch and Mathlib cache ≈ 155 s; N compiled from source 1,193 s (1,458 jobs: N plus the native objects). Peak disk +17.3 GB, measured machine-wide while other jobs ran, so an upper bound |
| T14 | **consistent forgery**: `deps-src` replaced and `BUNDLE.json` digest updated to match | refused by the lock pin (exit 1) |
| T15 | unlisted `lakefile.lean` planted in N | refused (exit 1); Lake would otherwise prefer it |

## 4. What the measurements say (runtime benefit, separate from any Lab benefit)

- **Cold start with a bundle:** about 2.5 min offline (T1).
- **Cold start with network:** about 2.6 min plus an N compile of 14–20 min (T13; the 813 s CL-01 figure is
  uncontended).
- **The closeout's path:** 85 min of Lean source build because release assets returned 403, then the leantar cargo
  build, the Mathlib cache and the N build.
- **The runtime removes** the Lean source build, the repeated downloads and the N compile, *when its bundle is
  present*. With network access, it removes only the guesswork: same pins, same checks, an actionable failure.
- **Fresh vs cached:**
  - A cached N restore does **not** re-run N's proofs through the kernel. The provisioning report says so in every
    run.
  - `provision --fresh` recompiles N.
  - `verify --replay` replays named modules through `leanchecker`.
  - Mathlib and dependencies are cached in every mode, as in N's closeout.

## 5. Transport: can Claude return and consume these files?

- **Documented limits** (support.claude.com, "Upload files to Claude"): chat uploads are 500 MB per file, up to 20
  files per chat; project knowledge files are 30 MB each.
  - The bundle fits the chat limit: 9 files, each ≤ 398 MB.
  - It does **not** fit a Project. A Project could hold only the kit (≈ 22 MB) and the runtime-independent files.
- **Returning** the files from this session: attempted with the file-delivery tool. See the CL-02 report for the
  observed outcome.
- **Consuming** them in a future session (upload, then `--bundle /mnt/user-data/uploads`) could not be tested from
  inside this session. It is **untested**.
- **No persistent cross-session environment was available.** Every session here starts empty.
- **Desktop bridge (appeared late in this session).** The conversation became linked to the user's Mac (darwin arm64)
  with no folders connected. The bridge can stage files *into* a session (≤ 400 MB per file, ≤ 500 MB per call) from a
  connected folder, so bundles kept on the Mac could be fed to a future Linux session in ≥ 4 calls. Writing them *to*
  the Mac from here reads from the session's stored outputs (≤ 25 MB per file), so it was not used. The Mac cannot run
  this runtime (Linux x86_64 only); it would only hold the files. Untested here: it needs a connected folder you choose.
- **Smallest remedies, in order:**
  1. If a future session can download the official release asset and reach `cache.mathlib.org`, as this one could,
     use `--network`. It costs about 2.6 min plus one N compile (or plus the 169 MB `n-build` file if it is uploaded).
  2. If release assets are blocked (closeout: HTTP 403) but uploads work, upload the 9 bundle files (1.6 GB).
  3. If neither works but git reads of public repositories work (as in the closeout), host the same parts in a git
     repository you control (each part ≤ 398 MB; GitHub's per-file limit is 100 MB, so split at 95 MB with `pack
     --split-mb 95`) and clone it. This needs a repository and your authorization. It was not done here.
