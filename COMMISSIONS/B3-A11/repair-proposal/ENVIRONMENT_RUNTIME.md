# Draft: source-aware N-r2 runtime, discovery and research verification

**Status: proposal for review only.** No operative repository file, cache, runtime release, foundation, commission or adoption decision has been changed by this audit. Command extensions below are **proposed interfaces**, not instructions that work in the current checkout. Preserve the existing interfaces until the implementation and its evidence are reviewed.

**Audited environment:** `c9270eb5f3c9a7c6632814ccd73c17913af4bc87`. Actual A11 import graph inspected at return `d35708a54e2d68453a311f4512c5138531eaf393` (PR #41); A11's Lean is not in the audited main checkout. The supplied diagnostic is preserved separately in `COMMISSIONS/B3-A11/repair-proposal/DIAGNOSTIC_AS_SUPPLIED.md`.

## 1. Finding and recommended scope

The central environmental defect is a split source selection. Book III research uses adopted N-r2 through a separately patched historical runtime. Cloud setup, ordinary session checks and the Lab still select original N. A matching original-N cache therefore does not remove the first N-r2 build, and the Lab cannot produce a valid N-r2 directory merely by changing a path variable.

Repair these together: one explicit source resolver; a published, pinned N-r2 native build; setup/status and Lab operations using that same source identity; source-aware indexes and trace evidence; and import-aware resource planning that reuses a sufficient verified installation. Keep original N reproducible under its own identity. This is infrastructure work against two already identified sources, not adoption of a new mathematical foundation.

The diagnostic's inference about `--full` needs correction. A11 reaches `Mathlib.Tactic` through A10 `Revision.lean` and `Runs.lean`. The native minimal bundle is not known to cover those imports. The present full dependency cache is a defensible way to run that return. What is demonstrably avoidable is unconditional reprovisioning of an already sufficient full installation, downloading an original-N build that cannot serve N-r2, and recompiling N-r2 in every cold environment without a published N-r2 artifact. A smaller A11-specific closure is a useful optimization to measure, not an established replacement.

## 2. What actually works now

| Area | Observed current behavior | Consequence |
|---|---|---|
| Source identity | `VERSIONS.json.source` is original N; `commission_sources.B3-A01` is adopted N-r2. | Both identities exist; the callers disagree about which to use. |
| Cloud/session provisioning | `cloud-setup.sh` and `provision-session.sh` fetch the 1.0.0 bundle and call ordinary Lab `up`; default is original N. | A Book III session may start ready for the wrong source. |
| Session check | `session-check.sh` reads original N and hard-codes `$CASCADELAB_WORK/N`, even if `CASCADELAB_N` points elsewhere. It exits zero after printing problems. | Its readiness message is not an N-r2 readiness check or a proof check. |
| Research runner | `plan`/`check` default current Book III research to N-r2. It extracts runtime code from `1487703e509dd1acffe533448e7d486028aa15e1` and applies that commit's r2 lock patch. | This source binding works independently of ordinary setup. Updating current runtime code alone will not update the N-r2 runner. |
| N-r2 cache | The patch changes source archive/manifest/count but retains the original-N prebuilt artifact. The runtime detects the differing native build key, declines that cache and builds N-r2. | No suitable published prebuilt N-r2 artifact is selected by this code. A verified local or CI cache can already be reused; “every session always recompiles” is too strong. |
| `--full` | `prepare_foundation` enters provisioning if initial verification fails **or `full` is true**. Full installation then calls `lake exe cache unpack` and restores native objects. | Even a verified full cache hit can provoke bundle fetching and unpacking. |
| CI | Automatic research runs set `FULL_CACHE=true`; only dispatch can choose otherwise. CI caches foundations/runtime-home, not the research bundle. | On a warm hit, `--full` still enters provisioning and may fetch the discarded bundle again. |
| `plan` | Computes affected targets and local dependencies without provisioning. It does not return the dependency list, external import closure or a resource recommendation. | Existing planning helps scope proofs but cannot substantiate a minimal/full choice. |
| Lab directory | `build_n` calls hard-coded `verify_n`; expected native manifest is original N's. The resulting assembly is labelled `N`. | `CASCADELAB_N=/path/to/r2` or `dir build --n-root /path/to/r2` cannot honestly fix this. |
| Later assembly index | Takes listed source files and an externally supplied `.olean` directory, then hashes sources and reads compiled declarations. | The two are not themselves joined by a verified compilation receipt. An index is not a proof that those source bytes made those compiled objects. |
| Trace | Environment lookup falls back to literal assembly `N`; source passages and the separate Lean evidence runner use the current N root. | N-r2 and multi-commission reuse need explicit assembly/source/build bindings, not label substitution. |
| Experiment records | `CascadeLab/cascadelab/run.py:record` stamps original-N archive and manifest constants. | Updating directory generation alone would leave other Lab records mislabelled. |

The existing controls are worth retaining: pinned official Lean, exact package revisions, archive and native manifest verification, keyed native caches, fresh downstream elaboration, changed-file and affected-importer selection, separate axiom inspection, positive/negative/sorry controls, post-run foundation checks, stale-index refusal, and separation of mechanical references from conceptual inheritance.

### Size claims

`CascadeRuntime/RUNTIME_REPORT.md` records historical measurements on a two-CPU Linux machine: full cold restore peaked at approximately 12.2 GB additional disk; minimal at approximately 5.3 GB. These are installed/temporary disk measurements, **not 13 GB versus 5 GB network downloads**. The recorded compressed full profile is about 1.34 GB and the minimal profile about 1.13 GB, summing their selected artifact sizes; all six artifact kinds together were about 1.60 GB. Full dependency objects occupy much more disk after unpacking. The measurements concern original N on that machine and are not a measured A11 resource requirement.

The original-N closure contains 746 of 8,643 Mathlib modules. N-r2 native sources do not import the `Mathlib.Tactic` umbrella; A11's inherited research sources do. This establishes that their declared import roots differ. It does not by itself establish the precise closure difference or prove how much disk a tailored A11 installation would save.

## 3. Preserve and distinguish the identities

### Existing pins to retain

| Identity | Original N | Adopted N-r2 |
|---|---|---|
| Source archive SHA-256 | `023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91` | `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4` |
| Native manifest SHA-256 | `554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2` | `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8` |
| Native files | 374 | 372 |
| Existing native build key | `b599a8bacccffdd454ea34c8cc960a74ac23d491ff33377bd058aecbcea9d695` | `0100a243e0214a15e1591280e1b01fbb808584aa33212ffb53b0edb3c2629dea` |

Both use Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, target `x86_64-unknown-linux-gnu`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Retain every one of the nine package revisions from `RUNTIME_LOCK.json`, not only Mathlib. The official Lean archive SHA-256 is `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.

The 1.0.0 release bundle digest is `b11d7e1413178e7d50eb6c1af164a8cbb6f875a4d3471c50b9c556659a96a30b`; its runtime lock digest is `f677f22b5b865fbe43a6ff95c20af0a84edfda6f29b541489b88f36083f15a1e`. Neither is a digest of a future N-r2 release. New artifact, manifest and release hashes must be measured from actual outputs after authorized implementation; this proposal supplies none.

The existing research foundation cache key, `0c26a80f3ccbe332b0ae80d114e63eabc6e814b5ee2300257aaf0f1cddf50cb3`, is distinct from N-r2's native build key. It hashes selected archive/build/Lean/bundle identities. Do not substitute one key for the other in reports.

### Proposed resolver

Add `scripts/foundation.py` as a small, pure metadata resolver. It reads committed configuration, validates references, and prints one normalized JSON context. All session scripts, the research runner and Lab obtain their context through this one implementation. The runtime uses the context's explicit lock, whose digest it checks against the committed registry.

Extend `VERSIONS.json` with a named foundation registry and a reviewed session default. Keep current source records as the single copy of their native identities: registry entry `N` refers to `/source`, and `N-r2` to `/commission_sources/B3-A01`. Each entry specifies its runtime lock path/digest, effective release bundle identity and source adoption receipt. Add the proposed session default `N-r2`. This avoids silently rewriting the meaning of `VERSIONS.json.source` or duplicating two independently editable source pin sets. Reject inconsistent or unknown references.

Selection precedence is explicit command `--foundation`, then `CASCADE_FOUNDATION`, then the reviewed session default. Current Book III automatic research selection must continue to insist on its assigned N-r2 foundation; an ambient `CASCADE_FOUNDATION=N` must not redirect it. Deliberate historical research uses explicit `--foundation N`. Original-N integration/release jobs are changed to pass `--foundation N` explicitly, with a separate N-r2 job added. No current original-N receipt is relabelled.

The normalized context includes `foundation_id`, `adoption_receipt`, archive and native manifest identities/count, toolchain identity, all package pins, runtime implementation/lock digests, selected native build key, dependency resource profile and verified receipts, source/project paths, and bundle identity. Absolute installation paths are operational locations, never part of source identity. Names and paths are strictly validated before filesystem access.

### Keys and receipts

| Key/receipt | Binds | Does not establish |
|---|---|---|
| Source identity | Archive SHA, native manifest SHA, listed native file bytes/count | Successful elaboration |
| Native build key | Existing `n-build-v1` inputs: native manifest, Lean commit/target, all package pins | Authenticity of an arbitrary build directory stamped with that key |
| Native artifact receipt | Native key plus archive SHA/size, extracted output manifest, generating source/build verification and runtime implementation | Fresh replay at each reuse |
| Dependency profile identity | Toolchain/pins, profile schema, complete compiled module/file inventory and digests | Coverage of later imports not in that inventory |
| Research input identity | Exact entrypoints and resolved local source map, their hashes, dependency graph, foundation key, compiler/pins and checking policy | A proof check before the runner executes |
| Research verification receipt | Above identity, fresh compilation outputs and hashes, controls/axiom report, final foundation check | Review/adoption of mathematical interpretation |
| Directory identity | Assembly/source, native or research build receipt, toolchain/pins, generator hashes, generated file hashes | Conceptual inheritance or axiom audit by itself |
| Trace identity | Explicit earlier/later assembly identities, declaration/type pins, evidence receipt and source/proof digests | That the author's interpretation of the checked theorem is correct |

Preserve the existing native build-key algorithm unless its material inputs must change. A new download manifest or runtime implementation version should not by itself force native recompilation: those belong in verification/cache policy and provenance. Conversely, merely having a matching key stamp must not satisfy artifact integrity. Hashes inside an editable local receipt detect inconsistency; the trusted anchor remains the committed artifact pin or freshly performed verification, not a self-rehashed JSON file.

## 4. Produce a real prebuilt N-r2 artifact after approval

1. Introduce an explicit N-r2 runtime lock under `CascadeRuntime/locks/N-r2.json`. Start from the exact reviewed r2 source binding and unchanged compiler/package pins; replace the inappropriate original-N artifact with the new r2 one. Have current runtime code select that lock through the resolver. Retain the historical patch route for historical reproduction only.
2. Generate the artifact in an isolated release job from the exact adopted N-r2 source. Existing source-bound successful CI evidence can supply useful prior evidence, but the published bytes require their own reproducible source/output receipt. Verify source before and after, verify toolchain and packages, build and run the required native audit/checks, and record whether this was fresh elaboration or reuse. The release job should provide a fresh native check and the declared replay policy; clients should restore the resulting verified artifact.
3. Export `.lake/build` with a deterministic output inventory and the existing N-r2 native key. The current `cascade-runtime pack --project ... --out ... --kinds n-build` exists, but currently packing itself is not a substitute for a successful verification gate. Tighten that gate and preserve the artifact's origin/hash when later verification updates a stamp.
4. Publish a new effective bundle index selecting the r2 `n-build`. Reuse identical Lean, pinned source, dependency-native and full Mathlib assets from the immutable 1.0.0 release by explicit per-artifact origin references. This requires a versioned bundle-schema/fetch extension; current `fetch-runtime.sh` assumes all assets share one release. The new published bundle index is itself SHA-pinned in the registry, and every selected artifact remains independently pinned in its source-specific runtime lock. Do not replace the old release or depend on a moving `latest` asset.
5. Certify the N-r2 native import closure. Reuse the original closure artifact only if its inventory demonstrably covers N-r2's native roots under identical compiler/pins; otherwise export a new r2 closure. Same package revisions alone do not prove closure coverage.
6. Make `fetch-runtime.sh --foundation N-r2` select only required assets; do not fetch original N's unused native build. Reuse valid existing downloads; use temporary files and atomic rename after whole-file or whole-multipart SHA and size checks. Validate archive members, bundle paths and release asset names; refuse traversal, symlinks that escape the destination and ambiguous artifact selection. Missing assets and failed integrity checks remain distinct failure classes. Never silently change pins, run `lake update`, enable `CASCADE_RUNTIME_ALLOW_UNPINNED`, or fall back to an unrecorded upstream build.
7. Validate a cold offline restore and relocation on the supported platform. Require zero native modules compiled during the restore check and correct source/native key, then a fresh downstream N-r2 smoke proof. Report cached foundation reuse honestly. This is the evidence that removes the repeated cold N-r2 build.

Cloud setup should be restore-only and fail readiness if its promised artifact is absent; the session may still launch with an actionable diagnosis. Deliberate source building remains available through a separately explicit option. Avoid turning a checksum mismatch into an automatic “repair by compiling” path.

## 5. Resource planning and reuse

### Recommended first implementation

Make resource choice `auto`, `minimal` or `full`. `minimal` means the selected foundation's certified native dependency closure, not “a small amount of arbitrary Mathlib”. `full` means the pinned full dependency cache. `auto` recommends minimal only when the complete resolved research import closure is covered by the certified profile; otherwise it recommends full, with the missing roots/modules or uncertainty recorded. If the dependency inventory is unavailable, return an explicit unknown and conservatively select full. A recommendation alone performs no download or proof check.

`plan` should return the targets it already computes **and** all resolved local dependencies, external imports, transitive coverage result, profile recommendation/reason, exact identities, matching installed resources, missing assets, compressed bytes to fetch, estimated installed/temporary bytes where supported by published measurements, and whether native source building would be needed. Label estimates and unknown values. An existing sufficient verified full installation is reused even when auto would have chosen minimal in an empty session.

Replace `if verification.returncode or full` with separate questions: is the selected foundation sound, and are the requested dependency resources present and valid? Provision only missing resources. `--full` requests coverage, not a repeated restore. Avoid the current “count of .ltar files >= 9031” as an integrity test; validate expected identities and module/output inventory. If cached resources fail integrity, refuse/quarantine with a clear reason and restore from a trusted pinned source through an explicit authorized path.

Split or consistently structure CI caches for the native foundation and dependency resource profiles. Key dependency caches by exact toolchain/pins/profile and integrity-policy version; key native caches by native build identity plus verification policy. Recheck contents after every Actions cache hit; a cache-key string is not evidence. Preserve a sound foundation when an experimental proof fails, as the current runner already does. Do not keep the current unconditional automatic `FULL_CACHE=true`; use the plan's verified recommendation with full as conservative fallback. No unsolicited full matrix of proof replays is required after each downstream change.

### A11 must exercise the real graph

The acceptance fixture is A11's submitted `Synthesis.lean` and all eight submitted modules at `d35708a`, including critic. Its local dependency set includes A08 `organized/Formation.lean` and A10 `histories/Revision.lean`, `Runs.lean`, `Joint.lean`, `Ladder.lean`: thirteen unique research modules in the recorded full check. `Retention` imports A10 `Revision`; A11 `Formation` reaches A10 `Ladder` → `Joint` → `Runs`. Both `Revision` and `Runs` import `Mathlib.Tactic`. Planning only A11's visible direct `Cascade.*` imports would be wrong.

An optimal selective closure is optional follow-through after the first repair. At pinned Mathlib `56a00585`, `Cache/Main.lean` explicitly accepts module/file roots for `get`, `get!`, `get-` and `lookup`, but matches offline `unpack` only as the single command with no root arguments. **`lake exe cache unpack Mathlib.Tactic` is not an existing supported command.** A selected offline profile needs a separately implemented and tested exporter/importer or packaged closure with pinned inventories. Selective network `cache get` is an existing capability, but is not the same thing as the proposed offline release restore path. Do not alter inherited mathematical imports merely to make the resource test cheaper.

Primary upstream source inspected: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Cache/Main.lean

## 6. Source-aware Lab directory and trace

Replace hard-coded native verification with a selected-foundation verifier. It checks the selected archive/manifest/count, rejects unlisted native files and unsafe paths, resolves the corresponding build and retains original-N compatibility explicitly. `CASCADELAB_N` may remain a location override for compatibility, but never an identity override: the selected source must verify at that location. Add a clearer `CASCADELAB_SOURCE_ROOT` and refuse conflicting overrides. Clear ambient `LEAN_PATH` before asking the verified Lake project for its path, then normalize every component; prevent ambient compiled modules shadowing the selected foundation.

The N-r2 directory must use assembly id `N-r2`, its exact native manifest and adopted Book III foundation receipt. Store source status separately from whether a directory or theorem is verified. Its directory path should include the source identity; different sources never overwrite one another. Generalize `build_n` to native foundation generation, update query freshness/default-index selection and `--deep` regeneration for both N and N-r2, and use explicit `builds_on` assembly identities for later assemblies. Do not treat every assembly other than `N` as a later research assembly.

Update `run.py:record`, status output, capability descriptions and help text to carry the selected foundation's actual identity. This applies to relational/history/generated finite probes too whenever their evidence is attributed to native Lean. Runtime-independent calculations should identify their implementation and input, rather than claiming an unrelated native proof source.

For later assemblies, add a source-to-compiled-evidence handoff. Have the research runner optionally export the freshly checked module tree and a receipt binding each module name, source path/hash, compiled output/hash, resolved local imports, compiler/pins and foundation key. Hash the exact staged bytes that are compiled, then record whether the checkout changed during the run; the current runner hashes the repository file after compilation, which is weaker under concurrent edits. The receipt also records verification scope, controls and axiom results. `dir build --research-receipt` consumes that exact exported tree and verifies all bindings. An arbitrary supplied source directory and `.olean` directory without such a receipt can remain a clearly labelled discovery mode; it cannot produce a checked inheritance claim. Portable, externally supplied receipts need trusted CI/release provenance or a fresh local check; a local JSON hash is not a signature.

Preserve the runner's entrypoint isolation when exporting. It currently compiles each selected target in its own namespace and can load the same source under different requested module names in different runs. Thirteen unique source files do not automatically constitute one compatible global module namespace. Export one resolved entrypoint context at a time (A11's `Synthesis.lean` already provides an integrated context), or separate subcontexts with distinct receipts. Never merge independently staged trees silently. Detect duplicate module names mapped to different sources and duplicate declarations introduced through inconsistent aliases; require an explicit normalization/port before calling such a union a single assembly. Include the actual module-name-to-source map in resource planning and research/index identities.

Use a versioned trace schema for explicit source/assembly identities. Resolve references through the evidence assembly's declared import/foundation graph, not the fallback literal `N`. Prior/later/evidence entries must identify the exact assembly snapshot, and identical declaration names or type text in N and N-r2 remain distinct origins. Do not claim a native theorem's axiom audit merely because the label says `N` or `N-r2`; bind the actual audit receipt.

Keep the current separation of string matches, source citations, direct term references and formal bridge theorems. Keep type drift pins and separate axiom inspection; retain limits on direct/one-hop mechanical reference checks. A trace need not pretend that an explanatory analogy is a checked bridge. Where fresh `--run` evidence imports research modules, invoke the same source-aware research context/resolver instead of the current standalone original-N evidence path. Until that adapter exists, report the missing capability and use a source-bound research receipt with a clearly scoped manual trace; do not instruct investigators to run an unsupported command.

## 7. Proposed CLI contract (not available yet)

The exact names below give implementation and documentation one reviewable contract. All argument parsers reject unknown flags; a typo must not silently choose the original source or minimal profile.

| Entry point | Proposed additions/contract |
|---|---|
| `python3 -I -B scripts/foundation.py resolve --foundation N-r2 --json` | Read-only normalized context; no setup, build or download. Invalid/inconsistent selector exits nonzero. |
| `scripts/cloud-setup.sh --foundation N-r2 --cache minimal` | Restore-only cold preparation, directory creation and status receipt. It may exit zero to permit the agent session to launch, but `ready:false` and each failed stage remain explicit. |
| `scripts/provision-session.sh --foundation N-r2 --cache minimal` | Exact selected source and pinned minimal resources; restore-only default. `--cache full` expands resources; proposed `--allow-build` explicitly permits native compilation if no matching artifact exists, never after an integrity refusal. Existing `--full` remains an alias. |
| `scripts/session-check.sh --foundation N-r2 --strict --json` | Read-only exact readiness check; `--strict` exits nonzero on missing/wrong/stale/unverified components. Default hook may retain report-only exit behavior. Prints complete selected identity and remedy using real commands. |
| `scripts/fetch-runtime.sh --foundation N-r2 --minimal DEST` | Existing fetch structure plus named source; supports existing `--full` and `--from-dir`. Downloads only missing valid selected artifacts from pinned origins; verifies whole SHA and bytes before use. |
| `CascadeRuntime/bin/cascade-runtime --foundation N-r2 --bundle DEST provision --minimal --restore-only --project ROOT` | New source selection and restore-only guard; verifies selected lock. Existing `--fresh` remains explicit source-build/replay semantics and cannot be combined with restore-only. |
| `python3 -I -B scripts/research-lean.py plan --base REF --foundation N-r2 --cache auto --json-out PLAN` | Proposed cache selector and import/resource fields. Does not provision or elaborate. Existing `--file` selection stays supported. |
| `python3 -I -B scripts/research-lean.py check --base REF --foundation N-r2 --cache auto --json-out REPORT` | Checks fresh selected research against the verified foundation, provisioning only missing selected resources. Explicit `--full` aliases `--cache full`; add `--minimal` as alias for `--cache minimal`, with a clear error when insufficient. |
| `... research-lean.py check ... --export-build DIR` | Proposed optional persistent export of exactly checked local modules and bound receipt for directory/trace consumers. Atomic success publication; failed work cannot masquerade as verified export. |
| `cascadelab --foundation N-r2 up --bundle DEST --minimal` | Global source selection for every Lab subcommand; carries source into status, runtime and records. Ordinary default follows the reviewed session context. |
| `cascadelab --foundation N-r2 dir build` / `dir check --deep` | Build/check the N-r2 native index, explicitly labelled N-r2, using its verified runtime/build receipt. Original N remains selectable with `--foundation N`. |
| `cascadelab --foundation N-r2 dir build --assembly B3-A11-return --research-receipt RECEIPT` | Proposed later-assembly input from verified exported research. Cannot invent a canonical/adopted status from a passed build. |
| `cascadelab --foundation N-r2 trace validate TRACE --run` | Existing `trace validate`/`--run` structure plus source-aware bindings and research-context adapter. A checked trace requires the actual compiled evidence and exact earlier/later identities. |

`--cache auto` belongs to research planning, where entrypoints exist. General session setup has no arbitrary future import graph; use minimal foundation resources by default and let subsequent research planning expand them. Cache profile and foundation are independent choices: `--full` never changes N into N-r2.

Reports use structured status such as `ready`, `missing`, `wrong_source`, `stale`, `integrity_refused`, `proof_failed` and `not_checked`; no timeout or environment failure is reported as a mathematical counterexample. `plan` with no selected targets remains a skip, not successful proof verification. The status file records requested/effective source, registry/runtime/bundle digests, resource profile, cache origin, build key, directory identity and each step's actual outcome.

## 8. Exact replacement documentation text (proposed after implementation)

### Supplementary source-selection text for GUIDANCE/ENVIRONMENT.md

Use `MANAGING_EDITS.md` for the complete `AGENTS.md` replacement, including required research practices. The following technical paragraph belongs in `GUIDANCE/ENVIRONMENT.md`, alongside the implemented setup commands.

> Use the setup and verification path for the assigned source. Book III uses adopted N-r2. Session setup, Lab instruments and the research runner select it through the same source registry and report its archive, native manifest and build identities. Run `scripts/session-check.sh --foundation N-r2 --strict` before source-bound work; provision only missing resources with the commands it reports. Use `research-lean.py plan` before research checking so dependency resources follow the actual imports. Original N remains available through an explicit `--foundation N` selection for historical reproduction. Keep proposed work on identifiable branches and protected case-bank material outside shared Git. A passed check does not adopt a proposal or alter a locked foundation.

### Replacement opening and operational section of B3-A01/R2_SETUP.md

> N-r2 is the adopted and locked Book III foundation identified in `FOUNDATION_LOCK.md`. The repository's reviewed Book III session default, Lab source context and research runner select that exact source. Original N remains separately identifiable and selectable; its checks and historical outputs keep their original provenance.
>
> Start with `scripts/session-check.sh --foundation N-r2 --strict`. If the selected foundation or index is missing, run `scripts/provision-session.sh --foundation N-r2 --cache minimal`. This restores verified source/runtime/build artifacts and builds the source-bound directory. It reports cached foundation reuse as reuse, not fresh native proof replay. An unavailable artifact leaves an actionable readiness failure; building the native foundation is an explicit alternative.
>
> Before checking a commission, run `python3 -I -B scripts/research-lean.py plan --base ASSIGNED_BASE --foundation N-r2 --cache auto`. Replace `ASSIGNED_BASE` with the commission's exact starting commit. The plan lists selected research targets, local dependencies, external imports and required resources; it performs no proof check. Then use the same arguments with `check`. Listed research sources and their local research dependencies are freshly elaborated; verified foundation and dependency builds may be reused. Keep the exact source and scope report with the return.
>
> Minimal resources contain the selected foundation's native import closure. Research may need more: the plan recommends full when coverage requires it or cannot be established. `--cache full` requests the pinned full resource set and reuses it when already verified. Source selection is unchanged by resource choice. Do not infer cache sufficiency from the apparent size or simplicity of a theorem.
>
> Use `cascadelab --foundation N-r2 dir find TERM` and related commands for source-bound discovery. A hit is a lead; a miss is not evidence of absence. A later assembly is indexed from a verified research export, and claimed reuse is recorded with explicit earlier/later identities and the actual evidence. The historical manual patched-runtime instructions remain below for reproducing earlier checkouts; they are not the current setup path.

### Replacement resource note for README / runtime guide

> Setup distinguishes source identity, installed dependency coverage and proof verification. The session report shows all three. Full and minimal refer to dependency resources, not alternative mathematical foundations. Published size/timing figures describe their measured machine and profile. Cached restoration avoids repeated native builds; the research runner still checks the selected new work freshly. A complete source check, release audit and trace claim have different scopes and keep separate receipts.

## 9. Files and implementation order

| Stage | Files/entry points to change | Reviewable deliverable |
|---|---|---|
| Source resolver | `VERSIONS.json`; new `scripts/foundation.py`; `scripts/env.sh`; current `research-lean.py:selected_source/prepare_foundation` | Normalized context, explicit N/N-r2 selection, no historical-runtime trap. |
| Runtime/artifacts | `CascadeRuntime/runtime/cascade_runtime.py`; new `CascadeRuntime/locks/N-r2.json`; `scripts/fetch-runtime.sh`; `CascadeRuntime/MANIFEST.sha256`, runtime version metadata; release packaging/job | Pinned r2 build, dependency inventories, verified reused base assets, cold restore evidence. |
| Session readiness | `scripts/cloud-setup.sh`, `scripts/provision-session.sh`, `scripts/session-check.sh` | Same selected context throughout, strict status option, truthful restore/build reporting. |
| Research resources | `scripts/research-lean.py`; `.github/workflows/research-lean.yml`; meaningful cases in `scripts/tests/research_lean_test.py` | Real import closure/coverage plan, no unconditional warm reprovision, exact export receipts. |
| Lab binding | `CascadeLab/cascadelab/{__init__,env,cli,run}.py`; `CascadeLab/cascadelab/directory/{build,query,traces}.py`; `CascadeLab/cascadelab/lean/client.py`; capability/help descriptions | Separate native N-r2 identity, correct record stamping, research evidence adapter. |
| Compatibility/CI | `scripts/cascade-verify.sh`; integration and release workflows; Lab/runtime manifests and version pins | Original N explicitly preserved; N-r2 readiness/integration verified separately. |
| Documentation | `AGENTS.md`, root `README.md`, `COMMISSIONS/B3-A01/R2_SETUP.md`, `CascadeRuntime/START_HERE.md`, Lab integration/reviewer guides and CI guidance | All public commands match shipped help, no old “discovery only on original N” contradiction. |

Regenerate the Lab/runtime manifests when their code changes and update their environment version metadata in the reviewed repair. Do not leave edited tools under a misleading unchanged 1.0.0 integrity claim. This does not require changing the adopted native archive or its mathematical identity.

## 10. Acceptance evidence and approval boundary

| Acceptance check | Required observation |
|---|---|
| Exact selection | Session, runtime, runner, Lab state/record, directory and trace agree on N-r2 archive/manifest/build key. Explicit original N works in a separate installation. Conflicting overrides fail. |
| Cold N-r2 restore | On supported Linux x86_64 with no prepared cache, pinned artifact restore performs zero native compilation; exact verification and a fresh downstream smoke proof pass. Missing/bad artifact cannot silently substitute original N. |
| Warm full reuse | A verified sufficient full installation produces no artifact network fetch or dependency unpack solely because `--full` was requested. Instrument the fetch/provision commands to demonstrate this. |
| Real A11 plan/check | At the submitted A11 head, the plan includes all 13 unique local research modules and `Mathlib.Tactic`; profile choice is justified by a pinned inventory. Fresh downstream checks pass with the selected resources. No unsupported minimal-sufficiency claim. |
| Integrity refusal | Wrong source, altered archive/native source, wrong target/package pin, wrong native artifact key, tampered output inventory, missing multipart segment and unsafe archive path are classified correctly. A cached key alone does not pass. |
| Scope controls | Positive/false/sorry/hidden-sorry controls remain meaningful; historical exclusions, affected importers, source hashes and final foundation verification remain intact. No-target plans report a skip. |
| Native directory | N and N-r2 indexes coexist and show their own identities; byte changes fail freshness; deep regeneration catches a consistently rehashed false index. |
| Research directory | Source/compiled mismatches are refused for verified indexing. Exact staged hashes survive concurrent-edit checks. Per-entrypoint module maps remain isolated; an incompatible union is refused. Correct exported research indexes preserve their provisional status and exact foundation. |
| Trace binding | An N-r2 trace cannot be satisfied by same-name original-N evidence or an unrelated `.olean`; altered types/sources/receipts fail. Valid research evidence uses the selected context and independent axiom check. |
| Offline/relocation | The intended published profiles work without network after delivery, and work/source paths containing spaces and relocation preserve identity. |
| Documentation | Every example passes its actual parser/help and refers to a shipped feature. Current commands and proposed commands are not mixed. Historical setup stays reproducible. |

**Owner approval needed:** authorization to implement this repair, including making ordinary Book III session/Lab selection N-r2 and publishing the new runtime/Lab tooling and artifact pins after their evidence is reviewable. That approval does not reissue A11 or accept its mathematics. Preserve a separate final release/adoption checkpoint if the implementation approval does not authorize publication.

**Routine implementation decisions within an approved repair:** resolver factoring, manifest schema/version details, exact filenames/paths, deterministic cache inventories, strict parser behavior, isolation/atomic writes, cache-hit tests and the necessary changes to existing CI. Do not ask the Owner to choose hash algorithms, Python function names or every small test fixture.

**Optional scope/budget choice, not a blocker:** whether to add a tailored offline research-closure artifact immediately or after measuring the first repair. Recommend shipping truthful auto/minimal/full planning and reliable full reuse first, measuring A11's closure, then deciding whether the additional selective packaging is worthwhile. No new scientific commission is required to repair ordinary runtime plumbing.

This draft performed source and small pinned upstream-source inspection only. It did not download runtime bundles, build Lean, publish an artifact, modify the selected environment, or execute the proposed commands.
