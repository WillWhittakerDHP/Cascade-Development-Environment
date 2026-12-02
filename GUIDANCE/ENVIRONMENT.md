# Environment, sessions and verification tiers (CL-03)

Practical detail for the [repository front door](../README.md). See the [source and evidence reference](SOURCE_AND_EVIDENCE.md) for source handling, private records and adoption arrangements.

This is the shared working environment for the Cascade books. It holds the selected canonical source, CascadeLab
(research instruments) and CascadeRuntime (exact Lean/Mathlib execution resources). Each is identified and versioned
separately. [VERSIONS.json](../VERSIONS.json) records the default environment; a commission can explicitly select a separately pinned research foundation, as Book III does with N-r2.

**This guide adopts nothing; Owner decisions do.**
- Original N is selected by the 1.0.0 tooling. [N-r2 is locked for Book III](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md).
- Lab 1.0.0 and Runtime 1.0.0 are adopted (Owner, 2026-12-01; `../COMMISSIONS/CL-03/ADOPTION.md`).
- Book III research uses the [explicit N-r2 source and runtime selection](../COMMISSIONS/B3-A01/R2_SETUP.md); the [root README](../README.md) identifies the current commission.

| path | what | identity |
|---|---|---|
| `sources/N/…_Version_N_2026-12-01.zip` | the exact canonical archive (never edited; a git commit does not replace this identity) | SHA-256 `023f045e…`; native manifest `554151c1…`, 374 files |
| `CascadeLab/` | Lab 1.0.0: `START_HERE.md`, `CAPABILITIES.md`, `PROCEDURE.md`, `docs/` | `CascadeLab/MANIFEST.sha256` (`bin/cascadelab verify-lab`) |
| `CascadeRuntime/` | runtime kit 1.0.0, byte-identical to CL-02 | `CascadeRuntime/MANIFEST.sha256`; lock `f677f22b…` |
| release `cascade-runtime-1.0.0` | the 9 runtime artifacts (release assets, not git blobs) | `BUNDLE.json` `b11d7e14…`; each artifact pinned in the lock |
| `scripts/` | fetch, provision, session check, tiered verification | — |
| `.github/workflows/` | `research-lean` (changed research proofs), `cascade-integration` (routine), `cascade-release-verify` (manual), `lean-smoke` (independent smoke) | — |

**Withheld on purpose:**
- the Gen 9 bank companion (case narratives);
- the prior-draw metadata;
- the real case-bank ledger (exposure records).

The repository is public under the [Owner’s visibility decision](../COMMISSIONS/CL-03/VISIBILITY.md). Keep these materials out of Git and release assets. A session authorized to draw receives the bank archive and the
current ledger snapshot separately ([`ledger/README.md`](../ledger/README.md)).

## Book III research verification on N-r2

Use the [N-r2 research path](../COMMISSIONS/B3-A01/R2_SETUP.md) to check downstream Book III Lean against the locked foundation. `python3 -I -B scripts/research-lean.py check --base <commit>` selects research modules changed since the assigned starting commit; `plan --base <commit>` previews that selection without provisioning. An explicit `--file` selects an existing module on a branch that contains it. The setup guide gives a concrete B3-A03 command and the tested manual fallback.

This is scoped research verification. The default original-N session and canonical-verification workflow retain their own source and meaning. A passing original-N job does not check a new Book III proof, and an empty research selection makes no proof-verification claim.

The [research workflow](../.github/workflows/research-lean.yml) runs on PRs targeting `main` or `research/**`, pushes to `verify/research/**`, and manual dispatch with a chosen base and optional full cache. Documentation changes receive lightweight selection and runner checks; runtime preparation happens only when research Lean is selected.

## Default original-N session (Claude Code cloud, or any Linux x86_64 shell)

For Book III research, use the explicit [N-r2 path](../COMMISSIONS/B3-A01/R2_SETUP.md). The commands in this section prepare the original-N default recorded in `VERSIONS.json`.

```sh
. scripts/env.sh                    # state lives in $CASCADE_HOME (default ~/.cascade), never in the repo
scripts/session-check.sh            # what is ready and bound to VERSIONS.json; prints the fix for anything that is not
scripts/provision-session.sh        # only if the check says so: verified minimal runtime → N → directory (≈1–2 min)
python3 -I -B CascadeLab/bin/cascadelab selftest --lean        # optional Lean-backed self-test (≈3 min)
```
- **No compilation in the normal path.** Lean, Mathlib and N's build come from verified artifacts:
  `cascadelab up --bundle … --minimal`.
- **Cached restore is not a fresh proof check.** For one, use the manual canonical-verification workflow below.
- **Extra Mathlib imports** outside N's closure need the full cache: `scripts/provision-session.sh --full`.

## Claude Code cloud environment (Owner, once)

At claude.ai/code → environment settings → **Add cloud environment**, named e.g. `cascade`:
- **Network access:** Trusted (default). GitHub, including release downloads, goes through Claude's GitHub proxy.
- **Setup script** (runs before Claude Code starts; cached for later sessions if it finishes in about 5 min):
  ```bash
  #!/bin/bash
  s=$(ls -d /home/*/*/scripts/cloud-setup.sh /root/*/scripts/cloud-setup.sh /workspace/*/scripts/cloud-setup.sh 2>/dev/null | head -1)
  [ -n "$s" ] && bash "$s" || echo "cascade: setup script not found (session-check will report)"; exit 0
  ```
- **No secrets** are needed: the repository and its release are public, and the GitHub proxy authenticates where needed. Never put tokens in
  environment variables, which every user of the environment can read.

During setup, the script fetches the runtime through the public release URL. A fresh cloud session initialized in 109 seconds and arrived ready. If setup is unavailable, run `scripts/provision-session.sh` when prompted (about 2.5–4 minutes). The `SessionStart` hook
(`.claude/settings.json`) re-checks the selected source and runtime. If the snapshot was built for a different N or
toolchain, it says so; it never reuses an incompatible build or index silently.

## Agents and independence

A lead can work in one session. When the commission needs an independent construction or critique, give that contributor the pinned source, the question and a separate session. A contributor editing source can use a branch such as `work/<commission>/<role>`. The lead can bring the findings and repairs back in one PR. An existing critic can also examine inheritance or the relevant register entries.

For a blind case reading, the coordinator sends only the original records and neutral questions. The reader can return a reading privately without opening a branch. One authorized coordinator can reserve distinct batches from the same ledger checkout for investigators and critics who want independent draws. [Ledger procedure](../ledger/README.md) · [Source-bound inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md)

## Verification tiers

| tier | workflow | what runs | meaning |
|---|---|---|---|
| research | `research-lean.yml` (research/main PRs, verification pushes, manual) | select changed research Lean and affected local imports → verify/select the pinned foundation → elaborate the selected research proofs; no runtime for an empty selection | fresh elaboration of the reported research scope, against verified/reused or newly prepared N-r2; not fresh verification of all inherited proofs |
| routine | `cascade-integration.yml` (PRs to main, pushes to `cl03/**`, manual) | source identity → release runtime (verified) → cached provision → Lab `selftest --lean` → directory build/check/lookup → post-run N integrity; plus the research register's structural check and selftest | integration on the selected source; N's proofs **not** re-checked; the register check judges no mathematics |
| canonical | `cascade-release-verify.yml` (manual only) | official pinned Lean + Mathlib cache through CascadeRuntime `--network` → **N recompiled** (`provision --fresh`) → **kernel replay of every N module** (`leanchecker`) → N's README checks incl. negative controls → Lab selftest → directory → integrity | independent canonical verification (Mathlib trusted from its official cache, as in N's closeout) |
| smoke | `lean-smoke.yml` (ChatGPT, CL-03) | an independent small Lean/Mathlib project through Lean Action | the toolchain and Action work; not Cascade verification |

The original-N routine and canonical paths also run in a session through `scripts/cascade-verify.sh routine|release`. Use `scripts/research-lean.py` for the separate research scope described above.

## Deployment status

As of CL-04 (2026-12-01; repository made public by the Owner after CL-04). CL-03's full receipt is its return's `DEPLOYMENT.md`; CL-04's is `../COMMISSIONS/CL-04/CLOSEOUT.md`.

| capability | state | evidence |
|---|---|---|
| runtime release `cascade-runtime-1.0.0` (9 assets, full cache included) | **verified** | published by the Owner; all digests match `BUNDLE.json` / lock |
| asset download in a Claude cloud session | **verified** | CL-03 retrieved the minimal set (1.13 GB in 107 s). CL-04 also recorded authenticated retrieval during its private-session check ([receipt, §4](../COMMISSIONS/CL-04/CLOSEOUT.md)). |
| cold provisioning outside the Mac (fresh clone, empty state) | **verified** | `provision-session.sh` 250 s; native ask, kernel check, lookup, 374/374 integrity |
| routine tier on GitHub Actions | **verified** | run [46728150337](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46728150337): 3 min 45 s, 99 tests OK (1 unperformed: bank archive withheld); final Lab at `eaf0452`: run [46733890199](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46733890199), 101 tests OK |
| ChatGPT's `lean-smoke` | **verified; intermittent runner disk exhaustion** | run [46723908361](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46723908361); runs 46752060268 and 46759260492 failed with "No space left on device" during the Mathlib cache restore (runner, not Cascade). CL-04 frees runner disk first |
| canonical tier on GitHub Actions | **verified** | run [46724347232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46724347232): ~30 min; official Lean + Mathlib cache (9,031 files); **N recompiled fresh** (1,458 jobs, 0 errors); **kernel replay of every N module** (806 s); README checks incl. negative controls; Lab selftest; integrity |
| new Claude Code cloud session (environment `cascade`) | **verified** | branch `acceptance/2026-12-01-1` (`ACCEPTANCE.md`): every step passed; ready in ≈233 s via in-session `provision-session.sh`; corrupt artifact refused (exit 1) |
| independent second session | **verified** | branch `acceptance/2026-12-01-2`: every step passed at `62cca74`; ready in 163 s via in-session provisioning |
| environment setup script (runtime prepared before the session starts) | **verified while the repository is public** | diagnostic session at `e704ede` (2026-12-02): `SETUP_STATUS` fetch/provision/directory ok in 109 s; artifacts via the public release URL (19 s) because the setup phase has no proxy or credentials and the anonymous API allowance was exhausted (403, remaining 0); session check ready on arrival. If the repository is made private this route closes and sessions fall back to in-session provisioning (≈3 min, verified twice) |
| Claude sessions creating releases or tags | **not available** (proxy refuses) | the Owner publishes releases (`gh release create` on a workstation) |

## Changing things

| change | how |
|---|---|
| Lab | `CascadeLab/PROCEDURE.md` §3: a small change, a test, a regenerated manifest, a version bump |
| Runtime | a new lock entry and new release tag; never overwrite assets |
| Canonical source | only an Owner-adopted repair: a new archive and manifest entry in `VERSIONS.json`, a new runtime `n` entry and build key, `dir build`; old indexes and caches are refused automatically |

No licence is granted for Owner material. Upstream licences and notices are kept in `CascadeRuntime/LICENSES/`.
