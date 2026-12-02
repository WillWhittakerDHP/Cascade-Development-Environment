# Environment, sessions and verification tiers (CL-03)

Practical detail for the [root README](../README.md), which remains the policy authority.

This is the shared working environment for the Cascade books. It holds the selected canonical source, CascadeLab
(research instruments) and CascadeRuntime (exact Lean/Mathlib execution resources). Each is identified and versioned
separately; `../VERSIONS.json` is the single place that says which ones a branch uses.

**This guide adopts nothing; Owner decisions do.**
- N is canonical and locked; its bounded repair is pending separately.
- Lab 1.0.0 and Runtime 1.0.0 are adopted (Owner, 2026-12-01; `../COMMISSIONS/CL-03/ADOPTION.md`).
- Book III B3-A01 is on hold.

| path | what | identity |
|---|---|---|
| `sources/N/…_Version_N_2026-12-01.zip` | the exact canonical archive (never edited; a git commit does not replace this identity) | SHA-256 `023f045e…`; native manifest `554151c1…`, 374 files |
| `CascadeLab/` | Lab 1.0.0: `START_HERE.md`, `CAPABILITIES.md`, `PROCEDURE.md`, `docs/` | `CascadeLab/MANIFEST.sha256` (`bin/cascadelab verify-lab`) |
| `CascadeRuntime/` | runtime kit 1.0.0, byte-identical to CL-02 | `CascadeRuntime/MANIFEST.sha256`; lock `f677f22b…` |
| release `cascade-runtime-1.0.0` | the 9 runtime artifacts (private release assets, not git blobs) | `BUNDLE.json` `b11d7e14…`; each artifact pinned in the lock |
| `scripts/` | fetch, provision, session check, tiered verification | — |
| `.github/workflows/` | `cascade-integration` (routine), `cascade-release-verify` (manual), `lean-smoke` (independent smoke) | — |

**Withheld on purpose:**
- the Gen 9 bank companion (case narratives);
- the prior-draw metadata;
- the real case-bank ledger (exposure records).

The repository is public, and even a private one would have no per-file access control. A session authorized to draw receives the bank archive and the
current ledger snapshot separately ([`ledger/README.md`](../ledger/README.md)).

## Start a session (Claude Code cloud, or any Linux x86_64 shell)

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

The setup phase has no credentials. While the repository was private it could not fetch the runtime; now that it is public, `fetch-runtime.sh`'s public-URL fallback (`e704ede`) works with no credentials (verified outside the setup phase; see the status table). If a new session's `session-check.sh` still reports it unprovisioned and `scripts/session-check.sh` tells it to run `scripts/provision-session.sh` (≈2.5–4 min). The setup script stays harmless and records what it saw. The `SessionStart` hook
(`.claude/settings.json`) re-checks the selected source and runtime. If the snapshot was built for a different N or
toolchain, it says so; it never reuses an incompatible build or index silently.

## Agents and independence

Start a lead, an independent investigator, a critic and a reviewer as separate sessions on this environment, each
on its own branch (`work/<commission>/<role>`). Return work as commits on that branch plus a PR; nothing is merged
automatically.
- **Case families** are coordinated through the one authoritative ledger snapshot, never through a shared cache or
  git: the coordinator draws (or hands out branch snapshots) and reconciles (`CascadeLab/docs/PORTABLE_LEDGER.md`).
- **Earlier mathematics:** `cascadelab dir …`, and `CascadeLab/docs/INHERITANCE_REVIEWER.md`.

## Verification tiers

| tier | workflow | what runs | meaning |
|---|---|---|---|
| routine | `cascade-integration.yml` (PRs to main, pushes to `cl03/**`, manual) | source identity → private-release runtime (verified) → cached provision → Lab `selftest --lean` → directory build/check/lookup → post-run N integrity; plus the research register's structural check and selftest | integration on the selected source; N's proofs **not** re-checked; the register check judges no mathematics |
| canonical | `cascade-release-verify.yml` (manual only) | official pinned Lean + Mathlib cache through CascadeRuntime `--network` → **N recompiled** (`provision --fresh`) → **kernel replay of every N module** (`leanchecker`) → N's README checks incl. negative controls → Lab selftest → directory → integrity | independent canonical verification (Mathlib trusted from its official cache, as in N's closeout) |
| smoke | `lean-smoke.yml` (ChatGPT, CL-03) | an independent small Lean/Mathlib project through Lean Action | the toolchain and Action work; not Cascade verification |

The same commands run in any session: `scripts/cascade-verify.sh routine|release`.

## Deployment status

As of CL-04 (2026-12-01; repository made public by the Owner after CL-04). CL-03's full receipt is its return's `DEPLOYMENT.md`; CL-04's is `../COMMISSIONS/CL-04/CLOSEOUT.md`.

| capability | state | evidence |
|---|---|---|
| private runtime release `cascade-runtime-1.0.0` (9 assets, full cache included) | **verified** | published by the Owner; all digests match `BUNDLE.json` / lock |
| private asset download in a Claude cloud session (proxy auth, no token) | **verified** | minimal set 1.13 GB in 107 s |
| cold provisioning outside the Mac (fresh clone, empty state) | **verified** | `provision-session.sh` 250 s; native ask, kernel check, lookup, 374/374 integrity |
| routine tier on GitHub Actions | **verified** | run [46728150337](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46728150337): 3 min 45 s, 99 tests OK (1 unperformed: bank archive withheld); final Lab at `eaf0452`: run [46733890199](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46733890199), 101 tests OK |
| ChatGPT's `lean-smoke` | **verified; intermittent runner disk exhaustion** | run [46723908361](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46723908361); runs 46752060268 and 46759260492 failed with "No space left on device" during the Mathlib cache restore (runner, not Cascade). CL-04 frees runner disk first |
| canonical tier on GitHub Actions | **verified** | run [46724347232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/46724347232): ~30 min; official Lean + Mathlib cache (9,031 files); **N recompiled fresh** (1,458 jobs, 0 errors); **kernel replay of every N module** (806 s); README checks incl. negative controls; Lab selftest; integrity |
| new Claude Code cloud session (environment `cascade`) | **verified** | branch `acceptance/2026-12-01-1` (`ACCEPTANCE.md`): every step passed; ready in ≈233 s via in-session `provision-session.sh`; corrupt artifact refused (exit 1) |
| independent second session | **verified** | branch `acceptance/2026-12-01-2`: every step passed at `62cca74`; ready in 163 s via in-session provisioning |
| environment setup script (runtime cached before the session starts) | **public path verified except inside the setup phase itself** (unavailable while the repository was private) | diagnostic session (`a2c91a7`): the setup phase has no proxy and no GitHub credentials; `api.github.com` answered 403. After the repository went public (2026-12-01 22:08 local), CL-04 ran `fetch-runtime.sh --minimal` with `gh` hidden and no token: all assets downloaded from the public URLs, every digest matched (43 s), and `cascadelab up` from that bundle in a fresh home took 26 s (`ask` and `verify-n` passed). This session still sat behind the agent proxy, so whether the setup phase itself reaches `github.com` is shown only by the next fresh session's `setup.log` (`public release URL:` line). **Supported path:** in-session `scripts/provision-session.sh` (≈2.5–4 min; 233 s, 163 s and 150 s in three separate sessions) |
| Claude sessions creating releases or tags | **not available** (proxy refuses) | the Owner publishes releases (`gh release create` on a workstation) |

## Changing things

| change | how |
|---|---|
| Lab | `CascadeLab/PROCEDURE.md` §3: a small change, a test, a regenerated manifest, a version bump |
| Runtime | a new lock entry and new release tag; never overwrite assets |
| Canonical source | only an Owner-adopted repair: a new archive and manifest entry in `VERSIONS.json`, a new runtime `n` entry and build key, `dir build`; old indexes and caches are refused automatically |

No licence is granted for Owner material. Upstream licences and notices are kept in `CascadeRuntime/LICENSES/`.
