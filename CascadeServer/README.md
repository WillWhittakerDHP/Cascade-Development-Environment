# Cascade research server

A persistent laboratory for Cascade mathematics. Lean, Mathlib, the compiled Cascade release, CascadeLab and the case bank are already there; an investigation opens a workspace and starts on mathematics. Researchers reach it over authenticated HTTPS, through MCP or the `cascade-lab` CLI. They never get a shell on the host.

[Front door](../README.md) · [Environment guide](../GUIDANCE/ENVIRONMENT.md) · [Release registry](../VERSIONS.json) · [4.36 compatibility result](MIGRATION_4.36.md)

## For researchers

Connect once per client. Claude Code reads [`.mcp.json`](../.mcp.json), which uses `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN` from the environment (in a cloud environment, set them as environment variables and allow the server's hostname in its network settings). Any MCP client that speaks Streamable HTTP can use the same values: `POST https://HOST/mcp`, header `Authorization: Bearer TOKEN`. Without MCP, use the client: `python3 CascadeServer/client/cascade-lab --help`.

The ordinary session:

| Step | MCP tool | CLI |
| --- | --- | --- |
| See releases, builds, capacity | `lab_status` | `cascade-lab status` |
| Open or resume a workspace | `workspace_create` / `workspace_list` | `cascade-lab ws create NAME` |
| Read and write Lean | `file_read`, `file_write`, `file_list` | `cat`, `put`, `ls` |
| Elaborate files (+ local imports, admission audit) | `lean_check` (`connected` adds importers) | `cascade-lab check NAME FILE…` |
| Try a fragment | `lean_snippet` | `cascade-lab snippet NAME < f.lean` |
| Goals, hovers, proof probes, symbols | `beam` (`beam_tools` lists Lean Beam's operations) | `cascade-lab beam NAME TOOL JSON` |
| Search Cascade and all of Mathlib | `decl_lookup` | `cascade-lab decl QUERY` |
| CascadeLab instruments, Python experiments, Lake | `lab`, `python_script`, `lake` | `lab`, `py`, `lake` |
| Independent case draws | `bank_draw`, `bank_status`, `bank_close` | `cascade-lab bank draw …` |
| Publish to GitHub | `workspace_publish`, `workspace_sync` | `publish`, `sync` |

**Workspaces.** A workspace is a checkout of a branch (default `lab/<name>`, started from `research/book-iii`) pinned to one computational build of one Cascade release: by default the active release's ordinary build. Creation takes seconds: nothing is downloaded or recompiled. The compiled foundation is shared read-only, and each workspace writes into its own copy-on-write layer, so Lake builds inside a workspace stay incremental and persist across conversations. A workspace keeps its pin until someone creates a new workspace on another build. Retiring moves files aside; nothing is deleted.

**What a check means.** `lean_check` is fresh elaboration of exactly the listed modules and their local imports, with the research runner's admission audit (no `sorryAx`). It uses the same code as the CI research check. The foundation and Mathlib are a cached build of the pinned release and are not re-checked by it. Independent verification stays in [GitHub Actions](../.github/workflows).

**Beam.** Each workspace gets one warm, sandboxed `lean-beam-mcp` whose Lake root is the workspace's foundation project. Research files appear under `W/` (the checkout), so `lean_sync` takes `{"path": "W/COMMISSIONS/…/File.lean"}`. Files importing released modules (`Cascade.*`, Mathlib) work directly. Research-local imports between commission files are elaborated by `lean_check` (see *Limits*).

**Case draws.** `bank_draw` returns only the reader packet (original narratives and neutral questions) and provenance (label, ledger head, unresolved history). Keep the returned `request_id`: repeating a call with it never draws again, after any interruption. Labels never say "fresh" or "unseen"; missing history is not evidence that a case is unseen. The bank is independent of Cascade versions.

**Publishing.** Nothing leaves the server until `workspace_publish`. It commits the workspace and pushes its branch, refuses `main`, and refuses anything that looks like case-bank material.

## Releases and builds

`VERSIONS.json` → `cascade.active_release` is the single pointer to adopted mathematics; [`scripts/cascade_versions.py`](../scripts/cascade_versions.py) resolves it everywhere. Mathematical source lives in [WillWhittakerDHP/Cascade](https://github.com/WillWhittakerDHP/Cascade): `v1.0.0` is exactly N-r2. A *build* is one toolchain/Mathlib environment for a release (`1.0.0+lean4.35.0`, `1.0.0+lean4.36.0`). Builds never edit `.lean` files, and each records the tree digest that proves it. The server compiles every registered build into `shared/foundations/<build_id>` with an `identity.json` (inputs, toolchain commit, package pins, timings, failures, status). A failed build is kept as evidence and cannot be selected.

To adopt a future release: tag it in `Cascade`, register its source pin, release and builds in `VERSIONS.json`, run deploy steps 50 and 55 on the server, then change `active_release`. Existing workspaces keep their pins. Experimental mathematics lives on branches (`experimental/…` in `Cascade`, or workspace branches here): it can be compiled and compared freely and is never adopted by being built.

## Architecture

```
Claude Code / ChatGPT / CLI ──HTTPS──▶ Caddy (TLS) ──▶ gateway (cascade-gw, 127.0.0.1:8471)
                                                          │ tokens · workspaces · git · Beam bridge
                                                          ├─ sudo cascade-job ─▶ systemd unit (limits)
                                                          │                       └─ bwrap sandbox as cascade-w-<ws>
                                                          │                          no network · no host paths
                                                          │                          /lab/foundation = overlay(shared build, ws layer)
                                                          │                          /work = checkout · elan read-only
                                                          └─ Unix socket ──▶ bank service (cascade-bank)
                                                                               original sampler · ledger · packets
```

| Identity | Owns | Can reach |
| --- | --- | --- |
| `cascadeadmin` | administration (SSH key only, sudo) | everything |
| `cascade-lean` | toolchains, Mathlib, compiled builds, indexes | — (read-only to others) |
| `cascade-gw` | tokens (hashed), workspace metadata, git dirs | `sudo cascade-job` only; bank socket |
| `cascade-w-<ws>` | one workspace | only that workspace, inside its sandbox |
| `cascade-bank` | population, ledger, request journal, packets | nothing (no network namespace) |

Research computation is treated as arbitrary code. It runs only as its workspace's user, inside bubblewrap: new namespaces, no network, all capabilities dropped, `no_new_privs`, and only the workspace, the shared read-only toolchain and its own copy-on-write foundation mounted. It also runs in a transient systemd unit with memory, CPU, task and wall-clock limits. The gateway never runs workspace content. Its file access refuses symlinks at every path component, and its git uses a private git directory with hooks disabled. The bank listens only on a Unix socket that only the gateway's group can open, and it runs with no network namespace.

## Operations (as `cascadeadmin`)

```sh
ssh cascade-lab                                        # admin key; password and root logins are disabled
cascade-admin health                                   # services, disk, memory, builds, bank head
cascade-admin token create NAME research,bank          # shown once; revoke with `token revoke ID`
cascade-admin restart [gateway|bank|all]
sudo /opt/cascade/src/CascadeServer/deploy/apply.sh COMMIT [STEP…]   # converge to a commit
sudo cascade-backup run | verify                       # off-server encrypted backup; test restore
```

Deploy steps (idempotent; `apply.sh` runs 20–70): `00-admin-access`, `10-harden-ssh` (once, explicitly), `20-base` (packages, updates, firewall, swap, AppArmor for bwrap), `30-identities`, `40-toolchains`, `50-foundations`, `55-directory`, `60-services`, `70-backups`. Host settings live in `/etc/cascade/server.env` ([example](config/server.env.example)): hostname, limits, backup target. Nothing in the repository is provider-specific. Recovery on a new Ubuntu 24.04 host is: create the admin key login, clone this repository to `/opt/cascade/src`, copy `server.env`, run `apply.sh`, and restore the bank from the latest backup (`cascade-backup verify` shows the procedure working).

## Measured on the first host

Contabo VPS, 6 vCPU, 11 GiB RAM, 8 GiB swap, 300 GB disk. Times are wall-clock.

@MEASUREMENTS@

## Limits and open items

@LIMITS@
