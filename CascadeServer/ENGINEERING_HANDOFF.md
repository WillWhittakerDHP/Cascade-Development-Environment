# Engineering handoff (lead engineer)

Current state only. Updated **4 December 2026, ~20:15 UTC** by the fifth lead-engineer session. Everything earlier, unchanged, is in [ENGINEERING_HANDOFF_HISTORY.md](ENGINEERING_HANDOFF_HISTORY.md). Working notes: [NOTES_DESIGN_PRESSURE.md](NOTES_DESIGN_PRESSURE.md). Routing of the Owner's consolidated review (E1–E11, T1–T10): this session is **E1** (operational baseline and handoff).

## Live (checked 20:05 UTC; receipts from `cascade-ops status` and `apply.sh --log`)
- **Deployed:** `940a083` (#155), steps 60 65, by `oauth:ChatGPT` through `ops_deploy` at 20:01 UTC; its e2e log ends `45 passed, 0 failed` at 20:11 UTC (the suite now has 45 checks, incl. a concurrent two-workspace Mathlib elaboration: 242 s, peak 3.2 GB). Before it: `2679fb2` (#144) steps 60 70 by `oauth:Claude`, e2e **40/40** (19:55); `02e507b` by `lead-engineer-4`, e2e **40/40** (18:37). Every deploy since 17:37 UTC has a 40/40 receipt.
- **Foundation:** `active_release` 1.0.0, ordinary build `1.0.0+lean4.35.0` (verified). 1.0.1 `prerelease`, build `1.0.1+lean4.36.0` verified-build on the server. 1.0.0 on 4.36 is incompatible (three modules), as expected.
- **Services:** gateway, bank, research, library, lessons, Caddy active; backup timer every 6 h; weekly restore drill timer (#143) armed, **first run Sun 6 Dec 09:43 UTC, not yet exercised**.

## Who deploys
- `ops_deploy` (#133) is the route; SSH from the Owner's Mac is break-glass. The deploy lock covers e2e (E-1 fixed), and every op is logged under its connection's name.
- **Connections holding `ops` (20:05 UTC):** one Claude OAuth connection and one ChatGPT OAuth connection (both created ~19:46). The Cascade Migration thread is carrying the 1.0.1 move and deploys for it. **Until the Owner names one deployment owner, other engineers don't deploy while a migration step is in flight** (notes P-11). This session's connection has no `ops`.

## In flight (not ours)
- **1.0.1 adoption** (Owner's ruling 4 Dec, 13:58 EST): #150 (pointer move), #149 (`main` → `research/book-iii`; **now conflicting**, and it flags a LIB-P01 / B3-A15 numbering clash for the Owner). **Cascade has no `v1.0.1` tag yet** (Owner's).
- **Paranoid on hosted runners (#144):** first runs lost their runners at ~58 min (no verdict); reruns with cgroup confinement started 19:09 UTC. On the server, `--paranoid` on 1.0.0 was **OOM-killed in nanoda at 16:00 UTC** (lean's paranoid kernel and lean4lean accepted). No complete paranoid verdict exists for any build (notes V-7).

## Open engineering work (routing labels from the consolidated review)
1. **E1** (this session): this reconciliation; one deployment owner; e2e failure-path checks (non-zero exit, gateway restart mid-run) against a disposable target, not production.
2. **E2 / security:** token hygiene (notes S-8): three non-expiring tokens live, including the e2e token whose secret appeared in `ps` (S-7) and `tefd86aac` (pasted in chat). Revocation is the Owner's call per token; release deploy key + ruleset on Cascade still not installed (`release_publish` commits but can't push).
3. **E3:** T-1 (explicit ordinary build, #142) and T-3 (#140) done; T-4 checked on 4.36, build-time control still open; T-2 (`candidate` status) and T-5 open.
4. **E9:** 1b (full `lake check` inside the job sandbox), 1c (verify tool + receipt: proposal first), paranoid placement (needs >9 GiB: Owner's choice of host).
5. **E8:** a full `release_check` on `candidate/server-trial` (memory vs the 6G job limit) before telling threads to move onto release workspaces.
6. **E10:** watch the first restore drill (6 Dec) and record its result.

## Waiting on the Owner
- `v1.0.1` tag; #149's conflicts and the B3-A15 clash; merge #150.
- One named deployment owner while the move is in flight.
- Token revocations (S-8); Cascade deploy key and ruleset.
- Paranoid host; #124; the 10 `argued` grades and the register transition (#81, #83).

## Access
- Gateway: `ops_*` tools for connections with `ops` (issued only by `cascade-admin`). Admin SSH (`ssh cascade-lab` through Desktop Commander on the Owner's Mac) for break-glass, rollback and root provisioning only.
- GitHub: merges appear under the Owner's name; check a PR's branch and title before merging.
