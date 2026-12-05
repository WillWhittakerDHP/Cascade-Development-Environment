# Release workspaces (handoff item 0b): design for the Owner

Status: built, 4 December 2026 (lead engineer). Owner's answers (4 Dec): **push with a deploy key on Cascade plus a
ruleset protecting `main` and `v*` tags (option a); informal, no commission (the PR is the review).** Question 3
(which threads first) is answered as threads move over. Nothing here touches research workspaces' behaviour.
One change from the outline: `workspace_create(kind=…)` became its own tool, `release_workspace_create`, so the
research tool's signature doesn't change.

## What it is for

Work on Cascade's own sources on the server instead of the Owner's Mac: the 4.36 proof repairs (`1.0.1-rc.2`),
any later port or candidate. A release workspace is a checkout of **WillWhittakerDHP/Cascade** on a branch, built
with a registered toolchain (a `candidate` too), against the server's own Mathlib, inside the same sandbox as every
research job, with results pushed to a Cascade branch for the Owner to review. Adoption stays the Owner's: a release
workspace never registers, verifies or adopts anything.

## How it works

1. **Create.** `workspace_create(workspace, kind="release", base="main", branch="candidate/1.0.1-rc.2")`.
   The gateway checks out Cascade (not this repository) at `base`, onto `branch`. Branches are limited to
   `candidate/*` and `port/*`; `main` and tags are refused.
2. **Toolchain.** Read from the checkout's `NATIVE/LEAN/lean-toolchain`. It must be a toolchain registered in
   `VERSIONS.json` and installed by deploy step 40 (registered builds' status may be `candidate`, T-2). Anything
   else is refused with the fix: register it (PR), deploy step 40.
3. **Mathlib: the server's shelf.** A new deploy step (52) keeps `shared/mathlib/<rev>/` read-only: the Mathlib
   package tree and its dependencies with Mathlib's official compiled cache, one per Mathlib revision named by a
   registered build. It takes them from an existing foundation build when one has that revision (4.35's
   `56a00585…`, 4.36's `fc4f59e5…` are both already on disk), otherwise fetches with `lake exe cache get` at
   deploy time, where there is network. The sandbox never has network.
4. **In the sandbox.** For a release workspace, `cascade-job` binds the checkout at `/work` as now, and binds
   `/work/NATIVE/LEAN` as `/lab/foundation`, with `.lake/packages` an overlay of the shelf (read-only lower, the
   workspace's own upper layer). The project's `lake-manifest.json` must pin exactly the shelf's revisions; a
   mismatch is refused, never substituted. Lake runs with `MATHLIB_NO_CACHE_ON_UPDATE=1` and never updates.
   Because the project sits where the foundation usually does, the existing tools work unchanged: `file_*`,
   `lake build` (incremental: the build directory persists in the workspace), `beam` (its Lake root is the
   project), `lean_snippet`.
5. **Check.** A new `release_check(workspace)` runs `lake build` of the default targets (which include
   Cascade's `Audit`: axioms, compiler substitutions, route checks), then the research runner's admission
   controls, and, once item 1 is measured, `lake check`. It writes a receipt into the workspace,
   `RELEASE_CHECK.json`: source commit, toolchain and its Lean commit, Mathlib revision, failed modules, the
   Audit's info lines, axioms, times. That receipt is the evidence a candidate's PR carries.
6. **Push.** `workspace_publish` on a release workspace pushes the branch to Cascade (see question 1).

Cost: about 54 MB per checkout plus its build (Cascade compiles in ~6.5 min on this host, measured); a shelf entry
is ~6 GB, shared by every workspace on that revision.

## Questions for the Owner

1. **Pushing to Cascade.** Today nothing on the server can write to Cascade (deliberately; notes O-1). Options:
   - **(a) recommended:** a deploy key with write access on Cascade, used only by the gateway, plus a GitHub
     ruleset on Cascade that protects `main` and `v*` tags from everyone but you. The gateway also refuses any
     branch outside `candidate/*` and `port/*`.
   - (b) No key on Cascade: push to this repository as `cascade-candidate/<name>`; you (or an Action) carry it to
     Cascade.
   - (c) A fine-grained token limited to Cascade's contents: the same power as (a), with an expiry to renew.
2. **Commission.** Research workspaces publish only under a commission. Should release workspaces too (e.g. an
   engineering commission, or the migration's own number), or is creating, building and pushing a candidate
   branch informal, with the PR to Cascade as the review point?
3. **Which threads first.** The 4.36 proof-repair thread (`1.0.1-rc.2`) is the obvious first user. Any other?

Once these are answered: build it as one PR (cascade-job, core, step 52, `release_check`, tests), deploy it with
`ops_deploy`, then send each running release thread the short note on moving onto the server.
