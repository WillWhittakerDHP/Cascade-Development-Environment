# Recovery and host moves

How Cascade comes back if the research server is lost, and how to move it to a new or resized host while showing the
records arrived intact. What stays true lives here. Current sizes, drill results and fingerprints are read live: run
`ops_backup_drill`, then `ops_status` on that op. Its `drill` holds `checks`, the storage `inventory` and the
`manifest` digests.

## What exists, and how each part comes back

| Data | Authoritative home | Copies | Comes back by |
| --- | --- | --- | --- |
| Adopted mathematics | GitHub `Cascade` (tags) | Owner's optional mirror | clone |
| Environment, server code, lessons source, guidance | GitHub `Cascade-Development-Environment` | Owner's optional mirror | clone; `apply.sh` |
| Commissions (numbers, titles, states, participants, briefs of open ones, reviews, first readings, former case identifiers) | server `/srv/cascade-commissions/repo`, a Git repository of its own without a remote; `ACTIVE` marks it | sealed `commissions/` archive (bundle, HEAD, refs, request journal); the drill restores the bundle and checks its recorded HEAD | [below](#restoring-on-a-fresh-host-the-server-is-gone) |
| Case bank (ledger, protected artifacts, requests, packets, inputs) | server `/srv/cascade-bank` | sealed `bank/` archive (+ `HEAD.txt` checkpoint) | `cascadelab bank restore --trust HEAD` |
| Library registry and restricted texts | server `/srv/cascade-library` | sealed `library/` archive (the `inbox` is not sealed: it holds uploads not yet registered) | unpack |
| Lessons readers' store | server `/srv/cascade-lessons/state/lessons.db` | sealed `lessons/` archive | copy in |
| Gateway state (tokens, workspace metadata, receipts), `/etc/cascade` | server | sealed `lab/` archive | unpack |
| Workspaces' unpublished work | server workspaces | sealed `lab/` archive (active workspaces) and `retired/` archive (retired ones, under `workspaces/.retired`): commits not on GitHub as bundles, changed files as tars | per workspace, by hand |
| Toolchains, foundation builds, Mathlib, Loogle index, directory, Beam | rebuilt | none needed | deploy steps 40–55 |
| Lesson site builds | rebuilt | none needed | step 67 |

Every archive is age-encrypted to the server's key **and** the Owner's offline recovery key, kept on the server (14 per kind, from daily backups)
and force-pushed as a snapshot (the newest 4 per kind) to the private backup repository `Cascade-Case-Bank`. The
server's drill shows that the server's key decrypts and restores every kind, and that the remote holds byte-identical
archives. The Owner's key is the way back from the loss of the whole server. Nobody is asked to test it routinely (decision of 19 Dec 2026).

An archive over GitHub's 100 MB file limit (the `lab` archive is the first: 149 MB from 17 Dec 2026, when it began failing
`cascade-backup.service`) leaves the server as numbered parts of at most 90 MB (`NAME.age.part000…`) beside a manifest
`NAME.age.parts` holding the whole file's SHA-256, byte count and part count. The drill joins the remote's parts and compares
them with the local archive and the manifest with both. `owner-recovery-check.sh` joins them into the Owner's copy and fails the
kind, naming the archive, if the manifest or any part is missing, short, extra or corrupt; it never falls back to an older
archive when the newest one did not arrive complete.

## The commission registry

The store `/srv/cascade-commissions/repo` holds numbers, titles, states, participants, the briefs of open commissions,
`continues` numbers, reviews, first readings, and the map by which the bank recognizes an earlier identifier. Of a review it
holds the declarations with the digests read, the reviewer, commission, date and verdict, and grounds and scope given as
names or hypotheses; of a first reading, that it was opened and recorded, by whom, on what and when. `REGISTRY.json` marks it.
Its archive is the kind `commissions`.

It is the only store. `apply.sh` refuses a commit whose code would write another one.

`/commission/pause` (principal beginning `cutover:`) holds commission writes while reads and bindings go on. A flag file in
the store survives a restart.

A deleted commission (`ops_commission_delete`) is in no file of the store or of the request journal. What was committed of it
stays in the repository's Git history, and so in every later archive, which neither rewrites. `deleting.json` beside `repo`
is a deletion under way: the service carries it to its end at its next call or start, or once maintenance is over if
`commissions-paused` stands, and holds other writes until then.
**An archive made before a deletion restores the commission** as it was then, with the request ids that were void since.
After restoring one, read `git log --grep '^commission delete'` in the newest copy of the registry there is, and delete
those commissions again. If no later copy survives, nothing on the server says that they were deleted.

## A workspace whose Git store cannot be read

`present_stores.py workspaces` names each live research workspace whose Git store cannot be read, and those at work. It
changes nothing, and exits 1 if there is one that cannot be read:

```sh
sudo -u cascade-gw env CASCADE_ROOT=/srv/cascade CASCADE_REPO_SNAPSHOT=/opt/cascade/src CASCADE_GATEWAY_CODE=<checkout>/CascadeServer/gateway \
  /opt/cascade/venv/bin/python <checkout>/CascadeServer/deploy/present_stores.py workspaces
```

`<checkout>` is a tree of the deployed release, readable by `cascade-gw`. With `--apply` it cuts each workspace to its own commits
and the present tree, leaves each it cannot read whole and marks it, and the gateway serves nothing from a marked one.
The gateway mends them when it starts, from the server's mirror, and its journal says of each `whole again` or `not mended`.
One that lacks something no branch of the mirror has stays marked (`beyond the mirror`): put its own commits back from the
backup's workspace archive and run the command above with `--apply`, or retire it. A research workspace
of no commission, or of one that has ended, needs neither: once idle it is set aside whole when its name is next asked for. To do by hand what the
gateway does, with it stopped and as `cascade-gw`, fetch everything again; without `--refetch` git
asks only for what its branches do not already claim to have, and reports success with the objects still missing:

```sh
cd /srv/cascade/state/gateway/git/<name>.git
git fetch --refetch /srv/cascade/shared/mirror/repo.git main <its branch, if it was published>
git rev-list --objects --quiet --all HEAD && echo whole
```

If git stops at a line with `unshallow <commit>`, the store lacks a commit its `shallow` file names: `mv shallow shallow.aside`
and run the same fetch again (never `--unshallow`). Once it is whole, delete `shallow.aside`; if it is still not whole, move
it back. Commits only the workspace had are in the backup's workspace archive. Then run the command above with
`--apply`, which cuts the store, writes a new `shallow` and lifts the mark.

A workspace listed `at work` is cut by the gateway at its next chance: when a job of it ends, when it is taken up again, or
when the gateway starts. A job that was running when the gateway stopped is waited for in the same way.

The gateway cuts a store whenever a workspace is synchronized. Commits that only a reflog or an older stash named are bundled
first, in `/srv/cascade/state/gateway/held-commits/<name>/*.bundle`, and are in every daily `lab` archive. In a full clone,
`git fetch <bundle> 'refs/held/*:refs/held/*'` gives them, each under its own id.

## The Owner's copy (optional)

Nothing requires the Owner to keep a copy or to run a drill: backups (daily), their checks and the monthly restore drill are
automatic, and nothing in a migration, cutover or host move waits for the Owner. The Owner may still keep a copy that
survives the loss of both the server and GitHub access. [`scripts/owner-recovery-check.sh`](../scripts/owner-recovery-check.sh)
refreshes the snapshot and bare mirrors of the repositories on a Mac and checks them. It is an optional tool, not a
schedule. Its results never gate anything, and no issue is opened asking for them. Do not reinstate a recurring task for it.

## Restoring on a fresh host (the server is gone)

1. Ubuntu 24.04. Create the admin key login, clone this repository to `/opt/cascade/src`, and restore `/etc/cascade` from the newest `lab/` archive (`etc-cascade.tar`). That restores `server.env`, the backup recipients and the secrets, including the server's own age key. Without that archive, decrypt everything with the Owner's key and create new service keys.
2. Run `apply.sh` with steps 20 to 70 named, not the whole list: `apply.sh COMMIT 20 30 40 45 46 47 50 52 55 60 65 66 67 70`. Step 73 works on the data (the corpus refresh) and comes after it. This rebuilds toolchains, foundations, Mathlib, Loogle, the directory, Beam and the lesson site.
3. Stop the services and `cascade-backup.timer`, then restore the data. First put the archives of the off-server snapshot in `/var/lib/cascade-backup/repo/<kind>/` (join any `.partNNN` files with `cat`): each backup replaces that snapshot whole, and one that would drop a kind it holds is refused (`CASCADE_BACKUP_DROP_KINDS="kind …"` gives a kind up on purpose).
   - **Bank.** Decrypt `bank/`. Run `cascadelab bank validate-snapshot` and then `bank restore snapshot.json /srv/cascade-bank/wd --protected protected --archive inputs/<…>.zip --trust <HEAD.txt head>` as `cascade-bank`; this is the same pair `cascade-backup verify` runs every drill. Copy `requests`, `packets` and `inputs` back. [ledger/README.md](../ledger/README.md) says which copy is writable and how the writer's authority passes. Before any draw, compare the restored head with `HEAD.txt` and with the Owner's last check.
   - **Commissions.** Decrypt `commissions/`. Clone `records.bundle` to `/srv/cascade-commissions/repo`, check that its head is the one in `HEAD`, `touch /srv/cascade-commissions/ACTIVE`, and unpack `requests.tar` in `/srv/cascade-research/`.
   - **Library.** Unpack `library.tar` into `/srv/cascade-library`.
   - **Lessons.** Copy `lessons.db` into `/srv/cascade-lessons/state/`.
   - **Gateway state.** Unpack `gateway-state.tar` into `/srv/cascade/state/`.

   In every case, `chown` to the service's user.
4. Workspaces: their published branches are on GitHub. The drill's `workspaces` check shows every live workspace's unpublished branch heads and uncommitted files come back from `lab/`, by name (`workspaces` in DRILL.json). Unpublished commits are in `ws-<name>.bundle` and changed files in `ws-<name>-changes.tar` (`lab/`; retired workspaces in `retired/`, named with their retirement stamp). Recreate a workspace and fetch or unpack into it when its owner needs it.
5. Start the services and the timer; run `apply.sh COMMIT 65 73`, which starts the registry with its restored commissions and refreshes the corpus. Then run e2e and `ops_backup_drill`; repoint DNS.

## Moving to a new or resized host (planned)

The disk is copied whole, so nothing is rebuilt from backups. The backups are the fallback; the manifest is the proof.

**Before ordering anything**
- [ ] The latest drill passes: every check `ok`, including `commissions`, and offsite `byte-identical`.
- [ ] The inventory shows no unique data outside the sealed set that we have not accepted as a loss. In particular, check the retired workspaces' unpublished work.
- [ ] Ask Contabo how the chosen upgrade is done, and write the answers in the issue:
  - Is the disk carried over byte for byte, or is the server reinstalled?
  - Do the IPv4 and IPv6 addresses change?
  - How long is the downtime?
  - Does the disk grow (partition and filesystem to extend afterwards)?

  From what is published, Contabo offers a paid move that keeps the data and a free option that gives a fresh server, and the main IP may be reconfigured. Confirm with them rather than relying on that.
- [ ] Choose a window with no open commission doing Lean work. Watch `ops_status` → `gateway_jobs`.

**The quiet point**, the only write-free window needed, about 15–30 minutes plus the provider's own downtime:
1. Announce it. Check that `gateway_jobs` shows nothing running or queued (`a_restart_would_interrupt: 0`).
2. Stop the gateway, which stops every outside write (its watch leaves a stopped gateway alone), then lessons, research, library and bank, then the backup timers.
3. `cascade-backup run`, then `cascade-backup manifest`, then `cascade-backup drill`. Keep `MANIFEST.json` and the last archive id.
4. Provider move. If the disk carries over, nothing more is needed. If it is a new server, copy `/srv`, `/etc/cascade`, `/var/lib/cascade-backup`, `/opt/cascade` and `/etc/caddy` with `rsync -aHAX --numeric-ids` from the old host while it is still quiet, then run `apply.sh` on the new one.
5. On the new host, before starting the services: run `cascade-backup manifest` and compare it section by section with the one from step 3. **Every section must match.** Any difference names its section (bank, commissions, library, lessons, gateway_state, workspaces, etc_cascade), and that section is restored from the old host or the archives before going on.
6. Start the services. Repoint DNS if the IP changed (`api.cascadelab.dev` and the lessons host; Caddy renews its certificates on its own). Then run `ops_e2e`, then `ops_backup_drill`. The new host's first drill must pass, and its first off-server push replaces the snapshot.
7. Keep the old host, stopped, until the new one has run for a week with passing drills.

Running jobs are lost at step 2, so step 1 is what protects active Lean work. Workspaces pin their build, and their
overlays re-mount on first use.
