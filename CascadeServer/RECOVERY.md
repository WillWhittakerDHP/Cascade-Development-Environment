# Recovery and host moves

How Cascade comes back if the research server is lost, and how to move it to a new or resized host while showing the
records arrived intact. What stays true lives here. Current sizes, drill results and fingerprints are read live: run
`ops_backup_drill`, then `ops_status` on that op. Its `drill` holds `checks`, the storage `inventory` and the
`manifest` digests. Background: CE-20 (#386).

## What exists, and how each part comes back

| Data | Authoritative home | Copies | Comes back by |
| --- | --- | --- | --- |
| Adopted mathematics | GitHub `Cascade` (tags) | Owner's mirror (below) | clone |
| Environment, server code, lessons source, guidance | GitHub `Cascade-Development-Environment` | Owner's mirror | clone; `apply.sh` |
| Research memory (records, history) | server `/srv/cascade-research/repo`, pushed after every write to private `Cascade-Research-Memory` | sealed `research/` archive (bundle of every ref, as one consistent snapshot, plus the request journal, transcripts and key); Owner's mirror | step 65 clones GitHub; the archive adds anything unpushed |
| Commissions (identities, briefs, phases, states, participants, returns, handoffs, reads, transcripts; their history) | after the transfer (CE-37): server `/srv/cascade-commissions/repo` (own Git repository, `ACTIVE` marks it; no remote unless the Owner adds one), transcripts beside it; before it: inside the research repository above | sealed inside the `research/` archive as `commissions/` (bundle, HEAD, refs, `state.tar`); the drill and `owner-recovery-check.sh` restore the bundle and check its recorded HEAD | decrypt the research archive, clone `commissions/records.bundle` and unpack `state.tar` into `/srv/cascade-commissions`, then the research service |
| Research atlas editions (historical coordinates and stable permalinks) | server `/srv/cascade-research/atlas/editions/` | sealed `atlas/` archive with SHA-256 manifest | decrypt, verify, and copy completed edition JSONs unchanged before starting the research service |
| Case bank (ledger, protected artifacts, requests, packets, inputs) | server `/srv/cascade-bank` | sealed `bank/` archive (+ `HEAD.txt` checkpoint) | `cascadelab bank restore --trust HEAD` |
| Library registry and restricted texts | server `/srv/cascade-library` | sealed `library/` archive (the `inbox` is not sealed: it holds uploads not yet registered) | unpack |
| Lessons readers' store | server `/srv/cascade-lessons/state/lessons.db` | sealed `lessons/` archive | copy in |
| Gateway state (tokens, workspace metadata, receipts), `/etc/cascade` | server | sealed `lab/` archive | unpack |
| Workspaces' unpublished work | server workspaces | sealed `lab/` archive (active workspaces) and `retired/` archive (retired ones, under `workspaces/.retired`): commits not on GitHub as bundles, changed files as tars | per workspace, by hand |
| Historical archives (originals that `archive:sha256:` citations name) | server `shared/historical-archives/<sha256>/`, staged by `cascade-admin archive-stage` | sealed `historical/` archive; the drill checks every ZIP against its digest | unpack into `/srv/cascade/shared/` |
| Toolchains, foundation builds, Mathlib, Loogle index, directory, Beam | rebuilt | none needed | deploy steps 40–55 |
| Lesson site builds | rebuilt | none needed | step 67 |

Every archive is age-encrypted to the server's key **and** the Owner's offline recovery key, kept on the server (60 per kind)
and force-pushed as a snapshot (the newest 4 per kind) to the private backup repository `Cascade-Case-Bank`. The
server's drill shows that the server's key decrypts and restores every kind, and that the remote holds byte-identical
archives. Only the Owner can show that their own key decrypts them (next section).

An archive over GitHub's 100 MB file limit (the `lab` archive is the first: 149 MB from 17 Dec 2026, when it began failing
`cascade-backup.service`) leaves the server as numbered parts of at most 90 MB (`NAME.age.part000…`) beside a manifest
`NAME.age.parts` holding the whole file's SHA-256, byte count and part count. The drill joins the remote's parts and compares
them with the local archive and the manifest with both. `owner-recovery-check.sh` joins them into the Owner's copy and fails the
kind, naming the archive, if the manifest or any part is missing, short, extra or corrupt; it never falls back to an older
archive when the newest one did not arrive complete.

## Commissions (CE-37)

Commission records are a repository of their own, apart from the card store. What this means for recovery:

- **Two different rollbacks.** *Software rollback* (deploying an earlier commit) does not move data. Do not deploy a
  commit that lacks `commissions_migrate.py` while `/srv/cascade-commissions/ACTIVE` exists: `apply.sh` refuses.
  *Data restoration* (unpack an archive) returns the records to the time the archive was made, losing later writes. *Reversal*
  keeps the later writes: it pauses commission mutations, replays the store's commits since the import onto the card
  repository (each carrying a `Cascade-Research-Alias: <store sha>` trailer, so a second run changes nothing), copies
  transcripts, and removes `ACTIVE`.
- **What still points at the card repository.** Imported history keeps its original commit ids: `legacy/ARCHIVE.json`
  pins the card repository at the import (`card_head`), and preservation markers (`research log through <sha>`) and
  return/handoff records written before the transfer name commits there. That repository may be archived read-only, but
  it must stay retrievable (private `Cascade-Research-Memory`, the sealed `research/` archive, the Owner's mirror).
  Without it, old markers are reported *unavailable*, never as covered.
- **Pause.** `/commission/pause` (principal beginning `cutover:`) refuses commission mutations (open, participant,
  handoff, return, mark, state, transcript) while reads, bindings and card writes continue. A flag file in the store (or
  the research root before the transfer) survives a restart.
- **Restore on a fresh host.** After the research archive is unpacked, if it holds `commissions/records.bundle`, clone it
  to `/srv/cascade-commissions/repo`, unpack `state.tar` there, `touch ACTIVE`, and let step 65 write
  `CASCADE_COMMISSIONS_ROOT` into `research.env`. `cascade-backup drill` fails if the archive holds no such bundle
  while the store is active.

## The Owner's copy and key drill

This is a recovery copy on the Owner's Mac or an attached drive. It is never a system of record: nothing reads from it
while the server lives. It is worth having because it survives the loss of both the server and GitHub access.

1. Once: `brew install age zstd`. The backup and memory repositories are private, so the Mac needs the Owner's own GitHub access (SSH key or `gh auth login`).
2. Put the copy on an encrypted volume: FileVault, or an external drive formatted APFS (Encrypted). The research memory mirror is private plaintext; the archives are encrypted anyway.
3. Run, with the offline key attached:
   ```bash
   scripts/owner-recovery-check.sh /Volumes/KEY/cascade-recovery.agekey /Volumes/Recovery/CascadeRecovery
   ```
   Both paths are examples: use wherever the key and the copy actually live. The script does three things:
   - refreshes the encrypted snapshot, and keeps every archive it has ever seen under `archives/`;
   - refreshes bare mirrors of `Cascade`, `Cascade-Development-Environment` and `Cascade-Research-Memory` under `git/`;
   - decrypts the newest required archives **with the key you gave it** and verifies their contents (including retired-workspace bundles and atlas-edition checksums), then deletes the plaintext.
4. Paste `last-check.txt` into the owner-action issue. It contains stamps, commit ids and counts, and no secrets or case text. `RESULT ok` with a `research: … HEAD <id>` line is the evidence that the Owner's key can recover Cascade.
5. Then eject the key. Repeat monthly, and before any host move.

The key file is read only by `age -d`; the script never copies or prints it. A key that is not a recipient fails with
`does not decrypt with this key`. The archives' recipients are set on the server in
`/etc/cascade/owner-recovery-recipients` (public halves only; step 70).

## Restoring on a fresh host (the server is gone)

1. Ubuntu 24.04. Create the admin key login, clone this repository to `/opt/cascade/src`, and restore `/etc/cascade` from the newest `lab/` archive (`etc-cascade.tar`). That restores `server.env`, the backup recipients and the secrets, including the server's own age key. Without that archive, decrypt everything with the Owner's key and create new service keys.
2. Run `apply.sh` (steps 20–70). This rebuilds toolchains, foundations, Mathlib, Loogle, the directory, Beam and the lesson site, and clones the research memory from GitHub.
3. Stop the services, then restore the data:
   - **Bank.** Decrypt `bank/`. Run `cascadelab bank validate-snapshot` and then `bank restore snapshot.json /srv/cascade-bank/wd --protected protected --archive inputs/<…>.zip --trust <HEAD.txt head>` as `cascade-bank`; this is the same pair `cascade-backup verify` runs every drill. Copy `requests`, `packets` and `inputs` back. [ledger/README.md](../ledger/README.md) says which copy is writable and how the writer's authority passes. Before any draw, compare the restored head with `HEAD.txt` and with the Owner's last check.
   - **Research.** Decrypt `research/`. If its `HEAD` is not on GitHub (unpushed writes), run `git fetch records.bundle 'refs/heads/*:refs/remotes/backup/*'` in `/srv/cascade-research/repo` and fast-forward. Unpack `state.tar` into `/srv/cascade-research`.
   - **Atlas.** Decrypt `atlas/`; verify `SHA256SUMS` over all `editions/*.json` before restoring. Copy the exact immutable editions to `/srv/cascade-research/atlas/editions/` with `cascade-research` ownership before starting services. Do not recalculate their layouts: historical permalinks must return the same edition bytes.
   - **Library.** Unpack `library.tar` into `/srv/cascade-library`.
   - **Lessons.** Copy `lessons.db` into `/srv/cascade-lessons/state/`.
   - **Gateway state.** Unpack `gateway-state.tar` into `/srv/cascade/state/`.

   In every case, `chown` to the service's user.
4. Workspaces: their published branches are on GitHub. Cards cite workspace Lean by workspace and path, so the unpublished work is the evidence behind those citations; the drill's `workspaces` check shows every live workspace's unpublished branch heads and uncommitted files come back from `lab/`, by name (`workspaces` in DRILL.json). Unpublished commits are in `ws-<name>.bundle` and changed files in `ws-<name>-changes.tar` (`lab/`; retired workspaces in `retired/`, named with their retirement stamp). Recreate a workspace and fetch or unpack into it when its owner needs it.
5. Start the services; run e2e and `ops_backup_drill`; repoint DNS.

## Moving to a new or resized host (planned)

The disk is copied whole, so nothing is rebuilt from backups. The backups are the fallback; the manifest is the proof.

**Before ordering anything**
- [ ] The latest drill passes: every check `ok`, including `atlas` with the expected historical editions, research `refs as recorded`, and offsite `byte-identical`.
- [ ] The Owner's key drill (above) gives `RESULT ok` within the last week, including `atlas` and `retired` lines.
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
2. Stop the gateway, which stops every outside write, then lessons, research, library and bank, then the backup timers.
3. `cascade-backup run`, then `cascade-backup manifest`, then `cascade-backup drill`. Keep `MANIFEST.json` and the last archive id. Check that the research memory shows `unpushed 0` in `cascade-admin health`.
4. Provider move. If the disk carries over, nothing more is needed. If it is a new server, copy `/srv`, `/etc/cascade`, `/var/lib/cascade-backup`, `/opt/cascade` and `/etc/caddy` with `rsync -aHAX --numeric-ids` from the old host while it is still quiet, then run `apply.sh` on the new one.
5. On the new host, before starting the services: run `cascade-backup manifest` and compare it section by section with the one from step 3. **Every section must match, including `atlas`.** Any difference names its section (bank, research, library, lessons, gateway_state, workspaces, etc_cascade), and that section is restored from the old host or the archives before going on.
6. Start the services. Repoint DNS if the IP changed (`api.cascadelab.dev` and the lessons host; Caddy renews its certificates on its own). Then run `ops_e2e`, then `ops_backup_drill`. The new host's first drill must pass, and its first off-server push replaces the snapshot.
7. Keep the old host, stopped, until the new one has run for a week and the Owner's key drill passes against it.

Running jobs are lost at step 2, so step 1 is what protects active Lean work. Workspaces pin their build, and their
overlays re-mount on first use.
