# Free legacy Debian system IDs

Use this only for a shortage of local system UIDs or GIDs (100–999). Run
`sudo /usr/local/sbin/cascade-job id-census` and check the scheduler's failing
installer message first. Workspace retirement locks the user but keeps the IDs.
The offline helper preserves account names and moves both numbers to unused
slots in 20000–59999. It does not make old workspace names available, delete
accounts, publish files, or change live workspaces.

## Before running

* Schedule downtime, drain jobs and power down the installed OS. Take and verify
  a restorable snapshot of **every** host disk, including account databases,
  Git directories, workspace trees, pins, ACLs, and extended attributes.
  The routine retired-workspace backup has size caps and can omit files.
* Use a trusted rescue Linux system. Mount the stopped Debian system at
  `/mnt/cascade-host` and mount **all** its persistent filesystems at their
  normal locations below it. Do not bind any running system directories or
  mount virtual filesystems there. Keep the rescue checkout outside that tree.
  Use the default Cascade layout under /srv/cascade and local passwd/group
  accounts. Check the installed fstab and `findmnt -R /mnt/cascade-host`.
  Stop if there are missing volumes, remote identities, containers sharing IDs,
  non-POSIX ACLs, quotas tied to these IDs, or other external numeric-ID
  references. The script checks local paths, ownership and Linux POSIX ACLs
  only. It cannot discover offline disks or references embedded in application
  data. Restoring older archives by numeric ID after migration is unsafe.
* The helper reads every inode twice on apply. A dry run needs only read access.
  Ensure sufficient maintenance time and mount writable before applying.
  Run from the root of this reviewed checkout in rescue mode.

```sh
sudo python3 -I CascadeServer/sbin/cascade-reclaim-ids /mnt/cascade-host --limit 20
```

Inspect the proposed mapping. Choose the smallest useful batch. Keep the
mapping with the snapshot. Each candidate must have matching retired metadata,
an archived tree and pin, a locked and expired account, a private group, and
no active path. Any selected UID/GID in ownership or named ACLs outside the
corresponding tree blocks the entire batch. Investigate such conflicts before
proceeding. Never delete accounts to bypass a refusal.

```sh
sudo python3 -I CascadeServer/sbin/cascade-reclaim-ids /mnt/cascade-host --limit 20 --apply --snapshot-verified
```

**If apply fails or is interrupted, keep the OS stopped and restore all disks
from the verified snapshot.** Changes across trees, pins and account databases
cannot be atomic. The script checks for old ownership and ACL references before
replacing group and passwd. It leaves shadow, metadata, Git history, file
contents and workspace names in place. On success, unmount the installed
filesystems cleanly, boot normally, and verify the census and service health.

```sh
sudo /usr/local/sbin/cascade-job id-census
sudo systemctl is-active cascade-gateway
```

Check the mapped names with `id` and the retired trees with `getfacl -n`
before restarting the scheduler installer. Repeating the same batch command
selects the **next** eligible accounts. Use a new preview before each batch.
