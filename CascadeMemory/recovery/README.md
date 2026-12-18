# Recovery acquisition and replay

Run a fresh acquisition using the commission and participant assigned to this work. Each acquisition captures a new set of inputs, even when the memory has the same Git commit. To repeat an analysis, use the retained snapshot ID with `run.py replay`.

## Acquire inputs

Use an owner-only directory on persistent private storage. The tools require an explicit directory outside Git. Choose storage whose access and backups are appropriate for complete card text and unpublished history.

```bash
export CASCADE_RECOVERY_DATA=/private/persistent/recovery
python3 CascadeMemory/recovery/run.py pull \
  --commission YOUR_COMMISSION --participant-id YOUR_PARTICIPANT \
  --repo /path/to/full-source-checkout \
  --foundation "$CASCADE_FOUNDATION" --foundation-id YOUR_FOUNDATION_RELEASE \
  --foundation-identity /path/to/server/build/identity.json
```

Set `CASCADE_LAB_TOKEN` in the session environment for direct authenticated acquisition. A session with a credential-injecting proxy can omit the token. The REST client uses the standard `https://api.cascadelab.dev/api/v1` endpoint and also recognizes the session's `CASCADE_LAB_URL`. For an existing proxy that supplies its own authentication, pass its REST base with `--api` or `CASCADE_LAB_API`. The client sends the Cascade bearer token only to the standard HTTPS endpoint and refuses redirects. Keep tokens out of endpoint URLs.

`--repo` supplies a full Git checkout. Use `--rev` to select a specific revision, with `HEAD` as the default. The pull keeps that committed tree, the remote-tracking refs and tags present locally, and any cited experimental commits that resolve locally, including commits no longer on a branch. It captures the atlas and design refs when available. Use `--atlas` and `--design` to name alternatives or pass `none`. The pinned subject facts, dispositions, corpus, inherited files and bridges come from committed bytes.

`--foundation` selects one native bundle containing `NATIVE/LEAN`, or one Lean project such as the server’s `/lab/foundation`. Use the release or bundle identifier for `--foundation-id`. With a native bundle, the pull checks the captured source against its native manifest when present. With a server project, `--foundation-identity` is optional and checks the Lean tree, Lake project and toolchain pins against the supplied build’s identity. When the registry has an adopted manifest pin, the pull checks it against the selected source. Without build metadata, the snapshot records the selected source bytes and the limits of release attribution. Omit the foundation options to record foundation evidence as unavailable. The project capture excludes the server’s workspace mount and the Lake build cache. The tool never discovers a client cache or installs Lean.

The pull stores records, revision text, and the available sweep, workspace, commission, release and index responses. `pins.json` lists source identities, unavailable inputs and the reconciled card count. The server responses are observations made during acquisition. The card enumeration is bracketed by a memory head, while other state can change independently. The exact replay guarantee covers what was captured, including missing responses and unresolved Git citations. A pull that fails card reconciliation has no `READY` marker and the replay command refuses it.

Each pull rereads the records by default. `--reuse-record-cache` explicitly reuses record reads for this API, commission and participant in the private data directory. Other live responses are read again. This cache is for acquisition only. To find missing cited Git objects, use `lean_pins.py --snapshot ID`. If you deliberately fetch them using `--repo SOURCE --fetch`, run a fresh acquisition to capture the additional evidence.

## Retain and replay

Keep the full `snapshot/<snapshot-id>/` directory under access-controlled, backed-up storage, including `history.git`, `manifest.json`, and `READY`. The input directory is portable as a unit and contains all locally captured private data. Keep it out of Git, PRs and public storage. Store the printed manifest SHA-256 separately in the private backup record with the snapshot ID. Retain the code revision and the Python and Git versions used for the map. The instrument file hashes and runtime versions are in `pins.json`.

To restore, copy the directory under `snapshot/` in an owner-only recovery data directory, preserving its name. Verify it there before relying on it or retiring the first copy. The record cache and generated map can be omitted from the backup. Apply the same access controls to map outputs and any exported HTML.

```bash
python3 CascadeMemory/recovery/run.py verify --snapshot SNAPSHOT_ID --manifest-sha256 RETAINED_DIGEST
python3 CascadeMemory/recovery/run.py replay --snapshot SNAPSHOT_ID --manifest-sha256 RETAINED_DIGEST
python3 CascadeMemory/recovery/run.py rerun --snapshot SNAPSHOT_ID
```

Replay verifies every captured file and runs all map stages offline into a new `map/<snapshot-id>/` directory. Use `--out-name` for another new output directory and `--with-text` to include full card text in the generated view. `rerun` compares all output bytes from two fresh scratch runs. `change` deliberately changes one record in scratch for a sensitivity check. Earlier unsealed captures are still private evidence, but exact replay requires a sealed snapshot.
