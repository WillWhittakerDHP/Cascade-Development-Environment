# CE-36's sweep of the Lab workspaces (listing read 2026-12-17T14:18:10Z)

The saved `--sweep-dir` of `sources.py` for the population indexed here: `workspaces.json` (the Lab listing, 1,036
workspaces of which 553 live), `ws/` (one receipt per live workspace walked: 552 examined, 1 not walked) and
`blobs/` (workspace-only Lean files by SHA-256). It was kept until 19 December 2026 as base64 parts of
`sweep-inputs.tar.gz` (sha256 `b1c58fc3c807c8d966c32a62ab5708ab4ab280075d91cfad84c2df0a126523b0`, 1,732,522 bytes) in
Lab workspace `eng-do-not-publish-ce36-inputs`; the Owner's decision of 19 December 2026 (#472) made it publishable.

- `ARCHIVE.json`: the archive's digest and every file it holds, with its SHA-256 and whether it is here. Each file
  here was checked against the archive whose digest the workspace's own `private-inputs/verify.py` confirmed on the
  server (CE-38, 19 December 2026).
- `withheld.json`: 52 workspace-only files that are not here, with their blob id, size, declaration count, holders
  and the reason: 50 from the blind proof-reuse experiment workspaces `reuse-blind` and `reuse-blind-chatgpt`, and
  2 CE-11 bank-curation files that embed bank case text. `include` uses their recorded declaration count and
  refuses if one of them would be placed in the tree. They remain in the archive in the workspace above.
- `git-blobs/`: 10 Git blobs (CE-27/CE-28 `Research/Memory/...` files) that the receipts mark as in Git but that the
  pinned population's commits do not reach; read from GitHub by blob id and checked against it.

Replay: `include(sweep_dir=<this directory>, write=False)` gives the same result as the full archive (CE-38 check).
`python3 sources.py --sweep-dir CascadeMemory/consolidation/sweeps/ce36-2026-12-17 include` writes into the tree;
run it only where that is intended. The citation input (`--cards`, CE-35's research-memory snapshot
`f920226f0797`) is not stored here.
