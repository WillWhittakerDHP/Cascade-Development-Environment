# CE-36's sweep of the Lab workspaces (listing read 2026-12-17T14:18:10Z)

The saved `--sweep-dir` of `sources.py` for the population indexed here: `workspaces.json` (the Lab listing, 1,036
workspaces of which 553 live), `ws/` (one receipt per live workspace walked: 552 examined, 1 not walked) and
`blobs/` (workspace-only Lean files by SHA-256). It was kept until 19 December 2026 as base64 parts of
`sweep-inputs.tar.gz` (sha256 `b1c58fc3c807c8d966c32a62ab5708ab4ab280075d91cfad84c2df0a126523b0`, 1,732,522 bytes) in
Lab workspace `eng-do-not-publish-ce36-inputs`; the Owner's decision of 19 December 2026 (#472) made it publishable.

- **This directory is the complete authorized archive.** It holds all 725 files of the archive.
  - `ARCHIVE.json` lists each file with its SHA-256. Each file here was checked against the archive, whose digest
    the workspace's own `private-inputs/verify.py` confirmed on the server (CE-38, 19 December 2026).
  - 52 files were first withheld and then added by the lead's decision of 19 December 2026:
    - 50 come from the proof-reuse experiment workspaces `reuse-blind` and `reuse-blind-chatgpt`. The experiment
      ended; its known answers were published on 7 December as fixtures of the D3 retrieval evaluation
      (`CascadeServer/proposals/deductive-analysis/D3/`).
    - 2 are CE-11 bank-curation files quoting case text, which is not protected (Owner, 4 December 2026).
  - No `withheld.json` is needed. `include` still honours one if a later saved sweep has to leave something out.
- `git-blobs/`: 10 Git blobs (CE-27/CE-28 `Research/Memory/...` files) that the receipts mark as in Git but that the
  pinned population's commits do not reach; read from GitHub by blob id and checked against it.

Replay: `include(sweep_dir=<this directory>, write=False)` gives a result identical to the one over the full archive
(CE-38 check).
`python3 sources.py --sweep-dir CascadeMemory/consolidation/sweeps/ce36-2026-12-17 include` writes into the tree;
run it only where that is intended. The citation input (`--cards`, CE-35's research-memory snapshot
`f920226f0797`) is not stored here.
