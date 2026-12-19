# Custody and reconciliation of #472's remaining items (CE-38, 19 December 2026)

This file accounts for what #472 left open after CE-36. Each item is listed under one heading, with how it was
checked and the later work it belongs to. CE-38 is this commission. CE-39 covers the permanent mechanisms,
including the one resolver for bank, Library, review and Laboratory citations. CE-40 is the transition and
conversion (IMPLEMENTATION.md, the commission table). "Verified" means checked in this session by the stated
means. Anything that could not be checked is marked.

## 1. The raw sweep inputs: saved in the repository

CE-36's raw sweep inputs were held as untracked base64 parts in Lab workspace `eng-do-not-publish-ce36-inputs`.
They are now the saved `--sweep-dir` at [`sweeps/ce36-2026-12-17/`](sweeps/ce36-2026-12-17/README.md).

- **Archive.** `sweep-inputs.tar.gz`, sha256 `b1c58fc3c807c8d966c32a62ab5708ab4ab280075d91cfad84c2df0a126523b0`,
  1,732,522 bytes.
  - Verified on the server by the workspace's own `private-inputs/verify.py` (`python_script`, exit 0, `ok: true`).
  - Verified again after transfer through the Lab REST API (`file_read` of the three parts, reassembled locally:
    same digest).
- **Contents.** 725 files, 10.8 MB unpacked:
  - `workspaces.json`, the Lab listing read 2026-12-17T14:18:10Z: 1,036 workspaces, 553 live;
  - 553 receipts in `ws/` (552 examined, 1 not walked);
  - 171 workspace-only Lean files in `blobs/`.
  - No input pin (`inputs.json`) was saved by CE-36.
  - `ARCHIVE.json` gives every archived file's SHA-256, and every file kept here was checked against it.
- **Complete.** All 725 files are saved, each checked against `ARCHIVE.json`.
  - 52 files were first withheld and then added by the lead's decision of 19 December 2026.
  - 50 are from `reuse-blind` (9) and `reuse-blind-chatgpt` (41). The experiment ended; its known answers were
    published on 7 December as fixtures of the D3 retrieval evaluation
    (`CascadeServer/proposals/deductive-analysis/D3/QUERY_SHEET.md`, `STAGE1.md`).
  - 2 are CE-11 bank-curation files quoting case text, which is not protected (Owner, 4 December 2026). This is
    not the bank's store, reader packets or ledger state:
    - `bank-curate-ce11-b15` `COMMISSIONS/CE-11/banker15/SplitHash.lean` holds four cases.
    - `ce11-banker13-r6` holds case `CB-20261209-fb9f2b`.
  - The workspace's `DO-NOT-PUBLISH.md` and `README.txt` say the archive holds no bank data. These two files show
    that statement is wrong.
  - COVERAGE.md's two `reuse-blind` rows (and `sources.py`, `population.workspaces.json`) no longer call those
    workspaces unpublishable.
- **Ten Git blobs** that the receipts mark as in Git, but that no pinned population commit reaches, are saved in
  `git-blobs/`. They are CE-27/CE-28 `Research/Memory/...` files whose `lab/eng-ce2{7,8}-*` branches are gone.
  They were read from GitHub by blob id and checked against it.
- **Replay.**
  - `sources.include(sweep_dir=sweeps/ce36-2026-12-17, write=False)` gives a result identical to the same call
    over the full archive. `include` reads `git-blobs/`, and honours a `withheld.json` if a later sweep needs one.
  - Counts: 552 examined, 34,080 Lean files read, 0 unreadable, 187 distinct files outside the population.
  - Over today's tree it would add 63 files (the committed `population.workspaces.json` has 57). The tree has
    changed since CE-36, and its Git object set differs from CE-36's clone. It is a usable sweep source, not a
    byte reproduction of the committed output.
  - The citation input (`--cards`, CE-35 snapshot `f920226f0797`) is not part of the archive.
- **Retirement.** The authorized content of `eng-do-not-publish-ce36-inputs` is all in this directory. The lead
  retires the workspace once the commit is verified on a pushed branch (ENGINEERING §5).

## 2. Workspaces

Live CE-36 and related engineering workspaces, as they stood on 19 December 2026 (`workspace_status`, then
`git ls-remote` / GitHub compare). On that day the listing showed 1,094 workspaces, 164 of them live.

| workspace | state | material | action |
| --- | --- | --- | --- |
| `eng-ce36-s2b` | dirty at ee49b19a | whole-tree build of the 1.0.1 tree; staged account.py and ledgers | keep (lead: Lab call-path demonstration) |
| `eng-ce36-s2-fresh` | dirty at 42bdec58 | uncommitted round-1 edits | keep (evidence for IMPLEMENTATION "G") |
| `eng-do-not-publish-ce36-inputs` | dirty at d33f6c31 | the sweep archive, now complete in the repository | lead retires after the push (§1) |
| `eng-ce36-verify` | clean, `lab/eng-ce36-verify` 433e84cc | published 19 Dec with ~500 MB `.ce36-build/*.olean` | keep; lead reports to the Owner |
| `eng-ce36-final` | clean, `lab/eng-ce36-final` 13f41489 | as above | keep; lead reports to the Owner |
| `eng-ce36-s2c` | clean, `lab/eng-ce36-s2c` 2bc36bdd | published; git-ignored candidate foundation build `.work/candidate/75d6f44378cd` | keep for #481 (lead decides) |
| `eng-ce36-int-probe` | dirty at Cascade cdcd895 (`probe/ce36-integration`, not on GitHub) | `RELEASE_CHECK.json` and unknown edits under `NATIVE/` | keep; content not examined (no diff without a server write) |
| `eng-ce36-int-probe2` | dirty at Cascade 75d6f443 (`probe/ce36-integration-final`, not on GitHub) | `RELEASE_CHECK.json` (release check of Cascade#5) | keep, as above |
| `eng-ce36-cand-p` | dirty at Cascade cdcd895 (`probe/ce36-cand-route-b`, not on GitHub) | unknown edits under `NATIVE/` | keep, as above |
| `eng-ce36-s2` | clean, = `lab/eng-ce36-s2` 1b4d42f4 | published | **retired** |
| `eng-ce36-cand-1` | clean, = `lab/eng-ce36-cand-1` 4806f9be | published | **retired** |
| `eng-ce36-cand-2` | clean, = `lab/eng-ce36-cand-2` ead1ce60 | published | **retired** |
| `eng-ce36-demo-fresh` | clean, = `lab/eng-ce36-demo-fresh` fe41e6aa | published | **retired** |
| `eng-ce36-addendum` | clean, = `lab/eng-ce36-addendum` a24fc0d3 | published | **retired** |
| `eng-ce36-instruments` | clean, = `lab/eng-ce36-instruments` b0bc3977 | published | **retired** |
| `eng-ce36-closing` | clean, = `lab/eng-ce36-closing` 4d5c7c02 | published | **retired** |
| `ce22-gt-h` | clean, = `lab/ce22-gt-h` 9c57c8e6 | published (2 Lean files) | **retired** |
| `eng-merge-09cd2ace` | clean at its base 09cd2ace (in `main`) | none | **retired** |
| `eng-client-successor-f1439` | clean at its base f1439da9 (in `main`) | none | **retired** |
| `eng-client-continuity-80279` | clean at its base 80279c9d (head of `repair/verified-subjects`) | none | **retired** |

Notes on the table:

- **Who published.** Every "published" commit above was made on 19 December 2026 between 05:53 and 06:00 by an
  earlier CE-38 engineer.
- **Build output on five branches.** The commits on `lab/eng-ce36-{s2,s2c,cand-1,addendum,closing}` carry
  `graph0.txt` … `graphN.txt` at the repository root. These are build output: elaborating
  `Successor/Atlas/lean/1.0.1/BuildIndex.lean` writes them (§4). They are small, and this session cannot remove
  them.
- **How retirements were done.** Each workspace was rechecked (`workspace_status`, remote head) immediately
  before it was retired. Its files stay under `workspaces/.retired`.
- **Earlier clearance not redone.** The backlog clearance of 19 December (04:16Z) was not redone. Of the
  workspaces live at the sweep, 399 have been retired since.
- **One live workspace outside this inventory.** `consult-lean-truth` (no commission; read-only consultation,
  created after the sweep) belongs to none of the groups above and was left alone.

**The 15 cited workspaces.** 251 card citations name a file in one of 15 workspaces (COVERAGE.md, "Workspace
citations"). All 15 are live, clean, and at a published `lab/*` commit.

- Each of the 25 cited files was read from GitHub at that commit. Its blob id equals the one the sweep recorded
  for the cited version (25 of 25).
- The commits contain Lean files only (plus one verification receipt in `port-measurement-fibres`).
- The durable pins are:

| workspace | commit |
| --- | --- |
| `a001-incidence` | a2242be4ec4f85b3bc7db05857f7090ef7a75da1 |
| `a003-coparticipation-order` | 06b072c56f08099e075a117788a465b41e809d13 |
| `a003-corr-closure` | 1f860bb4237da13652bad4b15b9739799673cb64 |
| `a003-directional-refinement` | ed458511a18a1561f42a85d9b3dec2d7ee7a94b3 |
| `a003-section-sharp` | 502ba6704815e21fff2184638c91b920ae041fa0 |
| `critic-a001-lifts` | 9403db761f3a262409ef6f191be26062afe2782a |
| `critic-a003-coparticipation` | 08ef6926ee5d6421539d9374f7191272ee29ecd1 |
| `critic-a003-corrclosure` | 65bd3b2ea92a98d424cc9e8cebf53c9a75b9286c |
| `critic-a003-sharp` | 784aa5aed14b35f7c52b4e05ac9dd1e75914c5f9 |
| `critic2-a002-pq` | cce85cd880bd8dacb92865d371a3e0ffd5f04cb9 |
| `critic4-a003-directional` | 42a6ebe5dd896b87216d24c185ee04f71c472148 |
| `formal-a002-listing` | 172a3401dc02f09273d9b71b3868ec54b2889533 |
| `formal-a002-nested` | 35a198b8f48c57b380518c8b0dccde2e75e786c8 |
| `formal-span-mult` | 7c6e30cb1604c9d3476621bc2213e2ca6928e539 |
| `port-measurement-fibres` | fbe5adc03b366a0816cddc471f356ca5758999d0 |

These are research workspaces of other commissions. They were not retired. The cards still name the workspace, so
re-pointing the citations to these commits is resolver and conversion work (**CE-39** resolver, **CE-40**
conversion).

## 3. Sources that were not read

- **Retired before the sweep: 483 workspaces.** Their count is unchanged; the sweep listing records exactly these
  483 as retired when it was read. Their metadata is listed, but their files were not read. 28 have a `lab/*`
  branch among the Git refs read (CE-36, #472 §3; not rechecked). A full reread needs the retired copies on the server. **Open, CE-40**, if the
  conversion wants them; otherwise a stated coverage limit.
- **Created after the sweep: 58 workspaces.** None was swept.
  - 48 are e2e runs (`CE-99` and `e2e-*`), disposable by purpose, all retired.
  - The CE-36 ones are those in §2, whose published or kept material is listed there.
  - `consult-lean-truth` is live, read-only and holds no research Lean by its purpose. That last point was not
    checked.
- **Six pre-Lab archive ZIPs** are named by 39 `archive:sha256` citations (COVERAGE.md, "Archives"). They are a
  recorded coverage limitation (Owner, #472 comment of 19 Dec; #435 closed). Nothing waits for them.
- **31 citations resolve to nothing** (COVERAGE.md, "Citations that resolve to nothing"). This is unchanged. Each
  is a declaration missing from the file at its pin. **CE-39** resolver: report as unresolved correspondence.
- **Excluded by decision** (`assemble.py`): `sources/`, `CASCADE/`, `ce22/`, tooling. This is unchanged.

## 4. Builds that fail

The lead's whole-tree build at 1.0.1 has 816 modules: 773 ok, 6 failed, 37 blocked. The maintained build has 20
files: 19 ok, 1 failed. Verified by reading their `STATUS.json` files.

- **Meant to fail (4).** These are the `_INVERTED` controls under `COMMISSIONS/B3-A01/`, declared in
  `negative_controls.json`.
- **Declared history (1 + 37 blocked).** This is the Gen 9 snapshot
  `RECOVERIES/gen9-recovery/historical/gen9-final-lean/Cascade.lean` and the files behind it.
- **`bridges/B007Bridge.lean` (maintained build).** It is declared history in `negative_controls.json`
  (00a1fef6): checked evidence at its own pin, enacted by CE-36's merges.
- **`Atlas/lean/1.0.1/BuildIndex.lean`: not declared anywhere.** This is a tool, not research Lean. Its `run_cmd`
  writes `W/graph{n}.txt` (lines 91, 94) and fails where the build's working directory has no `W/`, as in the
  local build. #472 counted 774 modules compiling on the server, one more than here; this is probably that
  module, but the server side was not checked. **CE-38 decision for the lead:** exclude it as tooling, or declare
  it, so that it neither fails nor writes files into a checkout.
- **Inherited A001 pins.** `Inherited/A001/LiftAlgebra.lean` and `RegionRoute.lean` compile on the adopted 1.0.1
  build: all six `Inherited` files are ok in the maintained build. They fail only on the unadopted candidate
  (Cascade#5). They stay pinned unchanged. Their candidate failure is an item for the candidate edition (#481,
  adoption).

## 5. Historical and pinned files

- **History and controls.** `negative_controls.json` holds 4 controls and 2 history entries: Gen 9 `Cascade.lean`
  and `B007Bridge.lean`.
- **Pinned sources.** `Successor/Pinned/BookIIIPreparation/` holds 10 pinned Book III sources (`PIN.json`). These
  are the imports of 7 files that reached outside the population. The tools leave `Pinned/` alone.
- **Inherited sources.** `Inherited/` holds the inherited sources of the maintained subjects (§4 for A001).
- **Removed transfer copy.** `COMMISSIONS/B3-A10/histories/Transfer.lean` and `TransferAccounts.lean` were
  removed. The original check stands at its pinned commit (#472 §4).

## 6. Withdrawals and stale uses: records that cite deleted names

No record was edited. Survivors are taken from `mapping.json`: each entry gives the old name, its survivor and
the ledger it came from. Some survivors live only in the foundation candidate (`Cascade:NATIVE/...` in the
mapping). Which of them are also in 1.0.1 was not checked.

| record | where | stale name → survivor (ledger) |
| --- | --- | --- |
| Library `CARD-0015`, `FRM-0001` (server Library, LIB-P01 at `bc46ebb`) | named in `COMMISSIONS/LIB-P01/RETURN.md` and the preserved critic file `Successor/COMMISSIONS/CE-02/preserved/critic2-frm0001/.../Critic2Checks.lean` | `CascadeCompanion.Refinement.Stable` → `IsBisim`; `stable_iff_isBisim` → `IsBisim` (p2-x; the mapping's note says records now need `isBisim_iff_blocks`) |
| `CascadeMemory/subjects/matching/seed.json` | line 8 | `Cascade.Relational.push_eq_zoomRel` → `Cascade.Relational.push` (foundation) |
| | 481 | `Research.B023.Passage.ex_compVia_iff_of_B1` → `Organization.Lift.ex_compVia_iff` (m6) |
| | 486 | `Research.B023.Passage.through_eq_iff_meet_of_release` → `…Passage.through_eq_iff_meet` (research-copies-2) |
| | 521 | `Research.B023.Critic.through_iff_of_release` → `Research.B023.Passage.through_iff` (research-copies-2) |
| | 725 | `A001.RegionRoute.tc_of_tc_lift'` → `Organization.Lift.tc_of_tc_lift` (research-copies-4) |
| | 740, 745 | `A001.RegionRoute.zoomRel_onRegions`, `onRegions_zoomRel` → `A001.RegionRoute.zoomRel_iff_onRegions` (lead: two directions as one statement) |
| | 755 | `A001.RegionRoute.zoom_exact_of_regions` → `Cascade.Abstraction.zoom_exact` (research-copies-4) |
| | 760 | `CriticA001.all_tc_of_tc_lift` → `A001.RegionRoute.all_transGen_of_tc_lift` (research-copies-4) |
| | 765 | `CriticA001.tc_of_tc_lift_derived` → `Organization.Lift.tc_of_tc_lift` (research-copies-4) |
| `CascadeMemory/subjects/withdrawal/legacy.json` | line 320 | `B005.MeetFutures.Withdrawal.isSupport_iff_mem_min` → `Corpus.Withdrawal.IsGround / Grounds / MinComplete` (c3) |
| `CascadeMemory/subjects/matching/legacy.json` | — | no name in `mapping.json` found |

- **Not mechanical renames.** The seed and legacy records cite names at their pinned sources, where the names
  still exist. Rewriting them in place would break the pin. Two survivors merge two statements into one, and one
  maps to three. None is a mechanical rename.
- **Where they belong.** All of them are **CE-40** conversion work, resolved through **CE-39**'s resolver with
  this mapping. The Library records are server records, outside this repository.

## 7. Other open items from #472, by owner

- **46 workspace-derived units.** Accepted as published (Owner, 19 Dec). Rebuild the index with them at the next
  regeneration (`index.py build --include-unpublished`): **CE-38** (lead/routine).
- **Foundation candidate.** Adoption of Cascade#5 and the #481 tree, including the repin-or-fail decision for the
  A001 pins: adoption (#473), not CE-38.
- **Instrument defects.** The defects in #472 §5 are carried by #480 for CE-38's routine and engine engineers.
- **`subjects/withdrawal`.** The subject's owner reads the rewritten sentence in `account.md` (#472 §4).
