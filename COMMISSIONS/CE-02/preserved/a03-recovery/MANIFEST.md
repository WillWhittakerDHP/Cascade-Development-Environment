# a03-recovery: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `a03-recovery` (branch `lab/a03-recovery`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-05T00:43:04Z by oauth:ChatGPT, no commission. Purpose: "Historical B3-A03 recovery, source-bound Lean checking at N-r2".

Listing: 2026-12-05 used `find W -type f -newermt <created+2min>`; re-listed 2026-12-06 with `-newermt <checkout mtime + 20 s>`, which also caught `recovery/check.py` (written 00:43, inside the first two minutes). Both listings agree on the other four digests.

| Workspace path | sha256 | Status |
|---|---|---|
| COMMISSIONS/B3-A03/identity/Recovery.lean | 85384bc5bfd6c70fa7c53a7b90d6c6ee56c993991a8d0411babeb60f1d85c5cc | already published: research/b3-a03-retrospective-realization@b07cac31f5c2 (same path) |
| COMMISSIONS/B3-A03/recovery/check.py | a4b21b458a4741a7ca7464af2c0c48db66f5441a63b94eb757aec9d23e73e5e9 | already published: research/book-iii@40f5f194c74ee4f517bd468d578beb06189fffc7 `COMMISSIONS/B3-A03/identity/check.py` (byte-identical, different directory) |
| COMMISSIONS/B3-A03/recovery/retrospective.py | 689f11634474f8b4aedc09436946a780d09b5a73435d61a228f969775a2052f1 | preserved here, byte-identical |
| COMMISSIONS/B3-A03/recovery/TokenCapacity.lean | 5ef78a0dddca70ec1e8ca22c58878e90dd4111ab29c143ba1252ccff4d0b53ce | preserved here, byte-identical |
| COMMISSIONS/B3-A03/recovery/Recovery.lean | 87a24dec9b8964913ad343ba8f9ffe98b35d1084a59b488b42e72bedb6d49ffe (39829 bytes) | preserved by exact reconstruction: research/book-iii@8981e6539d6128e5154adabd5bc7373dd0c1c4e1 `COMMISSIONS/B3-A03/identity/Identity.lean` (sha256 25f99ab1…0081, 37406 bytes) followed by `Recovery.lean.tail` here. `cat Identity.lean Recovery.lean.tail \| sha256sum` gives 87a24dec…9ffe (checked 2026-12-05 and again 2026-12-06 from 74bc0e3). |

Examination (migration assistant, not the archivist): the new mathematics is `CascadeRecovery.A03.realizable_iff_class_embedding` (a flag assignment is realizable by a designation case iff its identity classes embed in Nat: the token budget applies to classes) and `merged_family_preimage` (the merged family is the preimage of the original under handle precomposition). Two versions exist: the standalone `TokenCapacity.lean` (imports `Identity`) and the appended block in `Recovery.lean`, whose proof differs in two `simp` lines (`simp_all [eqc]`, `Bool.true_eq, if_true`, `dif_pos`). Which one compiled on 1.0.0+lean4.35.0 was not re-checked here. `retrospective.py` holds finite checks (triangle partitions; merged vs original beta projections). Not restricted.

Disposition: leave as historical (explicit pin; purpose names source-bound checking at N-r2).
