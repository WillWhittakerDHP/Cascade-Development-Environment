# a02-recovery: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `a02-recovery` (branch `lab/a02-recovery`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-05T00:32:25Z by oauth:ChatGPT, no commission, pinned explicit. Purpose: "Retrospective source-bound verification of B3-A02". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 20 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| COMMISSIONS/B3-A02/recovery/WithdrawalDepth.lean | e3c4439a10752957cb01ea806ea00c77c4c03caf1cfa93ff2260fbb2d82e2fc2 | already published: research/b3-a02-retrospective-withdrawal@903644389f5fe5dc68647890b6290d5280cdf67e (same path) |
| RESEARCH/A02Recovery/check_historical.py | 16e2d434de29d648fa4d703e0ea4d5da3d54240edbf0fa5841a758989b49a36a | already published: research/book-iii@40f5f194c74ee4f517bd468d578beb06189fffc7 `COMMISSIONS/B3-A02/attribution/check.py` (byte-identical, different path) |
| RESEARCH/A02Recovery/WithdrawalDepth.lean | 9260b780c0979a38edf870eec679cb561460a11ee77d7457dfebfe7d5ca63a2b | preserved here, byte-identical |

Examination (migration assistant, not the archivist): `RESEARCH/A02Recovery/WithdrawalDepth.lean` (1760 bytes) is the earlier draft of the published `COMMISSIONS/B3-A02/recovery/WithdrawalDepth.lean`: it holds `SameAtDepth`, `sameAtDepth_iff` (a bounded deletion experiment of depth h identifies obstructions of size at most h and merges all larger ones) and `sameAtEveryDepth_iff`; the published file adds `blockers` and `survives_iff`. Mathlib-only; nothing restricted.

Disposition: leave as historical (explicit pin; purpose names retrospective source-bound verification).
