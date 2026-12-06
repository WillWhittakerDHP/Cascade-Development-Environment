# critic-lib-p01: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `critic-lib-p01` (branch `lab/critic-lib-p01`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-04T05:11:53Z by oauth:Claude, no commission recorded on the workspace (LIB-P01 critic-1), pinned "ordinary (at creation)". Purpose: "LIB-P01 critic-1: counterexamples and exactness checks for C1-C4". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 20 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| COMMISSIONS/LIB-P01/bridge/CascadeBridge/Critic.lean | 7b608b5c17b003dfede663d6c77de2dd241b36022db8baedc927d426051b7879 (3575 bytes) | preserved here, byte-identical |

Examination (migration assistant, not the archivist): this is the probe file that `COMMISSIONS/LIB-P01/RETURN.md` (main) names as "unpublished in lab workspace `critic-lib-p01`". It proves `stable_iff_back` (relational stability of agreement is Book I's `Cascade.Relational.Back` along the joint view), `back_graph_iff_respects`, `isBisim_iff_back`, `no_omega_language` (the C3 obstruction for every language whose agreement contains the ω-intersection of the iterates) and `finiteDepth_sub_omega`. Its C3 and C4 corrections were carried into the registered bridges BRG-0001 and BRG-0002 (both kernel-checked, assessment "survived"), under the names `stable_iff_back`, `csr_iff_back_view`, `no_omegaCoarse_language`, `finiteDepth_omegaCoarse`. Not restricted.

Disposition: retire (completed critic probe; its results are recorded in the LIB-P01 return and the library bridges).
