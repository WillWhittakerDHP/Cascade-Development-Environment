+++
id = "R-20261202-n-obl-cost"
kind = "obligation"
status = "open"
targets = ["execution"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry COST", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), source coverage ledger §2.1 (routes FR OPP-07 outside Book III); N OBLIGATIONS §3 places it under this entry", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), source coverage ledger §2.1 (routes FR OPP-08 outside Book III); N OBLIGATIONS §3 places it under this entry", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), source coverage ledger §2.1 (routes FR OPP-12 outside Book III); N OBLIGATIONS §3 places it under this entry", "Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), entry B3 (= FO B3, the original N cites for COST); the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "01_FORMAL_OBLIGATIONS.md (sha256 2556cc15…3b20; supplied by the Owner after ChatGPT's PR #6 review (Cascade_Remaining_Research_Register_Originals.zip, 2026-12-02); identity by digest; the commission archives that originally carried it were not supplied)", "Later_Book_Obligations.md, 21 November 2026 (sha256 7dc67680…f5bd; supplied by the Owner after ChatGPT's PR #6 review (Cascade_Remaining_Research_Register_Originals.zip, 2026-12-02); identity by digest; the commission archives that originally carried it were not supplied)", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-n-obl-cost.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["N:OBLIGATIONS:COST", "FR:B3", "FO:B3", "FO:OC.2", "LBO:OC-02"]
related = ["R-20261202-fr-counted-direct-path-conditions", "R-20261202-sa-assembly-route-costs"]
+++
# Honest total cost for any efficiency claim (N obligation COST)

**Original row:** N `OBLIGATIONS.md` `COST` · Honest total cost for any efficiency claim (X for each claim).

*Originals:* FO B3; LBO OC-02; FR OPP-07, OPP-08. *Contract.*  the total work counted (validation, grounding, selection, guard, summaries, hypothetical slices, reporting) for any
class advertised as efficient; measurements reported separately and never as bounds. *Status.*  Counters carried by several procedures (tree field `Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`,
implication link examinations `implicationWork_le`, organization validation `wfC_work_le_height`, the split's pieces with
their sealing table `Form.Pres.Open.Split.topInC_snd_le` / `topOutC_snd_le`, the counted request route). Each states
what it leaves uncounted: membership tests, guard searches, table construction and evaluations of the implication route;
the global guard, bottom pieces and summary searches of the split; representation access in validation. Presentation
checks remain uncounted; OPP-07/08 (stages outside the primitive model) remain partly open. An independent critic found
one stated cost bound false (the split's pieces counted kept edges, not licence evaluations); it was replaced by counted
twins; on the critic's family the inside piece is now cheaper than the global top, but on chain families the whole
split route measures about twice the global time (reuse brings it level), so no efficiency claim is made for splits. *Next:* carry the counter through the split's
guard and bottom; count the presentation checks in the primitive cost model; a general proof of the chain-cost formula
(`Examples.Implication.chain_work_formula`, checked for lengths 1–12 only).

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.

CL-05: the stabilization register's B3 is the source of this contract (N's §3 table: B3 → COST, carried). Its detailed conditions for the counted direct path are recorded separately (`R-20261202-fr-counted-direct-path-conditions`).

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-n-obl-cost.md). Historical source scope and residuals are retained.
