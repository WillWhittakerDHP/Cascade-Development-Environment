+++
id = "R-20261202-n-obl-reuse"
kind = "obligation"
status = "open"
targets = ["Book I", "execution"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry REUSE", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), source coverage ledger §2.1 (routes FR OPP-05 outside Book III); N OBLIGATIONS §3 places it under this entry", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), source coverage ledger §2.1 (routes FR OPP-14 outside Book III); N OBLIGATIONS §3 places it under this entry"]
aliases = ["N:OBLIGATIONS:REUSE"]
+++
# When stored results may be reused (N obligation REUSE)

**Original row:** N `OBLIGATIONS.md` `REUSE` · When stored results may be reused (F where reuse is offered).

*Originals:* FR OPP-05 (amortized multi-query reuse), OPP-06 (self-checking summary horizon), OPP-14 (local check
outcomes for whole-answer reuse). *Status.*  OPP-06 **provided** (`Cascade.Standin.Summary.summarizeH`, `summarizeH_read_outside`, `summarizeH_read_ask`). Correctness of
reuse proved in several families with the guard re-run: `Form.reuse_of_summary`, `ask_glue_reuse`,
`Split.askWith_stored`, `askWith_reuse_top`, `Tree.refreshFeasible_eq`; unsafe reuse refuted (`Reuse.guard_rechecked`,
`stale_bottom`, `stale_top`, `Stale.stale_on_path`). *Residual:* OPP-05 amortization is measured only; OPP-14 (express
the glue's presentation checks through the pieces' own checks) open.

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.
