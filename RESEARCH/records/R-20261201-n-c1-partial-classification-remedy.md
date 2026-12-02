+++
id = "R-20261201-n-c1-partial-classification-remedy"
kind = "obligation"
status = "deferred"
targets = ["Book II", "Book III"]
sources = ["N closeout FINDINGS_FOR_ADJUDICATION.md C1, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04"]
aliases = ["N-closeout:C1"]
related = ["R-20261202-n-live-p1-dprime-decided-membership-classification", "R-20261202-n-obl-cell-scope"]
disposition = "Awaiting the Owner's adjudication in the separate N repair; locked N is unchanged and this register does not authorize a repair."
+++
# Book II §3.3 remedy is not faithful for several bearers

`BOOK/BookII.md` lines 284–289 say a partially decided record is supplied faithfully by moving a bearer's open classes into their own perspective. With overlapping, unequal open sets (bearer 20 open on {C1,C2}; 21 in C1, open on C2) this yields a determined `no` marked `listed` for 21 in C2. One perspective per class gives `unclassifiedAlong`. Confirmed by a compiled critic probe with a liveness control. Proposed wording (not applied) is in the finding. Formal mathematics unaffected; canonical prose overclaims.

**Downstream consequence (CL-04 adversarial demonstration):** deferral is right for locked N, but the defect is not confined to Book II. Any later work that supplies partially decided records (Book III records/observation) must not cite the §3.3 sentence as a faithful remedy; use one perspective per class (or the interval of suppliers) until the Owner adjudicates C1.
