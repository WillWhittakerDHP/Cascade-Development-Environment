+++
id = "R-20261202-b3-pa-d06-times-record-locality"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D06", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-D06"]
requires = ["R-20261202-b3-pa-c05-clocks-several-unanchored-dating"]
+++
# The times of a record, and locality (Book III PA-D06)

**Original row:** Book III register `PA-D06` · The times of a record, and locality. **Standing in the source:** partial. **Depends on:** PA-C05.

**Question.** Which times does a record carry (when the thing held, when it was observed, when the entry was admitted), and when is what an account asserted about the past independent of how the history continues?

**Remaining obligation.** (a) A third time beside valid and admission time: the time of observation, with a separation from recording time. (b) Locality for the time-in-condition clause when its window ends at the cut, and for the anchored forms. (c) The inherited partition module and its certificate in a tree where its imports resolve. (d) The exact premise under which a record-time window splits as earlier view followed by window, stated beside the partition results. (e) Records written at attempt time, with question time, attempt cut and valid time kept distinct (two inherited units read only at the head of their accounts).

**Discriminator.** One entry with three different times: it held at t1, was observed at t2, was admitted at t3. Three as-of questions (what was warranted at t2.5 about t1; at t3.5 about t1; at t3.5 about t2) must have three statable answers. A two-time record cannot state the first.

**Source IDs (as given).** Book III open mathematics: O9c, O9f, O9h; Child residual: G3-0403, G48

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Valid time against admission stage is used as a two-index distinction in `AsOf` ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean)); a log determines every earlier answer (`asOf_prefix`) while the present state does not (`AsOf.present_forgets_past_answer`). The historical timed locality theorems (`sat_extend`, `sat_restrict`) were not transferred. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
