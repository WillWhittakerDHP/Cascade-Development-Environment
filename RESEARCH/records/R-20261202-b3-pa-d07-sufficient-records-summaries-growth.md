+++
id = "R-20261202-b3-pa-d07-sufficient-records-summaries-growth"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["B3-A06 return, COMMISSIONS/B3-A06/observability/README.md and Filter.lean, Linear.lean (branch research/b3-a06-observability-claude, checked against N-r2)", "Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D07"]
aliases = ["BookIII:PA-D07"]
requires = ["R-20261202-b3-pa-c03-temporal-scope-instant-side", "R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Sufficient records and summaries; growth (Book III PA-D07)

**Original row:** Book III register `PA-D07` · Sufficient records and summaries; growth. **Standing in the source:** partial. **Depends on:** PA-D01, PA-C03.

**Question.** What is the coarsest record that answers a stated class of questions (durations of a quantity; joint durations; answers after any finite sequence of changes), and how does what must be kept grow with the number of coordinates and the question?

**Remaining obligation.** (a) The statement that the timed value profile off stamps is the coarsest record sufficient for all duration questions about a quantity, in the sense of Book I's agreement classes: expected, not written. (b) Anything beyond independent two-valued channels; a lower bound for deciding the field of an unordered same-instant record. (c) The coarsest record that answers after every finite sequence of changes. (d) The minimal change-point list of a step function as the minimal record of a piecewise-constant reading. (e) A law coupling consecutive times puts every time in one component of the constraint structure: consequence for locality of evaluation. (f) One unexamined claim of the first draft's strength table.

**Discriminator.** Two histories with equal whole-span durations in every condition and different values on a sub-window. A summary that keeps only whole-span totals agrees on them; the sub-window question separates them. The coarsest sufficient record must distinguish them.

**Source IDs (as given).** Book III open mathematics: O6, O7; Gen 9 queue: 37; Gen 9 intake: D; Book III crosswalk: Q37a, Q37b, Q37c, Q37d; 34-parent reconciliation: D22; Child residual: G57, DEF-II.7-II.9-components

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

**B3-A06 evidence (provisional, Lean-checked on N-r2; bears on (c)).** With a step relation whose uncertainty is per-step, the family of possible states is a sufficient record after every finite sequence of steps and readings (`B3A06.Filter.consistent_eq_filt`). With one budget shared across steps it *can* fail: two genuine posteriors with the same possible positions predict different possible positions (`energy_record_insufficient`); carrying the residual budget restores exactness (`augmented_record_exact`). It need not fail: with a quadratic cost-to-arrive of known Hessian (Bertsekas–Rhodes's energy case) the set determines its residual (`B3A06.Critic.sublevel_determines`). A coarser view predicts by itself iff it is lumpable for the step (`post_image_update_iff`). Lumpability plus N-r2 recognition (`image_update_iff`) suffices for an exact one-step view filter (`view_filter_of`), but neither is necessary (`B3A06.Critic.exA_*`, `exB_*`); the exact criterion is lumpability of each observation-conditioned step (`view_filter_iff`). For linear histories, once one more reading removes nothing no longer record helps (`B3A06.Linear.unob_stable`). **Proposed obligation:** a claim that a retained family answers after further change must state its step relation and carrier and establish the recursion for it, and either carry the residual constraint or show it recoverable from the retained set. Not a discharge of (a)–(f).
