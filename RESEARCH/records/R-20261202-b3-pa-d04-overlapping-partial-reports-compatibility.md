+++
id = "R-20261202-b3-pa-d04-overlapping-partial-reports-compatibility"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D04", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption"]
aliases = ["BookIII:PA-D04"]
requires = ["R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Overlapping and partial reports: compatibility semantics (Book III PA-D04)

**Original row:** Book III register `PA-D04` · Overlapping and partial reports: compatibility semantics. **Standing in the source:** partial. **Depends on:** PA-D01.

**Question.** When a source can issue the same report in several situations, different reports in one situation, or no report at all, how does a report constrain the case family under the source's policy, and what extra premises would make report labels a partition?

**Remaining obligation.** (a) State a report by its compatibility relation with cases; admission restricts to the compatible cases; the answer field is the question's values on the survivors. (b) Prove that report labels partition the family exactly when the relation is functional and total on it, and exhibit the failure of each premise. (c) A record whose address resolves to a set of positions rather than one; records as partial functions with 'undefined' kept apart from 'empty'. (d) A recording-error model (which positions may misreport) with its floor. (e) A function from records to what they establish under which missing evidence is representable. (f) Reports whose interpretation depends on the state of the account when they were made. (g) Derive the pairwise exclusion inference under disjointness alone. Show where shared occurrence names require intersecting constraints on common assignments before projecting to histories (`sat_append_of_disjoint`, `Switch.witness_scope` in the III record modules).

**Discriminator.** A source that issues report r in cases 1 and 2 and report r' in cases 2 and 3. Admitting r leaves {1,2}; the 'class of r' is not a block of a partition, and inferring 'not r' from r' is unsound. Next give r and r′ disjoint nonempty supports and leave a third case uncovered. Exclusion for that pair is sound, while the supports fail to cover the family.

**Source IDs (as given).** Whole-condition questions: P3c; Later Book Obligations: OM-01; Formal obligations: OM.1; Foundation Register §4: OM.1; Gen 9 coverage row (repealed): B1-R01; 34-parent reconciliation: E-G3-L, E-G3-fx; Child residual: G3-0121, G3-0227, G3-0463, G3-0584

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## Reviewed A09 evidence and live questions

[A09's review](../../COMMISSIONS/B3-A09/REVIEW.md) supplies a precise finite-carrier connection between weighted reports and compatibility semantics. For arbitrary nonnegative initial, transition and observation weights, the support of the sum-product recursion equals the A06 set filter whose relations assert nonzero weight. This is a general consequence of positive sums and products, not a proof that report labels form a partition. One case may support several reports, and one report may support several cases. A strictly positive likelihood update preserves prior support; the prediction step may change it.

The comparison uses the positive-weight relations supplied by that model. It does not identify them with every independently supplied account of physical possibility. Probability normalization, a coherent statistical law and the dependence assumptions that justify multiplying likelihoods remain additional supply. A zero total weight matches an inconsistent record and cannot serve as a normalized posterior. Continuous densities require a different support account; singletons of probability zero are not thereby excluded cases.

The zero/infinity cost construction and positive-weight support give two routes to relational filtering while preserving different extra information. Missing reports, source policy, shared occurrence assignments, state-dependent meanings and correction remain substantive work. Connect [PA-E07](R-20261202-b3-pa-e07-dependence-among-entries-corroboration.md) and [A10's review](../../COMMISSIONS/B3-A10/REVIEW.md): copying a report can preserve all support information while invalidating a multiplication of likelihoods that assumes independent observation processes.
