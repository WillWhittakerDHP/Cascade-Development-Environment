+++
id = "R-20261202-b3-pa-d04-overlapping-partial-reports-compatibility"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D04"]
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
