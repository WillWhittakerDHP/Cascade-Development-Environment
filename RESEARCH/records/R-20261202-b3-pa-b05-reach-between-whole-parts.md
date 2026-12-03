+++
id = "R-20261202-b3-pa-b05-reach-between-whole-parts"
kind = "obligation"
status = "open"
targets = ["Book III", "Book II"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-B05", "B3-A11 return, branch research/b3-a11-investigation from issued base 11eba4180c9d2d1c4231b75cdbf6bac83b917c4e, COMMISSIONS/B3-A11/synthesis (Lean elaborated on locked N-r2; provisional research, not adoption)"]
aliases = ["BookIII:PA-B05"]
requires = ["R-20261202-b3-pa-a02-whole-level-meaning-makes", "R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry"]
+++
# Reach between a whole and its parts: some, all, designated, remainder (Book III PA-B05)

**Original row:** Book III register `PA-B05` · Reach between a whole and its parts: some, all, designated, remainder. **Standing in the source:** partial. **Depends on:** PA-B01, PA-A02.

**Question.** When does a claim about a whole reach its parts and a claim about parts reach the whole: existentially (some part), universally (every part, including what has not been named), through a designated part, or through a quantity at the boundary; and what does an open remainder do to each?

**Remaining obligation.** (a) A joint claim form whose quantifier ranges over a holder's portions, with semantics on completions. (b) Feature transport when a supporting portion is itself split: coarse co-membership, one witness within an interpretation, and identity-preserving co-location are three statements to separate with countermodels. (c) The temporal versions: support at a time, and a whole-level condition over an interval when the supporting part changes. (d) Aggregate-minus-disclosed-others with a cover premise as a statement about a whole and its parts. (e) Participation, non-participation and non-denotation kept distinct inside one interpretation.

**Discriminator.** An open whole with one named part whose value is known negative. 'Some part is positive' stays open (the remainder); 'every part is negative' stays open; closing the interior settles both. Then split the named part: the answers to the two old-grain questions must not change, and a new 'same portion' question must be open.

**Source IDs (as given).** Attachment review: B, C, D, RIVAL, SPLIT, Q2, C-i, C-ii; Organizational open docket: 5; Organizational dispositions: OM-8, O2.2, O2.3; Later Book Obligations: O2-02, O2-03; Formal obligations: O2.2, O2.3; Foundation Register §4: O2.2, O2.3, QP-3, QP-11.b; Foundation Register §7: FIT-II-REL; Child residual: G39; Whole-condition questions: B2a

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A11 return

The [A11 synthesis](../../COMMISSIONS/B3-A11/synthesis/README.md) proves a part-substitution theorem for reach: between endpoints outside a part's interior, the whole's walks are walks of the context and of the part's own port traversals (`Passage.plug`), so parts with equal port behaviour are interchangeable in every context (`plug_congr`, iterated in `plug_two`). Reach between whole and parts is thereby computed from organization plus part port behaviour; the drain example derives a whole criterion this way (`Whole.isolates_iff`).
