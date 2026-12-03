+++
id = "R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry"
kind = "obligation"
status = "open"
targets = ["Book III", "Book II"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-B01", "B3-A07 managing review, 2026-12-02, COMMISSIONS/B3-A07/REVIEW.md; PR #33 head 889866c907bca42fe451dee24dec5665bdd3e8f1, all twelve Lean modules freshly elaborated on exact N-r2; provisional research, not adoption"]
aliases = ["BookIII:PA-B01"]
requires = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents"]
+++
# Organization alternatives inside one inquiry (Book III PA-B01)

**Original row:** Book III register `PA-B01` · Organization alternatives inside one inquiry. **Standing in the source:** open. **Depends on:** PA-A01.

**Question.** How does one inquiry hold several candidate organizations of its subject at once, each with its own parts, interfaces, coordinates and admissible configurations, so that every assignment stays with the organization that licenses it and an absent coordinate is never read as a coordinate with a null value?

**Original remaining obligation (refined by the reviewed evidence below).** Construct the family whose members carry their own organization: a sum over candidate organizations of that organization's admissible cases, with joint admissibility stated on the pair. Prove that restricting it to one organization recovers the single-organization family (so existing single-organization results are regressions, PA-C09). State the difference between 'this organization has no such coordinate' and 'the coordinate is present with a stated value' as a difference of carriers, and show a view that reads the coordinate is undefined, not negative, on the organization without it.

**Discriminator.** Two organizations that agree on every shared coordinate value in two cases, one lacking a coordinate the other has. A representation that pads the missing coordinate with a default value merges or splits answer classes that the organizations keep apart; exhibit the question that tells the two representations apart.

**Source IDs (as given).** Whole-condition questions: T2a, F1, P1c; Later Book Obligations: O2-05; Formal obligations: O2.5, B4; Foundation Register §4: O2.5, B4, SI-5, SI-10, SI-11, SI-22, QP-11.d; Organizational dispositions: O2.5; Organizational open docket: 2; Gen 9 intake: G; Foundation Register §7: FIT-II-HIER

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## A07/A08 evidence and current remaining question

[A07's review](../../COMMISSIONS/B3-A07/REVIEW.md) retains `Pres`, a dependent carrier with candidate attribution, organizations, organization-specific coordinates and value types, and cases formed as organization/configuration pairs. It makes substantive progress on the carrier requested above. Its optional-coordinate encoding results are proved for the narrower `UPres C V`: one common coordinate universe and one value type, retaining the organization tag and an exact domain law. They do not yet give the corresponding general encoding theorem for arbitrary heterogeneous value families or a semantic comparison of physical organizations.

The original padding discriminator must distinguish an ordinary default from a separate absence tag. Faithful tagged padding is possible. If the coordinate's value type itself contains a no-reading value, outer `none` means absent coordinate while `some none` means a present coordinate with no reading. Flattening those tags loses information. [A08's `Sections` review](../../COMMISSIONS/B3-A08/REVIEW.md) makes the same correction: its loss example refutes the flattened representation, not padding as such. Retaining organizations and domain laws matters as well as the stored values.

**Still live.** Develop organization-restriction and meaning-preserving comparison for the full dependent carrier, including admissibility, wires, placement, changing membership and coordinate meanings; identify exactly which earlier results transfer. An undefined ordinary coordinate view can coexist with a total diagnostic question recording absence. [PA-A03](R-20261202-b3-pa-a03-unsupplied-meaning-inapplicability-emptiness.md) keeps that distinction explicit, while [PA-B02](R-20261202-b3-pa-b02-comparing-presentations-subject.md) provides a now-proved generic transport criterion. The record remains open; neither a primitive dependent representation nor its book placement has been adopted.
