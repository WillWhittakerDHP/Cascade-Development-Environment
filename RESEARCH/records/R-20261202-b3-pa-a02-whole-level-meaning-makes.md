+++
id = "R-20261202-b3-pa-a02-whole-level-meaning-makes"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-A02"]
aliases = ["BookIII:PA-A02"]
requires = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry", "R-20261202-b3-pa-b05-reach-between-whole-parts"]
+++
# Whole-level meaning: what makes the claim true under each organization (Book III PA-A02)

**Original row:** Book III register `PA-A02` · Whole-level meaning: what makes the claim true under each organization. **Standing in the source:** open. **Depends on:** PA-A01, PA-B01, PA-B05.

**Question.** What has to be supplied for a whole-level condition word to have a truth value on an admissible configuration or history of a given organization, and which of the rival readings (some participant, every specified participant, a designated participant in a given mode, a quantity at a boundary inside a supplied band, a separately supplied whole coordinate) is in force?

**Remaining obligation.** A supply format in which each admissible organization carries its own interpretation of the whole-level word, with the rival readings stated as distinct questions on the same cases. For each pair of readings, either a proof that they agree on a stated class of organizations or a pair of admissible cases on which they disagree. State which readings need a law (aggregation, designation) beyond the organization, and who supplies it. Normative significance of a supplied type or criterion stays outside this row (PA-G05).

**Discriminator.** One admissible case on which 'some participant active' holds and 'every specified participant active' fails; one on which a boundary quantity is in band while no designated participant is in its mode. If no such pair exists on the supplied organizations, the readings are not rivals there.

**Source IDs (as given).** Whole-condition questions: OQ, Q1, F3; Later Book Obligations: OM-04; Formal obligations: OM.4; Foundation Register §4: OM.4, QP-7, FORM-16; Foundation Register §8: OPP-09; Attachment review: Q1

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

**B3-A01 first return (2026-12-02, on locked N-r2; provisional).** For the pair of readings "readout of the organization's coordinates" versus "a separately supplied whole coordinate": the two give the same verdict for every channel and every pair of states exactly when the supplied coordinate supervenes on the organization's situations over the admissible family (`resolves_iff_complete_distinguishes`, `graph_of_resolves`, `resolves_channel_iff` in `COMMISSIONS/B3-A01/state/StateObservation.lean`). Witness of disagreement at a declared grain: the thermostat's dead band (`present_not_resolves`). The witness is grain-relative: counting the relay makes the coordinate a readout (`relay_grain_resolves`).
