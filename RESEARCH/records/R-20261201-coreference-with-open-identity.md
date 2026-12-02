+++
id = "R-20261201-coreference-with-open-identity"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/A/G9R-A-05-same-bearer-identity-open.md", "B3-A03 commission, COMMISSIONS/B3-A03/README.md, 2026-12-02", "B3-A03 Phase A return, COMMISSIONS/B3-A03/identity on branch research/b3-a03-work (provisional, on N-r2; PR against research/b3-a03-candidate-identity)"]
related = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-bearer-degrees-of-freedom"]
+++
# Warranting co-reference while leaving the bearer open

Individual candidate sets can agree while joint reference differs. Compare a diagonal family and its product completion. Establish what a rectangular joint family must fix if equality of the two coordinates holds everywhere.

Historical origin as reported in the recovery · G9R-A-05 (Steward).

**Prospective use in B3-A03.** [Candidate identification](../../COMMISSIONS/B3-A03/README.md) asks how several claims can concern the same proposed subject while its identification and existence remain open. The diagonal/product distinction offers a possible discriminator between individually identical candidate sets and different joint identifications. Investigate its extension to co-designation of absent candidates, and what changes when sourced identity support is withdrawn or corrected. This is a proposed use, not a discharge of the historical question or a proved translation from reference to designation.

**Evidence from B3-A03 (provisional).** [Return](../../COMMISSIONS/B3-A03/identity/README.md).

- **Native co-reference.** In N-r2 it requires existence (`IdentityHybrid.coref_forces_existence`), so co-designation of absent candidates needs another carrier. A sourced identity flag on an anchor, coupled to native co-reference for present subjects, is one such carrier.
- **Open identity versus open values.** An accepted identification alone determines "same subject?" while leaving existence open (`Identity.identity_without_existence`). It also leaves untouched any field that ignores the second handle.
- **Transitivity.** With per-pair couplings for three handles, native co-reference enforces transitivity only for present subjects. Absent ones admit an intransitive identification unless triangle couplings are supplied (`IdentityCritic.intransitive_absent_admitted`, `transitive_when_present`).

The diagonal/product discriminator itself was not separately tested.
