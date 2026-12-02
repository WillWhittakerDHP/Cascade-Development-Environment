+++
id = "R-20261201-readout-coupling"
kind = "idea"
status = "open"
targets = ["Book IV"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/D/G9R-D-14-readout-versus-conserving-junction.md", "Gen 9 archive Cascade_Gen9_Launch_Package.zip (sha256 6e7ccbab6662cd56…), scientific strategy v5 §7 and revision record; launch CURRENT, queued work item 2; launch Operating Rules G5", "Gen 9 folder (read-only source on the Owner's Mac), sources/book_experiments/BookIV/SOURCE_AND_REUSE_MAP.md, §1.2 row 'Operating points' and §1.3 row on response boundaries (modules listed as not read)", "Gen 9 folder (read-only source on the Owner's Mac), sources/migration/ASI_Sourcebook_V3Migration.md, entries on the sixth to eighth mathematical-development returns (feedback-coupled solver; common realization principle)", "Gen 9 coverage follow-up branch research/gen9-coverage, RESEARCH/gen9-coverage/lean/Gen9Coverage/Quantities.lean, `readout_exact_iff`, `recorded_instance`", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-readout-coupling.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
related = ["R-20261202-per-state-readings"]
+++
# Readout coupling and conserving junctions

Test when a reader with zero flow and a specified writer can be treated as sharing only a value. Compare a coupled reader that changes the operating point. State the hypotheses of the relation and conservation law before claiming equivalence.

Established in Lean over an ordered field: for a writer node with source conductance to a reference and a sink, joined by a conductance g to a reader node with sink G2, the conserving solution agrees with the readout value at the writer iff g·G2 = 0 — the reader path carries nothing. The recorded values 75/19 and 15/19 against readout values 5 and 1 are an instance. Attribution and scope from the launch archive: the counterexample is the Steward's, but the queued investigation is Governor launch text and was the one named scientific lead at launch. It fixes a method ("identify actual uses of the supplied connector, their claimed physical interpretation, and whether that interpretation requires the omitted interaction"), four admissible outcomes ("correction, an additional justified premise, a conserving construction, or an explicit scope restriction") and a non-presumption ("not a setup gate or a presumption that the thermal corpus is wrong"). Unconsulted inherited mathematics: the Book IV outline proposed its junction/port bridge without reading the companion's own operating-point bridge module or the inherited feedback solver, in which the reader does load the writer (affine family, existence and uniqueness proved, standing qualified experimental). Next test: the readout question on that feedback family; and the inherited duration results that use the passive connector are conditional on the non-loading premise.

Historical origin as reported in the recovery · G9R-D-14 (Steward).

Provisional research proof: [Quantities.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/lean/Gen9Coverage/Quantities.lean).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-readout-coupling.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.
