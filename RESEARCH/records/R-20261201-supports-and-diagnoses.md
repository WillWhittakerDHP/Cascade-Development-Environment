+++
id = "R-20261201-supports-and-diagnoses"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/A/G9R-A-17-diagnosis-hitting-sets-and-files.md", "Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/D/G9R-D-20-atms-labels-are-consistent-supports.md", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/Post_ASI_Pre_Gen9_Plan.md, discussion record, sections 'Time must describe the operation actually observed' and 'This makes diagnosis useful without requiring a diagnosis engine to do everything'", "Gen 9 coverage follow-up branch research/gen9-coverage, RESEARCH/gen9-coverage/lean/Gen9Coverage/TestContract.lean, `all_hold_determined_false`, `single_underdetermined`, `conflict_minimal_iff`, `culprit_of_others_established`, `result_does_not_prove_prerequisites`", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-supports-and-diagnoses.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
+++
# Minimal repairs, conflicts and complete sets of supports

The recovery relates ATMS label membership to N supports on an inhabited family. Test the finite-catalogue duality between minimal deletions that restore a possibility and minimal hitting sets of its supports. Establish the conjunction rule and identify where existence of witnesses matters.

The planning discussion Will brought in states the inspection form of this: a prescribed test is a contract of prerequisites, action, observation interval and expected result; "Performing the action does not prove its prerequisites, and an unobserved expected result does not automatically identify the failed member"; an absent result "initially identifies a conflict among assumptions, not a uniquely failed pump". Checked in Lean over N's field: with the action performed and the result absent, "every prerequisite holds" is settled negatively; a single prerequisite stays open whenever the family has it both ways; the prerequisites are a minimal conflict exactly when each can fail alone; the test identifies one prerequisite once all the others are established; and seeing the result leaves the prerequisites open when the result can arise without them. The source also notes that the classical diagnosis literature assumes static measurements, which an inspection over time does not supply.

Historical origin as reported in the recovery · G9R-A-17 (Steward), G9R-D-20 (Steward).

Provisional research proof: [TestContract.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/lean/Gen9Coverage/TestContract.lean).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-supports-and-diagnoses.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.
