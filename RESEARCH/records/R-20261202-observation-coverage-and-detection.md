+++
id = "R-20261202-observation-coverage-and-detection"
kind = "opportunity"
status = "open"
targets = ["Book I", "Book III"]
sources = ["Gen 9 folder (read-only source on the Owner's Mac), sources/planning/Post_ASI_Pre_Gen9_Plan.md, discussion record, section 'Observation needs its own bridge to physical condition'", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md, §3 (results of looking; 'expected, not found'), §11 item C2 (Firm) and C6", "Gen 9 coverage follow-up branch research/gen9-coverage, RESEARCH/gen9-coverage/lean/Gen9Coverage/ObservationCoverage.lean, `absent_underdetermined`, `uncovered_underdetermined`, `below_limit_determined`, `everywhere_zero_determined_iff`", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261202-observation-coverage-and-detection.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
related = ["R-20261201-n-obl-obs", "R-20261201-visibility-legibility", "R-20261201-minimal-resolving-observations"]
+++
# A negative observation with coverage and a detection limit

The planning discussion separates "No water was visible at the observed discharge during this interval" from "The pump transferred exactly zero water everywhere during this interval", and asks that an observation carry location, coverage, duration and detection limits and be associated "with the physical histories compatible with it". The consumer baseline adds, from Will's practice, that a negative "is only as strong as the detectability of what it rules out" and that an expectation "must never be recorded as found by default".

Established (Lean, over N's answer field; standard axioms; outside N because N has no quantities). For histories assigning a quantity to points and the observation "nothing detected on the covered points at limit θ": more coverage or a finer limit never adds a possible answer; "zero everywhere" stays open whenever something positive lies below the limit, whatever the coverage; an uncovered point is left entirely open; a bound no finer than the limit on a covered part is settled; with exact detection, "zero everywhere" is settled exactly when every point is covered.

Version N already has the non-quantitative half: absence of a record is not a negative, and a completeness claim closes it (`Cascade.Supply.absence_not_negative`, `Cascade.Supply.completeness_closes`). What N lacks is an observation whose outcome set includes the results that restrict nothing (not attempted, blocked, indecisive, capture failed) as distinct records, and a per-search detectability premise that reaches the scope report.

Open. (1) Duration: the Lean treats instants and places alike as points; an observation interval with a response delay needs Book III time. (2) Where a detection limit lives: as supply attached to the observation type, or as part of the question's grain. First test: one search read under the four readings of "expected, not found" (concealed, elsewhere, nonexistent, the expectation was wrong) — show which further observation separates each pair.

Provisional research proof: [ObservationCoverage.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/lean/Gen9Coverage/ObservationCoverage.lean).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261202-observation-coverage-and-detection.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.
