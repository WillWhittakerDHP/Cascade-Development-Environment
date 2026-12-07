---
id: rr92-k0-24-off-needed-supply-immaterial
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Form.Joint.JInput.supply_congr
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.slotAdequacy_supply_congr
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.Needed
    build: 1.0.1+lean4.36.0
concepts: [needed supply, meaning supply, contract, agreement on the stratum, procedure response]
relations:
  - depends_on: rr92-k0-20-agreement-on-stratum
    source: "Lean: supply_congr concludes an AgreeOn of the two reading spaces"
  - depends_on: rr92-k0-21-agreement-preserves-possible-forced
    source: "Lean proof of slotAdequacy_supply_congr"
  - relates: 2026-12-02-n-obl-supply
    source: "That record cites question-relative neededness of slot meanings (`needed_supply`, `slotAdequacy_needs_supply`)"
  - relates: 2026-12-01-n-oq-contract-relative-essentiality
    source: "That record and Book I §14.5 ('Some refusals are therefore conservative') state the limit of 'needed'"
---

# Supplies off the needed instances are immaterial: they change neither the reading space on the stratum nor any response

Let two inputs of a joint question differ only in their supplied meanings and contracts, and agree,
at every **needed** instance (one essential at some member of the potential stratum), on the
instantiated meaning and contract. Then their reading spaces agree on the stratum, and they have the
same joint verdict, the same faithfulness and the same adequate verdicts. If moreover they are
equally well formed and agree at every needed instance on whether a contract is supplied for its
slot, the procedure gives outcomes of the same kind (same verdict, culprits, contested answers and
latitude).

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.5 — "**Supplies off the needed instances are immaterial**:
  changing or removing them changes neither the reading space, nor the verdict, nor faithfulness,
  nor adequacy."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: grouping the semantic (`supply_congr`) and procedural
  (`slotAdequacy_supply_congr`) halves, both of which apply the `AgreeOn` results; keeping the
  definition of "needed" here rather than recovering §14.5's full needed-supply standard, which is
  outside the territory.
