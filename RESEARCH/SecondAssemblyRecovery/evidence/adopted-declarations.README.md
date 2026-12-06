# Note on `adopted-declarations.json` (added 6 December 2026)

The four declaration inspections in `adopted-declarations.json` were produced by `inspect_definition` before PR #232 repaired it. At that time the tool read no theorem proof terms or opaque values. Their `value_refs: []` entries are an artifact of that defect, **not evidence that the proofs use nothing**. Their `type_refs`, statements, axiom lists and source ranges are unaffected.

The JSON file is left unchanged as the recorded evidence. For the defect, its scope and the repair, see research record `2026-12-06-trace-dependencies-omitted-every-proof-level-and-opaque` (CascadeResearch) and [PR #232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/232). For current references, use `trace_dependencies` on the adopted build.
