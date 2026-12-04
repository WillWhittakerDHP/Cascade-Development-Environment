# Second Assembly recovery evidence

The two Lean modules were checked independently on the adopted Cascade 1.0.0 build. They are pilot proofs, outside the adopted library. The corresponding module-check JSON identifies the input digest, job, build and axiom audit. In an environment with that build available, each source can be checked with `lake env lean <filename>`.

`archives.json` identifies historical inputs and return manifests. `source-comparison.json` compares selected entire source files with the adopted release. An absent stage means the path was absent from the comparison tree. A different path may contain predecessor mathematics. `adopted-declarations.json` records four compiled declaration inspections. `foundation.json` is the observed live pointer. The package contains no case-bank records.
