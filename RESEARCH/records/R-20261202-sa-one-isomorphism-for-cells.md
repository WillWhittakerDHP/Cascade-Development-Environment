+++
id = "R-20261202-sa-one-isomorphism-for-cells"
kind = "idea"
status = "resolved"
targets = ["Book II"]
sources = ["Second Assembly return 2026-11-30 (archive sha256 aca8a772…f235), DETACHED/OPEN_MATHEMATICS.md (efd01faa…cbf4), docket item 13", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Organization.CellGen.Spec.listedIso`, `Organization.CellGen.Spec.listedIso_model`"]
aliases = ["SecondAssembly:docket-13"]
related = ["R-20261202-n-obl-org-carrier"]
disposition = "Provided natively in Version N (Organization.CellIso)."
+++
# One isomorphism for cells over listed bearers

Docket 13 asked for a single higraph isomorphism between the generated organization and the restricted general
construction, through `toSource`. Version N's `Organization.CellGen.Spec.listedIso` is that isomorphism for well-tagged
specifications. Its models correspond along it (`listedIso_model`), and without `WellTagged` there is no isomorphism at
all (`Organization.CellGen.UntaggedClass.no_iso`).
