+++
id = "R-20261202-sa-polynomial-classes-beyond-polarity"
kind = "idea"
status = "resolved"
targets = ["Book I"]
sources = ["Second Assembly return 2026-11-30 (archive sha256 aca8a772…f235), DETACHED/OPEN_MATHEMATICS.md (efd01faa…cbf4), docket item 3", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Cascade.Language.Implication`, `Cascade.Language.Horn`, `Cascade.Language.Boundary.crossing_no_decider`"]
aliases = ["SecondAssembly:docket-3"]
related = ["R-20261202-n-live-e3-beyond-implication-constraints"]
disposition = "Carried out natively in Version N; residual is live E3."
+++
# Polynomial classes beyond polarity

Docket 3 asked for constraints compatible with the question's polarity, or Horn-like constraints, and a
counterexample when constraints correlate open tuples. Version N carries this out. Interval supply under implication
constraints is decided at constructed extremes (`Cascade.Language.Implication`, `ImplicationTable`), Horn possibility is
treated (`Cascade.Language.Horn`), and mixed-polarity correlations have no decider at the extremes
(`Cascade.Language.Boundary.crossing_no_decider`). Its residual is live E3: orientation on tuples, multi-premise Horn
possibility, dual-Horn clauses, and a general proof of the chain-cost formula. Live E4 (polarity-oriented ends of an
interval of suppliers) is a different question.
