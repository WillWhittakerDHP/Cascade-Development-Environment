# Routes to `Cascade.semanticAnswer` that do not pass through `Cascade.Reference.run_sound` (COMPARE, focused)

CE-22 / architect-2, 2026-12-15.

## 1. Provenance
- build 1.0.1+lean4.36.0; reference index build_id 1.0.1+lean4.36.0-1657eb89fad5eb75, generated 2026-12-07T20:33:22Z
- source archive sha256 aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2; native manifest sha256 385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6
- LEAN/Cascade/Answer/Polar.lean sha256 9f7423d97c8841b389ba339937079408a6cae6301626fb12bd2760e8d490a924
- memory head: not read (no memory calls made beyond the `research` blocks attached to inspect_definition).

## 2. Declarations
| name | kind | module | lines | role |
|---|---|---|---|---|
| Cascade.Reference.run_sound | thm | Cascade.Pipeline | 628-648 | reference soundness (any budget, no hypotheses) |
| Inquiry.closureCore_sound | thm | Inquiry.Closure | 577-755 | core of closure soundness; the only place closure touches the reference bridge |
| Inquiry.closureRun_sound | thm | Inquiry.Closure | 787-797 | closure procedure, sound |
| Inquiry.closureRun_complete | thm | Inquiry.Closure | 835-844 | closure procedure, equality at budget none |
| Cascade.semanticAnswer_of_exact | thm | Cascade.Exact | 83-96 | semanticAnswer from an answer-exact world list |
| Cascade.semanticAnswer_listedEval | thm | Cascade.Exact | 98-102 | determined-verdict iff with Listed.eval |
| Organization.Supplier.run_eq_semanticAnswer_generic | thm | Organization.Supplier | 305-315 | reference *procedure*, re-proved via the generic supplied evaluator |
| Cascade.Answer.oneDescription_agree / unaryQuantifier_agree / qualified_agree | thm | Cascade.Answer.Polar | ~186-199 / ~335-356 / ~465-492 | closed-form route agreements |
| Cascade.Answer.mentioned_agree | thm | Cascade.Answer.Polar | ~524-536 | mention-view route; USES run_sound |
| Cascade.Answer.reference_agree | thm | Cascade.Answer.Polar | ~689-691 | reference route; USES run_sound |
| Cascade.Answer.preparedClosureRun_sound | thm | Cascade.Answer.Request | 149-160 | request layer over closureRun_sound |
| Cascade.Correspondence.Incomplete.semanticAnswer_eq_ofField | thm | Cascade.Correspondence.Incomplete | 72-77 | definitional repackaging of semanticAnswer |

## 3. Edges
```json
{
 "extracted": [
  {"id":"E1","from":"Inquiry.closureRun_sound","to":"Inquiry.closureCore_sound","kind":"proof","call":"inspect_definition(Inquiry.closureRun_sound)"},
  {"id":"E2","from":"Inquiry.closureCore_sound","to":"Cascade.Input.ground2_iff_semantic","kind":"proof","call":"inspect_definition(Inquiry.closureCore_sound)"},
  {"id":"E3","from":"Inquiry.closureCore_sound","to":"Cascade.Reference.possOf_has","kind":"proof","call":"inspect_definition(Inquiry.closureCore_sound)"},
  {"id":"E4","from":"Inquiry.closureCore_sound","to":"Cascade.Frontier.Problem.run_spec","kind":"proof","call":"inspect_definition(Inquiry.closureCore_sound)"},
  {"id":"E5","from":"Inquiry.closureRun_sound","to":"Cascade.Frontier.Problem.run_output","kind":"proof","call":"trace_dependencies(Inquiry.closureRun_sound, uses, transitive) distance 3"},
  {"id":"E6","from":"Inquiry.closureRun_sound","to":"Cascade.compile_correct","kind":"proof","call":"trace_dependencies(Inquiry.closureRun_sound, uses, transitive) distance 4"},
  {"id":"E7","from":"Inquiry.closureRun_complete","to":"Inquiry.closureRun_sound","kind":"proof","call":"inspect_definition(Inquiry.closureRun_complete)"},
  {"id":"E8","from":"Inquiry.closureRun_complete","to":"Inquiry.closureCore_none_verdict","kind":"proof","call":"inspect_definition(Inquiry.closureRun_complete)"},
  {"id":"E9","from":"Cascade.Answer.preparedClosureRun_sound","to":"Inquiry.closureRun_sound","kind":"proof","call":"inspect_definition(Cascade.Answer.preparedClosureRun_sound)"},
  {"id":"E10","from":"Cascade.Answer.preparedClosureRun_sound","to":"Prep.prepare_fidelity","kind":"proof","call":"inspect_definition(Cascade.Answer.preparedClosureRun_sound)"},
  {"id":"E11","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Organization.Supplier.run_eq","kind":"proof","call":"inspect_definition(Organization.Supplier.run_eq_semanticAnswer_generic)"},
  {"id":"E12","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Organization.Atoms.semanticAnswer_eq","kind":"proof","call":"inspect_definition(...run_eq_semanticAnswer_generic)"},
  {"id":"E13","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Supplied.run_eq_semanticAnswerA","kind":"proof","call":"inspect_definition(...run_eq_semanticAnswer_generic)"},
  {"id":"E14","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Supplied.ground2_iff_semantic","kind":"proof","call":"trace_dependencies(...run_eq_semanticAnswer_generic, uses, transitive) distance 5 via Cascade.Supplied.runPolar_ordering"},
  {"id":"E15","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Supplied.compile_correct","kind":"proof","call":"same, distance 7"},
  {"id":"E16","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Reference.possOf_has","kind":"proof","call":"same, distance 5 via Cascade.Supplied.runPolar_ordering"},
  {"id":"E17","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Frontier.Problem.run_output","kind":"proof","call":"same, distance 6"},
  {"id":"E18","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Reference.run","kind":"statement","call":"inspect_definition type_refs"},
  {"id":"E19","from":"Cascade.semanticAnswer_of_exact","to":"Cascade.possible_iff_of_exact","kind":"proof","call":"inspect_definition(Cascade.semanticAnswer_of_exact)"},
  {"id":"E20","from":"Cascade.semanticAnswer_listedEval","to":"Cascade.semanticAnswer_of_exact","kind":"proof","call":"inspect_definition(Cascade.semanticAnswer_listedEval)"},
  {"id":"E21","from":"Cascade.Answer.unaryQuantifier_agree","to":"Cascade.Answer.unaryQuantifierPoss_eq","kind":"proof","call":"source_read Polar.lean 200-420"},
  {"id":"E22","from":"Cascade.Answer.unaryQuantifierPoss_eq","to":"Cascade.DescriptionCount.possibleCount_interval","kind":"proof","call":"source_read Polar.lean 200-420"},
  {"id":"E23","from":"Cascade.Answer.qualified_agree","to":"Cascade.Answer.unaryQuantifierPoss_eq","kind":"proof","call":"source_read Polar.lean 470-700"},
  {"id":"E24","from":"Cascade.Answer.oneDescription_agree","to":"Cascade.Answer.semanticAnswer_oneDescription","kind":"proof","call":"source_read Polar.lean 1-200"},
  {"id":"E25","from":"Cascade.Answer.mentioned_agree","to":"Cascade.Reference.run_sound","kind":"proof","call":"source_read Polar.lean 470-700"},
  {"id":"E26","from":"Cascade.Answer.reference_agree","to":"Cascade.Reference.run_sound","kind":"proof","call":"source_read Polar.lean 470-700"},
  {"id":"E27","from":"Cascade.Answer.closure_agree","to":"Inquiry.closureRunW_sound","kind":"proof","call":"source_read Polar.lean 470-700"},
  {"id":"E28","from":"Cascade.Correspondence.Incomplete.semanticAnswer_eq_ofField","to":"Cascade.semanticAnswer","kind":"statement","call":"inspect_definition(...semanticAnswer_eq_ofField)"}
 ],
 "interpreted": [
  {"id":"I1","from":"Inquiry.closureRun_sound","to":"Cascade.Reference.run_sound","relation":"shares-argument","evidence":"argued","argument":"P1","rests_on":["E2","E3","E5","E6"]},
  {"id":"I2","from":"Organization.Supplier.run_eq_semanticAnswer_generic","to":"Cascade.Reference.run_sound","relation":"shares-argument","evidence":"argued","argument":"P2","rests_on":["E11","E13","E14","E15","E16"]},
  {"id":"I3","from":"Cascade.semanticAnswer_of_exact","to":"Cascade.Reference.run_sound","relation":"separated-by","evidence":"computed","argument":"P3","rests_on":["E19"]},
  {"id":"I4","from":"Cascade.Answer.qualified_agree","to":"Cascade.Answer.unaryQuantifier_agree","relation":"shares-argument","evidence":"argued","argument":"P4","rests_on":["E21","E23"]},
  {"id":"I5","from":"Cascade.Answer.preparedClosureRun_sound","to":"Inquiry.closureRun_sound","relation":"specializes","evidence":"argued","argument":"P5","rests_on":["E9","E10"]},
  {"id":"I6","from":"Cascade.Answer.reference_agree","to":"Cascade.Answer.closure_agree","relation":"common-generalization","evidence":"argued","argument":"P6","rests_on":["E25","E26","E27"]}
 ]
}
```

## 4. Reproduce
All calls with commission CE-22, participant architect-2, build 1.0.1:
- `trace_dependencies(name=X, direction="uses", transitive=true)` for X in the ten candidates; grep the result for `Cascade.Reference.run_sound`, `Cascade.Input.ground2_iff_semantic`, `Cascade.compile_correct`, `Cascade.Frontier.Problem.run_output`, `Cascade.Reference.possOf_has`.
- `inspect_definition` for Inquiry.closureRun_sound, Inquiry.closureCore_sound, Inquiry.closureRun_complete, Organization.Supplier.run_eq_semanticAnswer_generic, Cascade.Answer.preparedClosureRun_sound, Cascade.semanticAnswer_of_exact, Cascade.semanticAnswer_listedEval, Cascade.Correspondence.Incomplete.semanticAnswer_eq_ofField, Cascade.Reference.run_sound.
- `source_read(path="LEAN/Cascade/Answer/Polar.lean", start_line, end_line)` windows 1-200, 200-420, 470-700, 745-830.

## 5. Interpretation
P1 (argued, from read proof). closureCore_sound reuses exactly two reference pieces: the semantic bridge `Input.ground2_iff_semantic` (instantiated at `I.allVars2 q`, with `hc : acyclicCheck`) and the frontier lemma `Reference.possOf_has` (plus `Frontier.Problem.run_spec`), applied to its own block problems. The first inference that does not transfer: after the bridge, the reference runs ONE frontier search on the full ground problem `problemWith2`; the closure rewrites the ground problem by `reduce_iff` (certified fixing σ, monotonicity certificate `monoOK`), then splits it by `sol_split` along a separating predicate P, and searches two blocks (`solveBlock`) with differing variable lists reconciled by `sol_lists_iff`/`gdom_ne_nil_*`. So the closure is a different procedure over the same ground semantics.
P2 (argued). Supplier proves equality for the same procedure `Reference.run` by a different route: `run_eq` rewrites `Reference.run I` into `Supplied.run I.toA decider.wholes`, `Atoms.semanticAnswer_eq` rewrites semanticAnswer into `semanticAnswerA`, then the generic `Supplied.run_eq_semanticAnswerA` applies. That generic theorem has its own bridge copy (`Supplied.ground2_iff_semantic`, `Supplied.compile_correct`) but shares the frontier layer (`possOf_has`, `run_output`). First non-transferring inference: the very first rewrite (organization to atoms + supplied decider, `Org.decider_decides` under acyclicity).
P3 (computed + argued). semanticAnswer_of_exact, semanticAnswer_listedEval and semanticAnswer_eq_ofField reach none of the five reference lemmas. They are purely about possSem: exact = a finite world list witnessing exactly the possible answers (`possible_iff_of_exact`); ofField = a definitional unfold (`congr 1`). No procedure, no grounding. They share nothing with run_sound beyond `semanticAnswer`/`possSem`/`Verdict.ofPoss`.
P4 (argued). oneDescription/unaryQuantifier/qualified agree reach none of the five. Their bridge is not grounding but closed-form semantics on a free family: `uev_iff` (oneDescription), `possibleCount_interval` (unaryQuantifier). qualified_agree is unaryQuantifier's argument after `semanticAnswer_someQ`/`semanticAnswer_allQ` reduce a qualified quantifier to an unqualified one over `qualPred`.
P5 (argued). preparedClosureRun_sound = closureRun_sound + `Prep.prepare_fidelity`; target is `Prep.rSemanticAnswer σ I r` (for every σ extending the catalogue), obtained by rewriting into semanticAnswer.
P6 (read from source). Polar framework: `PolarCorrect a v := v = semanticAnswer a.I a.q` — the standard is the declarative verdict, not the reference route. Each Route carries its own `agree : Pre a → exec a = answer v → PolarCorrect a v`; module doc: "no agreement theorem uses another." `referenceRoute` is one Route among peers, registered LAST and only if `p.fallback` (`polarRoutes`); `polar_strict_directed` proves the strict policy registers no fallback. But two peers DO rest on run_sound: `reference_agree` and `mentioned_agree` (run_sound on `mentionView`). Agreement between routes is derived only through `polarCorrect_functional`, never stated pairwise.

## 6. Findings (COMPARE)
| theorem | kind | hyps | run_sound | ground2 | compile_correct | run_output | first divergence |
|---|---|---|---|---|---|---|---|
| closureRun_sound | sound, any budget | acyclicCheck | no | yes (d2) | yes (d4) | yes (d3) | reduce_iff/sol_split before search |
| closureRun_complete | equality, budget none | acyclicCheck | no | yes | yes | yes | via closureRun_sound + closureCore_none_verdict |
| preparedClosureRun_sound | sound, all extending σ | none explicit (checkWF from prepare) | no | yes (d3) | yes (d5) | yes (d4) | prepare_fidelity layer |
| run_eq_semanticAnswer_generic | equality, budget none, same procedure | checkWF, checkQ | no | no (Supplied copy) | no (Supplied copy) | yes (d6) | rewrite to atoms/supplied |
| semanticAnswer_of_exact | equality | AnswerExact ws | no | no | no | no | no procedure |
| semanticAnswer_listedEval | iff on determined | AnswerExact ws | no | no | no | no | no procedure |
| oneDescription_agree | sound (route) | oneDescriptionCls | no | no | no | no | uev_iff closed form |
| unaryQuantifier_agree | sound (route) | unaryQuantifierCls | no | no | no | no | count interval |
| qualified_agree | sound (route) | qualifiedCls | no | no | no | no | reduce to unaryQuantifierPoss_eq |
| semanticAnswer_eq_ofField | equality (defeq unfold) | none | no | no | no | no | no procedure |

## 7. Coverage
Index covers compiled release only. Polar line numbers approximate (from windows read). qualified_agree header lines 460-469 not read. `Supplied.run_eq_semanticAnswerA` proof not read; its sharing is from the transitive trace only.

## 8. Directions
- Formalizer: a common "ground-and-search" lemma: for any variable list V covering `constraintsG2 q` and a frontier run on V, possOf = possSem; both closureCore_sound (per block) and runPolar_ordering instantiate it. Also the Supplied/Cascade duplicate bridge (`Supplied.ground2_iff_semantic` vs `Input.ground2_iff_semantic`) could be one generic lemma with the Cascade one as instance.
- Critic: claim "mentioned_agree is the only free-family route depending on run_sound" — attack.
- Teacher: draw PolarCorrect as hub; reference route as one spoke; run_sound feeds two spokes (reference, mentioned); ground2_iff_semantic feeds reference + closure; possSem-only theorems (Exact, ofField) hang directly off semanticAnswer.
