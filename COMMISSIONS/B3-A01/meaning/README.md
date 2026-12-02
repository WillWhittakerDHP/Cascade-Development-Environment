# What licenses an answer about the bearer?

**Phase A cross-book experiment on locked N-r2.** Will asked whether intended and observable organization, and likewise intended and observable condition, supply meanings on which inquiry operates. He proposed that a successful Book II test would expose a Book I issue about meaning, attribution, partitions and answers. This experiment tests that proposal against the [first state return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/12).

## A structural disagreement on one bearer

Keep one tagged assembly and the same four port blobs in every case. Keep their placements, component labels and containment fixed. Both layouts have an inlet-to-junction edge. In each layout exactly one further edge runs from the junction to the left or the right outlet. The question asks whether the inlet bearer reaches the left outlet within two edges. The drawing and the installation each supply a layout. Their endpoint labels have already been aligned to the same subject and ports. For this example alone, interpret the installed edges as the physical links of interest. Actual flow would require further supply.

| Evidence or admission rule | Drawing reaches left | Installation reaches left | Agreement on this route |
|---|---|---|---|
| Drawing specifies left, installation uninspected | Yes | Either | Either |
| Same drawing, independently traced to the right outlet | Yes | No | No |
| Same drawing, independently traced to the left outlet | Yes | Yes | Yes |
| Same drawing, agreement required for admission | Yes | Yes | Yes by assumption |
| Same admission rule, trace finds the right outlet | Empty | Empty | Empty |

The trace is taken as reliable for the tagged route and the two layouts exhaust the possibilities in this fixture. Its result restricts the installed layout independently of the drawing. The last row removes the very case that should report a discrepancy. This gives consequences to the distinction between a requirement on the installation and a requirement for being admitted to the inquiry.

Now retain just two installations. On the first the plan specifies left and the installation reaches right. On the second the plan specifies right and the installation reaches left. The plan question and the installed question each split the cases into the *same two singleton classes*. They have the same field, {yes, no}. On **each** case they give opposite answers. Given the extra premise that the layouts are crossed, a reading of the plan even determines the installed answer: reverse the value. Which interpretation of that reading is warranted depends on the supplied correspondence. N's own `Org.reachSet` gives the structural answers. With its ordinary meaning, N's `Observation.Restates` holds in this example.

## Changing the subject of the attribution

Two independently identified valves have the same design requirement to be closed when de-energized. Both are de-energized. A reliable position report says one valve was open. With the report description free to denote either valve, the target's conformance remains open. Anchor the report to the target and a violation is determined. Anchor it to the other valve and the target's conformance remains open. The report's content and the observation's accuracy stay fixed. A drawing can itself be observed, and a physical condition can remain unobserved. The experiment therefore keeps the subject of the claim, its role and the evidence for it separately variable.

## What belongs in Book I

Take a common set of admissible cases Γ, a specified alignment of answer labels, and two interpreted questions p and q. On that supply:

1. The two questions give the same labelled field after **every** restriction of Γ exactly when they agree at each admitted case. Pointwise agreement gives equal images on every subset by `Field.congr`. Conversely, restrict to one case and compare its singleton images.
2. If the available evidence can select **only outcomes of a declared observation h**, the exact condition is weaker. The fields must agree within each outcome of h. This is necessary by selecting a single outcome. It is sufficient because each witness in a union of outcome classes has a counterpart with the same answer in its own class. The counterpart may be a different case. A constant observation on the two crossed installations preserves both fields under every available restriction even though the answers differ on both cases.

The first claim assumes arbitrary restrictions, including singletons. Actual records need not identify individual cases. The second assumes that a record restricts cases by a set of outcomes of one fixed observation. A correction that changes the bearer, question or interpretation requires its own comparison. Neither result determines which real-world readings are faithful.

**Inheritance and placement.** Book I §§2–3 already supplies fields, descriptions, attributions and source policies. §§6.1–6.3 gives view sufficiency and partition equivalence. §14.2 distinguishes meaning and fidelity to a supplied contract. Book II §§2.2–2.4 and 6.2–6.3 provide interpreted organization, question-specific correspondences and report anchoring. Books I–II already suffice for the examples. `Cascade.Reference.semanticAnswerA_congr` proves that agreement on relevant structural keys at the candidate bearers suffices for equality of verdicts. Its hypothesis compares two suppliers. The physical interpretation of either supplier still needs grounds.

The proposed Book I issue is how to carry a claim's **referent, interpreted question and evidential role** through a change of supplier or description. A formal comparison takes place once the common cases and meanings have been supplied. Establishing a right to compare two independently attributed descriptions, especially with uncertain reference or different organizations, is the further question. The open [S3 fidelity](../../../RESEARCH/records/R-20261202-n-live-s3-question-relative-fidelity-supplied.md) and [SUPPLY](../../../RESEARCH/records/R-20261202-n-obl-supply.md) entries locate the issue. This experiment supports an explicit cross-book account. It establishes no need for a new answer operator, universal intended/observed pair or canonical amendment.

## Evidence and recheck

- [Lean proof](SuppliedMeaning.lean) imports `Cascade.Org` and `Cascade.Observation`. It proves the two general criteria, constructs both acyclic layouts, and proves equality of partitions and fields together with opposite case-by-case answers. After the [r2 setup](../R2_SETUP.md), run `lake env lean /absolute/path/to/SuppliedMeaning.lean` from the selected project. To reproduce the adverse control, append `example : CascadeResearch.SuppliedMeaning.drawn true = CascadeResearch.SuppliedMeaning.built true := by decide` to a scratch copy and elaborate it.
- [Finite relational check](check.py) runs with `python3 -I -B COMMISSIONS/B3-A01/meaning/check.py` from the repository root. CascadeLab's independent evaluator checks ten graph questions and five condition/reference questions. Its graph question has two edge atoms joined at one existentially quantified middle. On the supplied flat layouts this is the only possible route from inlet to left. A separate enumeration tests the first general equivalence for all 4,096 triples of two Boolean questions and a base family on four cases.
- **Verified on N-r2.** The downstream Lean file elaborated. The deliberate false equality failed at its added line. The six audited general and example theorems used only `propext`, `Classical.choice` and `Quot.sound`. All fifteen relational inputs also ran through `Cascade.askWith` on its listed route. The Lab-generated kernel proofs established each route reply and its semantic verdict on the declared family. All agreed with the finite evaluator, including the empty-family control. To repeat individual calls, pass `--spec-dir DIR` to the finite check. Point `CASCADELAB_N` at the verified r2 extraction containing `NATIVE` and `CASCADELAB_LEAN_BIN` at its pinned toolchain's bin directory, then run `python3 -I -B CascadeLab/bin/cascadelab relational DIR/S7.json --kernel`, substituting the desired case ID.
- The examples are constructed discriminators. No original-record claim or case-bank draw was used. Opening a later question about original records calls for the usual [independent draws](../../../GUIDANCE/PHASE_A.md).

## Continuation for Claude

Continue B3-A01 in Phase A as an investigation of Book II organization and a possible Book I principle of supplied meaning. Read this experiment, the linked register entries and the locked declarations. Try to defeat the conclusion that an explicit bridge is needed by constructing the same warranted answers with the existing Book I report, meaning-contract, scope and supplier machinery. Use a real Book II organizational supplier and two independently specified attributions. Vary who or what a report denotes as well as which structure it describes. Test an honest discrepancy, a positive transfer, and a case where unequal models still warrant the same answer to the question asked. Distinguish missing interpretation, a conflicting family and a defined but unsettled answer. Seek physical-record evidence only under the Phase A case procedure.

Give an exact condition or a counterexample at its natural mathematical home. Identify whether the residual calls for clearer exposition, a derived theorem or additional semantic supply. Test the result back on state. Have the critic challenge the claimed correspondence and the inference from the examples. Return a research PR for discussion with Will before any Phase B or amendment to the locked books.
