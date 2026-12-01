# Gen 9 recovery, phase 2 — evaluation of C (Book II "2March" line) against adopted Version N

Evaluator C, 2026-12-01. Source file: `RESEARCH/gen9-recovery/C_2March.md` (49 records, read in full).
Version N read: `BOOK/BookII.md` in full; `BOOK/BookI.md` §§2, 5, 6, 10, 11, 12.1–12.3, 16; `BOOK/technical/09`.
Every N name below was confirmed with `cascadelab dir show`. I read statements and doc strings, and the source of the
definitions I compare against; I did not read every proof.

Lean: one run, clean (`RESEARCH/gen9-recovery/lean/Gen9Recovery/Transfer.lean`, standard axioms only, no `sorry`). It is a scratch
file, not part of `RESEARCH/gen9-recovery/lean`. Statements marked "hand check" were not run.

Not done: I did not rebuild or re-read the Gen 9 Lean proofs (I rely on the phase 1 extraction and the lead's rebuild),
and I did not test any N worked case against the findings.

## Disposition table

| id | classification | N evidence (verified names) | reason | register record |
|---|---|---|---|---|
| C-01 | established-in-N | `Organization.Incidence.CoMembership.same_incidence_different_links`, `Cascade.Abstraction.nonidentifiable`, `Cascade.Observation.resolves_iff_factor` | One incidence, different links; the family theorem is non-identifiability with membership as the observation | none (nothing residual) |
| C-02 | obtainable-from-N | `Cascade.Sufficiency.recognizes_iff_factor`, `Cascade.Family.restrict` | Evidence that is a predicate of a view constant on the family keeps all of it or none; one line over `restrict` | none (trivial specialization) |
| C-03 | established-in-N | `Cascade.Observation.Restates`, `Cascade.Observation.restates_iff_coarsest` | The record that is the query is N's restating observation | G9R-C-01 |
| C-04 | obtainable-from-N | `Organization.Incidence.shareM_tc_equivalence`, `Organization.Lift.ex_compVia_iff` | Route through a shared member is transitivity; N keeps the meeting-witness condition | G9R-C-02 (context) |
| C-05 | uncertain-placement | `Organization.Occurrence.SameSite.occurrence_witness_fitting` | Never taken up; N has the one-witness relation but no collective law | G9R-C-02 |
| C-06 | genuine-opportunity | `Organization.Lift.Matching`, `Organization.Lift.matching_iff_hall`, `Organization.Lift.Bicover.bicover_no_matching`, `Organization.Lift.MatchingComposition.matching_cov_not_matching` | N has existence only; the lead's file proves the three grades and pooling; criteria for the grades remain | G9R-C-03 |
| C-07 | uncertain-placement | `Organization.Occurrence.upstream_reverse_conv`, `Organization.Occurrence.forget_swap` | Owner-named, never executed; N orients connections, not participants, and leaves "where" open by design | G9R-C-04 |
| C-08 | established-in-N | `Cascade.Observation.resolves_iff_factor`, `Cascade.Abstraction.nonidentifiable`, `Cascade.Agreement.Separating.finer_observation` | Adequacy test is Book I §6; the Governor's gate on incidence is superseded by N's Chapter 1 | G9R-C-05, G9R-C-01 (the vacuity trap) |
| C-09 | uncertain-placement | — (Book II "Scope and limits"; Book I §16.3) | N is silent by design; Gen 9's draws are the only populated evidence of what "where" needs | G9R-C-05 |
| C-10 | obtainable-from-N | `Organization.Laws.adm_eq_inter`, `Organization.Laws.law_determines`, `Organization.Laws.open_without_law`, `Cascade.Family.restrict` | Law layer is restriction; Horn behaviour is Book I §12.3; relational law shapes are absent from Book II | G9R-C-06 |
| C-11 | established-in-N | `Cascade.Family.pair_field_strict`, `Cascade.Agreement.image_eq_iff_fields`, `Cascade.Agreement.Separating.marginals_not_joint`, `Organization.Grain.co_not_lift` | Joint image adequate, pooled marginals not; varying witness is "a value is not a witness" | G9R-C-07 |
| C-12 | established-in-N | `Organization.Language.AtMostOne.broken_by_addition`, `Organization.Correspondence.QuotientJoin.push_comp_fails` | Restriction, revision, expansion, reading, redescription are N's separate operations; grain controls have N counterparts | G9R-C-06 (grain controls) |
| C-13 | obtainable-from-N | `Cascade.Excursion.union_exact_of_top`, `Cascade.Excursion.Correlated.union_not_exact`, `Cascade.Excursion.Correlated.no_top` | N needs a greatest member; Gen 9's directedness is weaker and suffices; necessity refuted by a two-edge example (hand check) | G9R-C-07 |
| C-14 | obtainable-from-N | `Cascade.Abstraction.zoom_exact`, `Cascade.Relational.zoom_exact_iff`, `Cascade.Relational.push_tc_exact_iff`, `Organization.Lift.tc_of_tc_lift` | Same hypothesis as N's zoom; N supplies exact criteria for both endpoint conventions; entry-to-exit premise now proved sufficient | G9R-C-08 |
| C-15 | genuine-opportunity | `Organization.Incidence.CoMembership.combined_grammar_imports_adjacency` | N defines no adjacency; bridge characterization unproved anywhere | G9R-C-09 |
| C-16 | conservative-extension | `Organization.Incidence.ShareM`, `Organization.Incidence.ShareW`, `Organization.Incidence.shareM_tc_equivalence`, `Organization.Language.incInterp` | N defines overlap chains directly; the two-sorted route theorems that justify the definition are not in N | G9R-C-10 |
| C-17 | established-in-N | `Organization.Incidence.istar_eq_iff_nestClosed`, `Organization.Incidence.Nesting.empty_shared_sub`, `Organization.Incidence.Nesting.overlap_without_sharedSub` | Nesting and independence facts are N's Chapter 1; link-versus-incidence grammar comparison is still missing | G9R-C-10 |
| C-18 | conservative-extension | `Organization.Incidence.Extensional`, `Organization.Incidence.EmptyWholes.not_extensional` | `PairDetermines` is an identity criterion N lacks; coherent only with immediate membership | G9R-C-11 |
| C-19 | obtainable-from-N | `Cascade.Excursion.Sealed`, `Cascade.Excursion.possible_iff_top`, `Cascade.Excursion.absent_iff_bot` | Sound/complete records are N's bounds; the cut theorem is a sealed split with empty interface, converse unstated | G9R-C-12 |
| C-20 | obtainable-from-N | `Cascade.Relational.zoom_exact_iff`, `Organization.Lift.Ex` | Strong connectivity and induced adjacency are in N; whole link unrealised by members is N's open question 9.4(3); external connection undefined | G9R-C-08, G9R-C-19 |
| C-21 | established-in-N | `Cascade.Observation.Restates`, `Cascade.Observation.restatesB_iff` | Case-model checklist is the restating pattern; N has it for observations, not for constraints | G9R-C-01 |
| C-22 | obtainable-from-N | `Cascade.Family.field_view`, `Cascade.Answer.Field` | No N theorem relates two families by a relation; it follows from the view theorem on a span, for any answer type (proved in scratch) | G9R-C-13 |
| C-23 | obtainable-from-N | `Cascade.Agreement.factors_iff`, `Organization.Grain.Homog` | Cofibre constancy is the relational form of factoring through a view (proved in scratch) | G9R-C-13 |
| C-24 | obtainable-from-N | `Cascade.Sufficiency.image_update_iff`, `Cascade.Relational.recognizes_univ_iff_rightSat` | Exact for maps in N (fibre-uniform evidence); relational form open | G9R-C-13 |
| C-25 | needs-new-construction | `Organization.Grain.ExT`, `Organization.Grain.Inh`, `Organization.Grain.Homog` | N has "some" and "every"; general and additive aggregation have no home | G9R-C-14 |
| C-26 | established-in-N | — (Book I families; Book II §6 "a relation between two inputs") | The two freedoms are N's two books | G9R-C-13 (mention) |
| C-27 | obtainable-from-N | `Cascade.Relational.push_tc_le`, `Cascade.Language.Hom.sat_of_posEx`, `Organization.Redescription.Gen.Coarsening.ans_coarsen` | Common-map transfer is homomorphism preservation; the per-pair family setting and the reviewer's conjecture are not in N | G9R-C-15 |
| C-28 | genuine-opportunity | `Cascade.Abstraction.zoom_bounded_false_path`, `Organization.Redescription.new_grain_not_coarse`, `Organization.Redescription.Gen.Coarsening.ans_coarsen` | Instabilities are in N; N's certified coarsenings are a candidate for the admissible class Gen 9 lacked | G9R-C-09 |
| C-29 | superseded | `Cascade.Relational.push` (module `Cascade.Relational`) | Placement debt of an unadopted tree; in N the generic lemmas already sit in Book I | G9R-C-15 (mention) |
| C-30 | obtainable-from-N | `Cascade.Ans`, `Cascade.Answer.Field`, `Cascade.Family.field_view` | The report theorem is field transfer at N's three-valued answer type (proved in scratch) | G9R-C-16 |
| C-31 | established-in-N | `Inquiry.Resolution.inapplicable_vs_no`, `Cascade.Language.Question.answer_inapplicable_iff`, `Organization.CellGen.CellScope` | N warns against totalising; it lacks the faithfulness iff and the joint-commutation counterexample | G9R-C-16, G9R-C-17 |
| C-32 | obtainable-from-N | `Cascade.Relational.push`, `Cascade.Relational.push_tc_le` | `ProjStep` is "coarse = push off the diagonal"; N defines the coarse relation as the push | G9R-C-15 |
| C-33 | established-in-N | `Cascade.Standin.presenceInap_iff`, `Organization.Language.addWhole_homEquiv`, `Organization.Language.EmptyWhole.added_whole_seen`, `Organization.CellGen.Spec.unlisted_holds_nowhere` | Absent/empty/unlisted are separated in N; presence is the domain, not a stipulated predicate | G9R-C-16 |
| C-34 | later-book | — | Owner correction on candidate bearers and presence. **Owned by evaluator D**; not evaluated here | none (see D) |
| C-35 | later-book | — (Book I §16.3: no quantities) | Time-indexed presence is Book III; additive aggregation has no home in N either | G9R-C-14 |
| C-36 | established-in-N | `Organization.Incidence.CoMembership.combined_grammar_imports_adjacency` | Trivial lemma; N states the same architectural point by example | G9R-C-09, G9R-C-19 |
| C-37 | obtainable-from-N | `Cascade.Language.Iso.sat_iff`, `Cascade.Language.Iso`, `Organization.Language.incInterp` | Automorphism invariance of definable relations is isomorphism invariance at `I = J`; "kinds fixed" = kinds in the signature | G9R-C-18 |
| C-38 | uncertain-placement | `Organization.Perspectives.cell_below_both_iff`, `Organization.Perspectives.joint_in_one_org` | Owner hypothesis **owned by evaluator D**. Mathematics evaluated: supported half is N's cell organization; adjacency half is not derived in N | none (see D); mathematics in G9R-C-18 |
| C-39 | needs-new-construction | `Organization.Occurrence.img_spanComp`, `Organization.Occurrence.forget_swap`, `Organization.Lift.Ex`, `Cascade.Standin.interval_needs_independence` | No rival selected in either project; N's occurrence incidence is an unexamined second incidence with sides | G9R-C-19 |
| C-40 | conservative-extension | `Organization.Language.IncHom.shareM`, `Organization.Language.addWhole_homEquiv`, `Organization.Correspondence.transR_eq_iff_shareM` | Inhabited composite is new vocabulary over N; the composite is the connection | G9R-C-20 |
| C-41 | uncertain-placement | `Organization.Occurrence.forget_swap`, `Organization.Correspondence.Seam.seam_relates` | Sidedness, metric, dispersive transport: partly Book II (sides), partly later (metric); undecided | G9R-C-05 |
| C-42 | later-book | `Cascade.Answer.Field`, `Cascade.Family.expand_field` | Reindexing invariance is immediate in N; order is Book III by N's own scope statement | G9R-C-21 |
| C-43 | later-book | `Cascade.Standin.interval_needs_independence` | Adverse case needs a state index on link warrants; N has the correlated-product warning without time | G9R-C-21 |
| C-44 | uncertain-placement | — | Owner hypotheses F–I. **Owned by evaluator D**; F's mathematics is in G9R-C-20 | none (see D) |
| C-45 | uncertain-placement | — | Owner hypotheses J, K. **Owned by evaluator E** | none (see E) |
| C-46 | later-book | — | Owner Book III leads. **Owned by evaluator D** | none (see D) |
| C-47 | later-book | — | Later-book titles. **Owned by evaluator D** | none (see D) |
| C-48 | superseded | `Cascade.Assembly.fieldEq_iff_amalg`, `Cascade.Assembly.irect_iff`, `Cascade.Assembly.CyclicMarginals.cyclic` | Inherited chapter's content is N's Book I §10.3; the unattempted link to organizations is Book II §7 | none (superseded with nothing residual) |
| C-49 | unnecessary | — | Unenacted Gen 9 dispositions and seating; process only, overtaken by adoption of N | none (process) |

Counts: established-in-N 11; obtainable-from-N 14; uncertain-placement 7; later-book 6; genuine-opportunity 3;
conservative-extension 3; needs-new-construction 2; superseded 2; unnecessary 1. No row is primarily
`genuine-obligation`, `invalidated` or `possible-deficiency-in-N`; two deficiency proposals are raised below from
within records. 21 register records, in `RESEARCH/gen9-recovery/records/C/`.

On obligations: C-07 (orientation) and C-09 (location trigger) come from Owner directions that were never executed.
I have not classified them as obligations because N's adopted scope statement deliberately leaves "where" open, and
whether the earlier directions survive that adoption is the Owner's decision, not mine.

## Significance increased under N

1. **Coarse-to-fine lifting (C-14 → G9R-C-08).** Gen 9's open question — a lifting premise weaker than fibre
   connectivity that is a property of the relation — has exact answers in N for both endpoint conventions
   (`Cascade.Relational.zoom_exact_iff`, `Cascade.Relational.push_tc_exact_iff`). The premise Gen 9 named and never
   wrote, per-fibre entry-to-exit reachability, is now formulated over N's `push` and proved sufficient, with a directed
   example where N's fibre condition fails.
2. **Correspondence between families (C-22, C-23, C-30 → G9R-C-13, G9R-C-16).** Because N's field is defined for any
   answer type, Gen 9's four-status transfer and its separately proved partial-question report are one theorem, a
   two-step consequence of `Cascade.Family.field_view`. N has no relational transfer between families; this is cheap
   to add and conservative.
3. **Adjacency rivals (C-39, C-41 → G9R-C-19).** N's Chapter 5 occurrence structures are a second incidence with
   ordered ends. That is rival B together with the sidedness 2March09 said was missing. Gen 9 could not see this
   because it had no occurrence layer; N has not examined it because it defines no adjacency.
4. **Automorphism obstruction (C-37 → G9R-C-18).** It becomes a corollary of `Cascade.Language.Iso.sat_iff` valid for
   every signature, and the ad hoc "kinds fixed / kinds free" distinction becomes "kinds in the signature / kinds as
   elements".
5. **Directness under redescription (C-28 → G9R-C-09).** Gen 9 lacked a warranted class of admissible splits and
   merges. N's certified coarsenings and sections are such a class, and `ans_coarsen` preserves length-bounded route
   questions, hence directness between referents named at both grains.
6. **The drawn evidence about "where" (C-09, C-41 → G9R-C-05).** N's Reference 9 §9.3 asks for empirical testing on
   cases chosen in advance. The 2March draws are the only such evidence in hand, and they say adjacency-like relations
   came from direct, metric or sided-boundary observations and never from grouping.
7. **The "premise is the query" pattern (C-03, C-21 → G9R-C-01).** N's `Cascade.Observation.Restates` names it and
   decides it over listed families; the constraint form is a short extension and would give a case audit.
8. **Directed families (C-13 → G9R-C-07).** Gen 9's `JointlyDominated` weakens the greatest-member hypothesis of N's
   `Cascade.Excursion.union_exact_of_top`.

## Possible deficiencies in N (for Owner adjudication)

Both are proposals. Neither was confirmed by running N's public entry.

1. **Formula-level totalisation of non-denoting names (G9R-C-17; moderate confidence).**
   `Cascade.Language.not_sat_rel_of_none` makes an atom about a non-denoting term false, so its negation is true. By
   Gen 9's `totNo_faithful_iff`, verdicts so obtained agree with the presuppositional (three-valued) verdicts only when
   denotation holds throughout the family. N guards this at the question layer (presuppositions) and, for
   classifications, with the `CellScope` marker; Book II §3.3 says other inputs receive "the plain reply". The exposure
   may be confined to hand-written bodies in the general language of Book I Chapter 11. The discriminating input is
   described in the record and was not run.
2. **Book II §4.1, matching: prose, definition and Hall theorem name three different things (G9R-C-03; high confidence
   that the mismatch exists, low stakes).** The prose says a matching is "an injective assignment of related partners"
   and that Hall is "the exact criterion for an injective matching of a finite carrier". `Organization.Lift.Matching`
   is a *bijection of `U` onto `V`*. `Organization.Lift.matching_iff_hall` characterises an injective total map on a
   whole carrier. No N theorem connects the criterion to the declared lift.

A third observation is a limit, not a deficiency: `Organization.Lift.tc_of_tc_lift` requires every region to be
internally connected in both directions (`Organization.Lift.Connected`), which a directed acyclic relation cannot
satisfy on a region with two points. N presents it as sufficient and claims no exactness, so nothing is wrong; G9R-C-08
records the weaker premise.
