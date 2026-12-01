# Evaluation A — MathTest01–09 recovery (A_MathTest.md, 73 records) against Cascade Version N

Evaluator: agent A, 2026-12-01. Version N read: `BOOK/BookI.md` (§§1–13 in full, §14 opening, §16), `BOOK/BookII.md` (whole),
`BOOK/PRIOR_ART.md`, `BOOK/technical/09_limits_and_open_questions.md`, `BOOK/GENERATED/reserved.md`, `gaps.md`; Lean
definitions opened for `Form.Pres` / `Form.Comp` / `Form.Pres.Completes`. Not read: Book I §§14.2–15 beyond headings,
`CASES.md`, `OPERATIONS.md`, technical/01–08. Every N name below was checked to exist with the directory tool
(122 names in the records; statements were inspected for about 60 of them, the rest are cited at the role the book's
chapter map gives them).

Lean: three runs used, one file, `RESEARCH/gen9-recovery/lean/Gen9Recovery/PortSummary.lean`. Runs 1 and 2 failed (a `ReflTransGen.mono`
signature and set-membership goals); run 3 passed: `reach_iff_factored` (no axioms), `reach_congr` (propext, Quot.sound),
`membership_not_summary` (propext). The file is Mathlib-only and does not use N's `Excursion` definitions.

Classification is my present assessment. Where a record carries Owner wording it is marked; nothing here is acceptance.

## Disposition table

| id | classification | N evidence (verified names) | reason | register record |
|---|---|---|---|---|
| A01 | established-in-N | `Cascade.Observation.resolves_iff_factor`, `Cascade.Abstraction.nonidentifiable`, `Organization.Occurrence.all_factor_iff_injective` | referent identification as determination is N's resolving/factoring; injectivity form is the occurrence theorem | G9R-A-05 |
| A02 | later-book (III) | `Cascade.Abstraction.nonidentifiable`; Book I §3.1 "nothing identifies bearers across interpretations" | the counterexample is an N non-identifiability instance; its use (stage tags) is Book III | G9R-A-11 |
| A03 | later-book (III) | `Cascade.Family.Fitting.future_needs_contract`; Book I §16.3 | persistence as a correspondence between stage carriers; N claims no identity over time | G9R-A-11 |
| A04 | established-in-N | `Cascade.Bracket.decides`, `Cascade.Family.interval_exact`, `Cascade.Family.twoSearch_exact_iff`, `Cascade.Family.hull_not_complete` | interval trichotomy is the bracket theorem, which N has with its converse | none (nothing residual) |
| A05 | obtainable-from-N | `Cascade.Assembly.irect_iff`, `Cascade.JoinTree.RelTree.fullJoin_of_fits` | n-record joint realization is the path case of join-tree gluing; by induction on `irect_iff`; not stated in N | G9R-A-03 |
| A06 | established-in-N | `Cascade.Observation.Resolves` (defined by pairs) | N is classical; the converse is the negated definition | none (trivial) |
| A07 | unnecessary | `Cascade.Observation.resolves_iff_factor` (carries `[Nonempty A]`) | constructive strength of total keys; N is classical and states the nonemptiness hypothesis | none (no N use) |
| A08 | needs-new-construction | `Organization.Incidence.polarity_gc`, `Organization.Incidence.cl_eq_sInter` | N has incidences but no family "all incidences with a given containment order"; statement unformalized in both generations | G9R-A-04 |
| A09 | established-in-N | `Cascade.JoinTree.RelTree.fullJoin_of_fits`, `…extends_of_consistent`, `Cascade.JoinTree.Triangle.no_join_tree`, `Cascade.Assembly.CyclicMarginals.cyclic` | running-intersection gluing is in Lean in N (paper only in Gen 9); "exact criterion" should be narrowed | G9R-A-03 |
| A10 | obtainable-from-N (resolved by recovery) | `Cascade.Excursion.steps_iff_summary`, `Cascade.Excursion.route_congr_summary`, `Form.glue_exact` | N has the two-piece length-aware form; the n-block port-summary factorization was proved here | G9R-A-01 |
| A11 | genuine-opportunity | `Organization.Lift.tc_of_tc_lift`, `Organization.Lift.Connected` | N has soundness of lifts under connectivity, no completeness criterion; partial membership open | G9R-A-04 |
| A12 | obtainable-from-N | `Form.Pres.possYes_iff`, `Form.Pres.possNo_iff`, `Cascade.Language.Completions.sandwich`, `Cascade.Language.Clause.meet_mem`, `Cascade.Language.no_possibility_decider` | top/bottom completions are R_max/R_min; Horn theorems answer "which constraints keep which witness"; 8.3b and 8.4 absent | G9R-A-02 |
| A13 | established-in-N (R9 residual) | `Cascade.Relational.zoom_exact_iff`, `Cascade.Relational.push_tc_exact_iff`, `Cascade.Relational.push_comp_exact_iff` | R7 and 8.6′ are N's zoom and closure exchange theorems; index-erasure exactness (R9) is not stated in N | G9R-A-18 |
| A14 | superseded | — | duplication ledger of the inherited source; N was rebuilt | none (source no longer current) |
| A15 | later-book (III, IV) | Book II "Scope and limits"; Book I §16.3 | availability versus passage; N has no quantities, laws or state | G9R-A-12 |
| A16 | superseded | `Organization.Lift.matching_iff_hall` (for the replacement/cover item only, correspondence not tested) | weak points of the second draft and unread inherited source | none (draft-specific) |
| B01 | later-book (III) | Book I §16.3 | relaxation law and threshold algebra need quantities and time; depends on ASI sources outside N | G9R-A-11 |
| B02 | later-book (III) | `Cascade.Observation.Resolves` (the determination notion it would use) | side-tagged event readings; a requirement for any cut semantics | G9R-A-11 |
| B03 | later-book (III) | same | endpoint / cut / cap results; the run-to-determination bridge was never built | G9R-A-11 |
| B04 | unnecessary (method; Owner rejection preserved) | Book I §2.4 convention, §16.2 | why MathTest01–03 were rejected as a test; no mathematics | G9R-A-19, G9R-A-21 (quotes only) |
| C01 | established-in-N | `Cascade.Reference.CorefOpen.coref_certain_bearer_open`, `Cascade.Assembly.rect_iff_product` | same-open exists in N; product obstruction is a corollary not stated | G9R-A-05 |
| C02 | established-in-N | `Cascade.Answer.Field.determined_iff`, `Organization.Occurrence.SameSite.occurrence_witness_fitting`, `Cascade.Agreement.Separating.marginals_not_joint` | N's determined verdict needs a member, so the empty-family misreading cannot occur | G9R-A-05 |
| C03 | obtainable-from-N | `Form.LeafClaim.holds_shared_imp_independent`, `Organization.Lift.ex_compVia_iff` | N's glue infers no identity; the coupling question becomes shared versus independent witnesses | G9R-A-06, G9R-A-20 |
| C04 | genuine-opportunity | technical/09 §9.3 "Empirical adequacy" | no actual evidence ever gave same-with-open-identity; N repeats the empirical caveat | G9R-A-05 |
| D01 | genuine-opportunity (Owner) | `Cascade.location_report_follows_place`, `Cascade.anchored_report_stays`, `Cascade.replace_no_correspondence` | N separates bearer and place; role and "more than those" are not in N | G9R-A-07 |
| D02 | obtainable-from-N | `Cascade.Answer.Field.determined_iff`, `Cascade.Answer.Field.comp` | status monotone in the question and fixed-map table are short lemmas N does not name | G9R-A-08 |
| D03 | genuine-opportunity | `Cascade.fsem_constituency` | alternative-dependent grain maps; necessary conditions open in Gen 9, untreated in N | G9R-A-08 |
| D04 | established-in-N | `Cascade.Reference.CorefOpen.coref_certain_bearer_open`, `Cascade.Observation.resolves_iff_outcomes` | same-open as a verdict pair and the fibre criterion | G9R-A-05 |
| D05 | obtainable-from-N | `Cascade.Observation.resolves_iff_factor` | matched-feature warrant is injectivity on the candidate set | G9R-A-05 |
| D06 | later-book (II residue, III, IV) | `Cascade.ConstituencyCorrespondence` | carried premise and per-book questions (validity periods, isolation versus membership) | G9R-A-07 |
| D07 | later-book (III) | — | rows-and-keys with validity periods; one finite control | G9R-A-07 (mention) |
| E01 | established-in-N | `Cascade.Reference.corefA_refl_iff`, `Cascade.Verdict`; Book I §2.2 | applicability then answer is the polar question with *inapplicable*; co-reference is guarded by definition | G9R-A-05 |
| E02 | established-in-N | `Cascade.Agreement.Separating.marginals_not_joint`, `Cascade.Assembly.eqRep_iff_difunctional` | joint storage and non-difunctional middles | none (nothing residual) |
| E03 | established-in-N | `Cascade.Language.Completions.sandwich`, `Form.Pres.Open.Cut.field_inside_route`, `Cascade.Standin.Summary.summary_exact` | the requested capability is N's Chapter 13 for route questions | G9R-A-09 |
| F01 | conservative-extension | `Cascade.Excursion.Sealed` (nearest notion) | first-exit certificate with a varying subject; short lemma not in N | G9R-A-09 |
| F02 | obtainable-from-N | `Cascade.Support.IsSupport`, `Cascade.Support.exists_support` | minimal sufficient evidence sets are supports; the label-only record is the open-holder case | G9R-A-06 |
| F03 | later-book (III) | `Cascade.replace_no_correspondence` | incomparability of body / role / socket under edits needs an edit vocabulary | G9R-A-07 |
| F04 | established-in-N | `Cascade.Support.Synergy.synergy`, `Organization.Indispensable.OverlappingZones.two_records_determine` | a pair determines what neither record does | G9R-A-12 (mention) |
| F05 | established-in-N (as limits) | `Cascade.Listed.oneSided_not_verdict`, `Form.Pres.ask_glue_reuse`, `Cascade.Excursion.Correlated.union_not_exact` | both Governor failure modes are N theorems or stated limits | G9R-A-09 |
| F06 | see parts | — | index of MathTest06 obligations; each part is dispositioned under A10, D03, A03, G06 | G9R-A-01, -08, -11, -12 |
| G01 | genuine-opportunity (Owner) | `Cascade.inquire`, `Cascade.Observation.restates_iff_coarsest`, `Cascade.Supply.shadow` | both directions of reasoning exist in N; later-book evidence for earlier claims without a circle is not discharged | G9R-A-10 |
| G02 | obtainable-from-N | `Cascade.Family.restrict`, `Inquiry.field_iff_cond` | the induced family is restriction by outcome; the layer account and premise kinds are exposition | G9R-A-10 |
| G03 | established-in-N | `Organization.Redescription.Joint.Atomic.single_not_joint`, `Form.Pres.isPoint` | point versus region registration is N's owned-middle example | G9R-A-06 |
| G04 | later-book (III) | `Cascade.Family.hull_not_complete`, `Cascade.Excursion.Correlated.union_not_exact` | the splice is the hull failure; "persistence must cover every component read" is unproved beyond finite | G9R-A-11 |
| G05 | later-book (III) | `Cascade.location_report_follows_place`, `Cascade.anchored_report_stays` | cross-stage reference; N has the two-input form only | G9R-A-11 |
| G06 | later-book (IV) | Book II "Scope and limits" | intervention evidence; a specification by counterexample for an interaction book | G9R-A-12 |
| G07 | later-book (III, IV) | — | verdicts on the Gen 9 Books I/II; superseded as verdicts, retained as requirements | G9R-A-11, G9R-A-12 |
| G08 | later-book (III, IV); Book I part genuine-opportunity | — | obligations list; history and interaction parts handed forward, rewrite part with G01 | G9R-A-10, -11, -12 |
| G09 | uncertain-placement | `Cascade.Assembly.irect_iff`, `Organization.Occurrence.upstream_reverse_conv` | two unexercised readings (stage as key; closure of movers as no-exit on the converse) | G9R-A-11, G9R-A-12 (mention) |
| H01 | established-in-N in part (Owner) | `Cascade.Reference.CorefOpen.coref_certain_bearer_open`, `Form.LeafClaimCases.Supply.witnesses_separate`; `BOOK/PRIOR_ART.md` | attribution before bearer is available in N; candidate recovery and Scott/Heim/Reiter are not | G9R-A-13 |
| H02 | conservative-extension | `Cascade.Language.Rule.least_mem`, `Cascade.Language.Rule.guard_iff_nonempty` | no Scott information system in N; a token presentation would change no N answer | G9R-A-14 |
| H03 | established-in-N | `Cascade.Language.Clause.meet_mem`, `Cascade.Language.Clause.horn_forall_iff`, `Cascade.Language.no_necessity_decider`, `Cascade.Language.no_possibility_decider` | N has the Horn boundary in a more general, oriented form; complement-token step absent | G9R-A-15 |
| H04 | established-in-N | `Form.LeafClaim.holds_shared_imp_independent`, `Cascade.Assembly.irect_iff`, `Cascade.Family.pair_field_strict` | shared index, order of forgetting, recombination criterion | G9R-A-13 |
| H05 | established-in-N | `Inquiry.Resolution.partition_iff_overlapClosed`, `Inquiry.which_not_overlapClosed`, `Inquiry.which_not_partition` | N adopted issues and proves a characterization; cover-resolution lemma unnamed | G9R-A-16 |
| H06 | established-in-N | `Cascade.Supply.absence_not_negative`, `Cascade.Supply.completeness_closes`, `Cascade.PriorArt.Incomplete.certVal` | open/closed coverage and certain answers; candidate recovery and naive evaluation not in N | G9R-A-13 |
| H07 | conservative-extension | `Cascade.Support.IsSupport`, `Cascade.Support.essential_iff_forall_support`, `Cascade.coref_merge_conflict` | supports are the conflict half; the hitting-set (repair) half is missing in N | G9R-A-17 |
| H08 | obtainable-from-N | `Cascade.Language.Rule.forall_iff`, `Cascade.Supply.completeness_closes`, `Cascade.Family.hull_not_complete` | Horn reach and "exclusion needs a closed family" are N instances; no-exit criterion over a family not stated | G9R-A-18 |
| H09 | superseded | `Organization.Language.shareM_iff_sat` | membership/registration tokens; classed by MathTest09 as a convenience definition; N uses a signature | G9R-A-18 (mention) |
| H10 | superseded (decision residue open) | `BOOK/PRIOR_ART.md` (no Scott entry) | N's family-first adoption matches the comparison's outcome; the presentation proposal was never decided | G9R-A-14 |
| H11 | unnecessary (method) | — | translation-first method note; no mathematics | G9R-A-19 (mention) |
| I01 | genuine-obligation (Owner) | `Cascade.Supply.conservative_iff`, `Cascade.Observation.restates_iff_coarsest` | Owner directive to carry forward a rebuilt-versus-preserved test; not carried by N or the Instructions in specific form | G9R-A-19 |
| I02 | established-in-N (warrant residual) | `Form.Pres.Completes`, `Form.Pres.isPoint`, `Form.Pres.possNo_iff` | N's completions have their own carriers and "point" is a declaration; evidential warrant for it remains open | G9R-A-06 |
| I03 | needs-new-construction | `Cascade.Relational.zoom_exact_iff`, `Organization.Lift.tc_of_tc_lift` | per-carrier mathematics is in N; a connected open holder is not declarable in `Form.Pres` | G9R-A-20 |
| I04 | established-in-N | `Organization.Lift.UnmetWitnesses.region_route_fabricated`, `Cascade.Relational.MiddleExchange` | a value is not a witness; gluing infers no identity | G9R-A-06 |
| I05 | established-in-N | `Form.LeafClaimCases.Forced.leaf_forced`, `Form.LeafClaimCases.Forced.identity_open` | ∀∃ without ∃∀ is a worked N theorem | G9R-A-06 |
| I06 | later-book (III) | Book I §16.3 | persistence of arrival versus departure; stage is load-bearing | G9R-A-11 |
| I07 | established-in-N | `Form.Pres.Completes` (routes over a completion's own leaves) | ghost routes cannot be stated in presentations; keep as a check for other encodings | G9R-A-06 |
| I08 | obtainable-from-N | `Form.Pres.possNo_iff` | the sandwich covers walks with any number of internal labels | G9R-A-02 |
| I09 | genuine-obligation (method, serves I01) | — | the backward check is the returned way to meet the Owner directive | G9R-A-19 |
| I10 | later-book (III, IV) / uncertain-placement | Book II "Scope and limits" | missing distinctions (adjacency versus location, timing, magnitudes); comparison undecided | G9R-A-12 (mention) |
| J01 | later-book (III–VI) | `Cascade.Relational.MiddleExchange`, `Cascade.Family.Fitting.future_needs_contract` | Governor design notes; two attributed findings are N instances | G9R-A-21 |
| J02 | unnecessary (record of absence) | — | MathTest10–14 are not in this portion | G9R-A-21 (mention) |
| J03 | see parts | — | consolidated index; items map to G9R-A-01…-20 | by item |

Counts (primary classification, 73 records): established-in-N 23; later-book 17; obtainable-from-N 10;
genuine-opportunity 5; unnecessary 4; superseded 4; conservative-extension 3; needs-new-construction 2;
genuine-obligation 2; uncertain-placement 1; index rows dispositioned by parts 2 (F06, J03). No record is classified
invalidated or possible-deficiency-in-N as its primary class. Register records: 21 (G9R-A-01 … G9R-A-21).

## Significance increased under N

1. **Constrained families of fine relations (A12).** Gen 9 said each constraint needs "a fresh argument". N's oriented
   Horn theorems give the general rule: Horn constraints keep the least member and necessity, dual-Horn the greatest and
   possibility, and the other half has no decider. Symmetry, acyclicity and degree bounds are Horn. (G9R-A-02)
2. **The junction premise (I02, G03).** What MathTest09 found missing in the Gen 9 Book II, carriers that vary with the
   realization, is N's completion semantics; one-point fibre is the declaration *point*. The Gen 9 countermodels become
   ready tests of N inputs, and the remaining question is purely evidential. (G9R-A-06)
3. **Chamber part law (I03).** N can state exactly what is missing: a holder that is open and internally connected.
   N's sandwich makes the consequences predictable, including that bounded route questions would need an internal
   distance bound. (G9R-A-20)
4. **Diagnosis as hitting sets (H07).** With N's supports in place the dual statement costs one definition and would
   improve the scope report when no single added premise is essential. (G9R-A-17)
5. **Premise classification (H03).** Gen 9 proposed labelling conclusions that rest on exhaustiveness or bivalence; N's
   `Clause.Horn` and scope report make that a tagging exercise. (G9R-A-15)
6. **Rebuilt versus preserved (I01, I09).** N's conservativity-iff-coverage theorem turns the Owner's test into a
   checkable statement for each later-book definition. (G9R-A-19)
7. **Port summaries (A10).** Named outstanding by Steward and Governor; proved here in Lean. (G9R-A-01)

## Possible deficiencies in N (for Owner adjudication)

These are proposals. None is a claimed error in an N theorem.

1. **No declaration between *point* and *open* in `Form.Pres`.** A holder known to be one communicating body with an
   unknown number of ports must be declared a point (fixing an identity and leaf count the evidence leaves open) or open
   (losing the through-route). Evidence: `Organization.Redescription.Joint.Atomic.single_not_joint` exhibits only the two
   extremes; MathTest09's `Ch_route_entailed` / `Ch_id_mixed` / `Ch_fibre_not_point` is a third case. N's Book II
   "Scope and limits" does leave "whether a joint is a bearer or a blob" to supplied meanings, so this may be judged a
   stated limit rather than a deficiency. (G9R-A-20)
2. **Junction declarations are outside the scope report.** `Cascade.askScoped` analyses polar, relational and supplied
   questions and returns `notOffered` otherwise; candidate lists, organization and laws are "the model, not premises"
   (Book II §9.5). The declarations MathTest09 identified as the decisive premises of a join (point, closed boundary)
   are therefore never reported as what an answer rests on. I did not test this on an N input. (G9R-A-06)
3. **Glue by shared numbering.** `Form.Pres.glue` takes identity of interface referents as given by one numbering
   (stated as a convention). The Owner's MathTest09 direction asked specifically that an entry point which "hands the old
   theorem a ready-made shared bearer" be treated as not doing the work. N is honest about the convention; it offers no
   construct for an interface whose identification is itself open. (G9R-A-06, G9R-A-19)
4. **Status monotone in the question is unnamed.** The trace law covers `κ ∘ q` only; implication between two yes/no
   questions has no lemma. Trivial, but MathTest05 found the same gap in the Gen 9 Book I and it is used constantly.
   (G9R-A-08)

## Limits of this evaluation

Correspondences between Gen 9 and N definitions were tested by reading both statements, not by proved translation, except
where a record says so. The transport of A12 to presentations (G9R-A-02) is argued, not proved. Gen 9 Lean results are
taken at the standing the recovery file reports (compiled against the inherited source, never accepted). Records H02–H10
were compared with `Cascade.Language.Horn`, `Inquiry.Resolution`, `Inquiry.Mention` and `PRIOR_ART.md`; the Gen 9
sources `MT08_*.lean` were not re-read in the original, only through the recovery file.
