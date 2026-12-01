---
id: G9R-B-07
title: Coarse attribution as a premise — lift-law choice, overlapping wholes, apparent joins
kind: open-question
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["work/1March06/lean_candidate/Coarse.lean:118-120", "work/1March07/closeout/RULING_VERIFICATION.md:128-141", "work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:105-150", "work/1March06/review/stage2/REVIEW_STAGE2_RF.md:102-135", "work/1March03/lean_proposed/CascadeGen9/Books/I/OneStep.lean:165-170,214-227", "work/1March04/lean_candidate/CascadeGen9/Books/I/Grain.lean", "work/1March04/deliverables/BOOK_I_CANDIDATE.md:147-162"]
recovery_records: [B-23, B-26, B-35, B-01]
n_evidence: [Organization.Lift.Ex, Organization.Lift.All, Organization.Lift.Cov, Organization.Lift.ex_compVia_iff, Organization.Lift.UnmetWitnesses.region_route_fabricated, Organization.Lift.tc_of_tc_lift, Organization.Lift.ConverseRoute.converse_not_symmetric, Cascade.Relational.zoom_exact_iff, Cascade.Relational.push_tc_exact_iff, Cascade.Abstraction.zoom_spurious_path, Cascade.Assembly.eqRep_iff_difunctional, Cascade.Assembly.setRep_always, Cascade.Assembly.order_exact_iff, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.ConstituencyCorrespondence, Cascade.Sufficiency.SuffOn]
recovery_lean: []
depends_on: [G9R-B-01]
importance: medium
---
## Historical observation (Gen 9)
Owner directive part 4. Steward results: for a function grain map `π : Cand → K`, `coarse_attributedOn_iff` (coarse attribution ⇔ inhabited ∧ covered ∧ candidates ⊆ π⁻¹{k}); `two_stage_iff`; `whole_settled_parts_open`; `coarse_transfer`. Overlap: `WithinOn R`, `overlap_two_wholes`, `no_function_represents_overlap`. Routes: `route_projects`; `join_of_witness` (shared witness or a fine internal route suffices to realize a coarse join); counterexample `projected_join` (two fine contacts with one coarse label: a coarse route with no fine route, refuting the inherited `RoutesLift`). From 1March03: the same fine record gives different coarse steps under the existential lift law and under `ProjAll` (`lift_law_choice_matters`); direction controls. Open at Gen 9 end: "No transfer theorem consumes `WithinOn` as the premise of a next inference"; a relational coarse setting with exclusive attribution not constructed; `join_of_witness` only sufficient; `route_projects` produces possibly spurious coarse self-routes; the reviewer's candidate-duplication rival (splitting a shared candidate into `(c, w)` pairs flips Entailed/Mixed on fine queries) unaddressed; a "directional entry-to-exit premise remains open".

## Present assessment against Version N (2026-12-01)
Established in N, generally in exact (iff) form where Gen 9 had sufficiency:
* lift-law choice: four lifts `Ex / All / Cov / Matching` with their non-implications; "which lift a record means is a supplied reading" (Book II §4.1) — Gen 9's `lift_law_choice_matters` with two more lifts and Hall's criterion;
* apparent join: `Organization.Lift.ex_compVia_iff` (the meeting theorem: a composite of some-pair facts holds iff the middle witnesses meet) is the *necessary and sufficient* form of `join_of_witness`; `region_route_fabricated`, `Cascade.Abstraction.zoom_spurious_path` are `projected_join`; exactness under internal connectivity is `tc_of_tc_lift` and, for maps, `Cascade.Relational.zoom_exact_iff` (exact converse) and `push_tc_exact_iff`;
* overlap needs a relation: `Cascade.Assembly.eqRep_iff_difunctional` (single-valued readouts represent exactly the difunctional compatibilities) with `setRep_always` — the general theorem behind `no_function_represents_overlap`; Book II ch. 3 cell organizations carry overlap;
* whole settled / constituent open: `coref_certain_bearer_open` and constituency questions over a supplier;
* descent between grains = determination: `Cascade.Sufficiency.SuffOn`, views (Book I §6.1).
Differences: N has no "attribution setting" object that is closed under coarsening (Gen 9 `coarsen S π`); coarse attribution in N is a question with a constituency atom. I regard that as a difference of packaging, not of content.

## Residual question and next discriminator
(1) A second inference that *consumes* overlap: in N, is there a theorem of the form "from determined 'd is a constituent of whole A' and a constraint indexed by wholes, conclude a determined answer about d" where d may also be a constituent of an overlapping whole? Mechanically this is just evaluation over the family, so the open part is only Gen 9's π-invariance discipline: a law indexed by wholes must not read which constituent. A lemma "a formula whose structural atoms are constituency atoms of wholes ⊇ A cannot distinguish constituents of A" would state it; nearest N material is the constituency theorem under `Cascade.ConstituencyCorrespondence`. (2) Candidate-duplication rival: does splitting a bearer that lies in two wholes into two tokens change answers? In N this is technical/09 §9.4 item 1 ("are candidate bearers blobs?") and the alias encoding countermodel; unresolved there too. (3) Directional refinement (N §9.4 item 5) coincides with Gen 9's "directional entry-to-exit premise"; open in both. (4) Spurious coarse self-routes from internal steps: check whether `Organization.Lift.onRegions` excludes `U = U` steps; if not, N's `tc_of_tc_lift` conclusion `∃ a ∈ U, ∃ c ∈ W, TransGen R a c` is still sound, so only a remark is needed.
