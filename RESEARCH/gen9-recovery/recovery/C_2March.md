# Gen 9 recovery — C: Book II "2March" line (membership, organization, orientation)

## Coverage note

All paths are relative to `/home/claude/gen9`. Abbreviations for the Lean trees:

- `L5/` = `work/2March05/lean_candidate/CascadeGen9/Books/` (candidate `2March05-I1`, the latest full tree in this portion)
- `L7/` = `work/2March07/lean_candidate_changed/CascadeGen9/Books/` (candidate `2March07-C1`, changed files only)
- `L8/` = `work/2March08/lean_candidate_changed/CascadeGen9/Books/` (candidate `2March08-C1`, changed files only)

**Read in full:** `series/2March/CURRENT_2March.md`; all commission, Owner-direction, Governor-ruling and assessment files under `commissions/2March01, 02, 07, 08` (the last quarter of `2March08/COMMISSION.md` §4 was cut off in my read); Owner hypothesis intake v12 entries D–P (`commissions/2March08/inputs/`); every STEWARD_ACCOUNT / CHECKPOINT (2March01 via `work/2March03/plans/basis/2March01/`, 02, 03, 05, 07, 08, 09); the Governor assessments of 2March02 and 2March03 carried in `work/2March03` and `work/2March04/plans/basis`; 2March01 evidence files; `work/2March04/review/STAGE2_REVIEW.md`; most of `work/2March05/review/STAGE2_REVIEW.md`; `work/2March05/closeout/RELATION_LEDGER.md`, seating plan, crosswalk, coverage proposals; 2March07 and 2March08 coverage proposals; `work/2March09/freeze/FREEZE_2M09_CLAIMS.md` and `probe/CrossOrgProbe.lean` (to line 330).

**Lean:** I extracted declaration statements (not proofs) from `Organization`, `Relations`, `Routes`, `Incidence`, `Redescription`, `Applicable`, `AdjConn` (Book II) and `Patterns`, `Lifting`, `Reach`, `Correspondence`, `Applicability`, `Layers` (Book I chapters created by this line). "Sorry-free" below rests on the Stewards' reported clean builds and axiom scans (standard axioms only); I did not build anything.

**Sampled:** 2March04 stage-1 reviewer answers (first 140 lines); 2March09 E3 evaluation and probe review (headings and key lines); `work/2March02/D1_APPLICATIONS.md` (location/metric lines only).

**Skipped:** draw JSON, originals and readings (case narratives and exposure ledgers); the T-0001…T-0003 PLAN/proposal JSON (governance transcriptions of findings recorded here); build logs, axiom dumps, statement dumps; case modules (`Cases/*.lean`) except what the accounts say abstractly; 2March01/02/03 review files other than as summarized in the accounts; review directories for 2March07 and 2March08 are not present in the folder.

**Not in the folder:** commissions for 2March03, 04, 05, 09 (known only through accounts); 2March06 never executed; the 1March08 `Orders`/`OrderUse` bytes needed to reassemble `2March08-C1` (`work/2March09/STEWARD_ACCOUNT.md:71-73`).

**Standing at Gen 9 end (applies to every Lean result below):** nothing from this line was ever seated in `lean/`, enacted in the register, or released. 2March01–03 and 2March07 were Governor-accepted "at bounded theorem/discovery scope"; 2March05 was assessed at bounded scope; 2March08's proposed findings were rejected by the Owner before adjudication (`work/2March09/freeze/FREEZE_2M09_CLAIMS.md:96-97`); 2March09 returned with no recorded assessment.

---

## Records

### C-01. Fixed membership does not determine organization
- kind: lean-result
- origin: Owner question (2026-11-18), Governor formulation ladder, Steward proof (2March01)
- sources: `commissions/2March01/authority/OWNER_DIRECTION.md:7-13`; `commissions/2March01/GOVERNOR_SELECTION.md:5-27`; `L5/II/Organization.lean:98-128, 147-149`; `commissions/2March02/GOVERNOR_RULING.md:12`
- books: II (uses Book I `Determination.DeterminesOn`)
- statement: `OrgFrame σ B` has `mem : σ → B → Prop`, `rel : σ → B → B → Prop` (accounts σ, bearers B, one whole per frame, relation uninterpreted). `FixedMembership F M := ∀ s, F s → mem s = M`. Theorem `rel_not_determined_of_split`: if F has fixed membership and accounts s₁, s₂ ∈ F with `rel s₁ a b` and `¬ rel s₂ a b`, then `MixedAnswers F (Rel a b) ∧ ¬ DeterminesOn F mem (Rel a b)`. Co-membership of named members is entailed (`comember_entailed`).
- evidence/status: proved in Lean, Governor-accepted (finding 1); unseated.
- why it may matter: the base separation of membership from organization; every later Book II result presupposes it.
- importance: medium (simple, foundational)

### C-02. A membership-only record removes all accounts or none; general Book I factorization never placed
- kind: lean-result + dependency-unestablished
- origin: Steward (2March01, 2026-11-18); Book I placement ruled prospective by Governor
- sources: `L5/II/Organization.lean:155-190, 254-266`; `work/2March01/evidence/SOURCE_CHECK.md:9`; `commissions/2March02/GOVERNOR_RULING.md:13`; `commissions/2March02/COMMISSION.md:61-66`
- books: II (specialization), I (general form)
- statement: (a) `membership_record_all_or_none`: for `g : (B → Prop) → Prop`, on a fixed-membership family, `qualify F (fun s => g (mem s)) = F ∨ Inconsistent (qualify F …)`. (b) `membership_record_keeps_mixed`: a mixed `Rel a b` stays mixed or the family becomes inconsistent. (c) `settling_record_not_membership_only`: if `Rel a b` is mixed on F and entailed on `qualify F q`, then `¬ ∃ g, ∀ s, F s → (q s ↔ g (mem s))`. General form, **stated but not proved**: a qualification that factors through an observation `obs` constant on the family keeps all or none of the family (natural home Book I `Records`; half exists as `Records.qualify_of_not_discriminates`).
- evidence/status: (a)–(c) proved in Lean, accepted. General Book I theorem: queued (common queue item 28), never proved in this line.
- why it may matter: the general statement is a one-line Book I lemma that makes "a record that cannot discriminate cannot settle" reusable for any observation, not only membership.
- importance: medium

### C-03. "One connection warranted, organization open" is a packaging lemma; the reading law can be satisfied trivially
- kind: limitation (with lean-result)
- origin: Steward + reviewer stage 2 (findings M1, M2), 2026-11-18; Governor ruling
- sources: `L5/II/Organization.lean:123-128, 214-252`; `work/2March03/plans/basis/2March01/STEWARD_ACCOUNT.md:108`; `commissions/2March02/GOVERNOR_RULING.md:14, 24`
- books: II
- statement: `Warrants F q a b := ∀ s, F s → q s → rel s a b`. `settles_one_leaves_open`: fixed membership, `Warrants F q a b`, and two accounts in `qualify F q` differing on `rel c d` give `Entailed (qualify F q) (Rel a b) ∧ MixedAnswers (qualify F q) (Rel c d) ∧ FixedMembership (qualify F q) M ∧ rel s₁ ≠ rel s₂`. Taking `q := Rel a b` satisfies `Warrants` trivially, so the theorem carries no inference from a record; the first reviewed version had the record as the relation's own field (M1) and the headline theorem repackaged its premises (M2).
- evidence/status: proved; accepted only as a conditional on an externally warranted reading law. A case control shows the same observation leaves the link mixed without the law.
- why it may matter: recurring failure pattern in this line (see C-21, C-33): a premise that is extensionally the query. Any successor formulation of "record warrants a link" needs the observation typed separately from the relation.
- importance: medium

### C-04. Route through a shared bearer; members-only version and `routeVia_trans`
- kind: lean-result (dependency later discharged in an unseated chapter)
- origin: Steward (2March01); discharged by Steward (2March04)
- sources: `L5/II/Organization.lean:291-320`; `work/2March01/evidence/SOURCE_CHECK.md:15-16`; `L5/I/Reach.lean:89-104`; `L5/II/Incidence.lean:400-403`; `work/2March05/closeout/RELATION_LEDGER.md:33, 36`
- books: I (generic), II (use)
- statement: `RouteConnected s S := ∀ x y ∈ S, x ≠ y → Route (Connected (rel s)) x y`. `route_of_overlap`: if S, T are route-connected in account s and share m, then for a ∈ S, b ∈ T: `a = b ∨ Route (Connected (rel s)) a b` (routes may leave the member set). Members-only form: Book I `Reach.routeVia_trans : RouteVia r I a m → RouteVia r I m b → m ∈ I → RouteVia r I a b`; `Reach.routeVia_of_shared`: `LocallyConnected r S`, `LocallyConnected r T`, m ∈ S ∩ T, a ∈ S, b ∈ T ⇒ `a = b ∨ RouteVia r (S ∪ T) a b`; Book II `routeVia_through_shared_member` for two locally connected wholes sharing a member. Control `global_not_local`: whole-account connectedness does not give local connectedness of a whole.
- evidence/status: all proved in Lean in `2March04-I1`/`2March05-I1`; `Reach` is a proposed, unseated Book I chapter. `route_of_overlap` itself is Book I-statable and was left in Book II "pending placement".
- why it may matter: overlap is the first positive source of connection; the internal-connectedness premise is the exact extra structure.
- importance: medium

### C-05. Open question: does a route through a shared bearer plus a collective law support joint attribution?
- kind: open-question
- origin: Steward (2March01 "exact next inference"), 2026-11-18
- sources: `work/2March03/plans/basis/2March01/STEWARD_ACCOUNT.md:89-91`
- books: I–II (Book I `Attribution.CollectiveLawHoldsAt`)
- statement: Given an organizational route between two event sites through a shared bearer m (entailed across the family), and a collective law at m as a premise, is joint attribution of the two events to m supported? Which record would make that attribution differ between rival accounts? Noted obstacle: a route entailed in every account cannot discriminate among the accounts.
- evidence/status: never taken up.
- why it may matter: the only stated bridge in this line from Book II organization back to Book I attribution.
- importance: medium

### C-06. Matching branch (Hall), three grades of pairing, joint matching compatibility — never executed
- kind: later-book-intention / conjecture
- origin: Owner (opening direction, 2026-11-18); queue items 16, 19 (origin of queue wording: unclear, common queue); Governor commission §6
- sources: `commissions/2March01/authority/OWNER_DIRECTION.md:13`; `commissions/2March01/basis/RESEARCH_QUEUE_EXCERPT.md:6-8`; `commissions/2March01/COMMISSION.md:114-122`
- books: II
- statement: For two position sets with a one-to-one constraint, distinguish (i) an admissible pair under local constraints, (ii) a pair occurring in some compatible complete arrangement, (iii) a pair occurring in every compatible complete arrangement, with arrangements account-indexed. Item 19 claim (stated, no proof in this portion): a graph pooled from individually possible pairings can admit a complete matching that no compatible account supports. Hall's theorem to be used only if its finite premises are present.
- evidence/status: no draw in this line supplied positions with a one-to-one constraint; the branch was never developed. The "traced pair" and Hall material named in my assignment do not appear in the files I read beyond these statements. The pooled-matching claim has the same shape as proved pooling controls (C-10, C-13) and is very likely provable by a 2-account example, but it is not proved here.
- why it may matter: a concrete unexecuted Owner proposal with a clear first theorem and counterexample.
- importance: medium

### C-07. Orientation relative to an organizational reference; position vs location — never executed
- kind: later-book-intention
- origin: Owner (2026-11-18); queue items 20, 5
- sources: `commissions/2March01/authority/OWNER_DIRECTION.md:13`; `commissions/2March01/basis/RESEARCH_QUEUE_EXCERPT.md:9-10`; `commissions/2March01/COMMISSION.md:124-126`
- books: II (orientation), III (history as evidence of orientation, item 5)
- statement: Orientation = how a participant is situated relative to a specified reference inside a known whole; "position" is the slot, "location" is actual-house placement. Question: does an established connection fix any aspect of orientation relative to the reference? Item 5: history as evidence of orientation, dependent on item 20.
- evidence/status: not started; the series title carries "orientation" but no orientation mathematics exists in this portion.
- why it may matter: the 2March09 draw repeatedly needed sidedness and directional relations (C-41), which is where this would be used.
- importance: medium

### C-08. Representation adequacy: Governor's incidence criterion and the "genuine witness" sentinel
- kind: lean-result + limitation
- origin: Governor (criterion, 2026-11-18); Steward (formalization); reviewer C (blocking finding)
- sources: `commissions/2March02/GOVERNOR_RULING.md:31-36`; `commissions/2March02/COMMISSION.md:131-143`; `L5/II/Relations.lean:658-739`; `work/2March02/STEWARD_ACCOUNT.md:194-210`
- books: II (reading of Book I `DeterminesOn`)
- statement: Criterion: incidence becomes live only after two richer organizations agree on all represented memberships and bearer relations but differ on the intended query or on the effect of an admissible record/operation. Lean: `BearerAdequate G π ψ := DeterminesOn G π ψ`; `bearerAdequate_iff_key : … ↔ ∃ φ, ∀ r, G r → (ψ r ↔ φ (π r))`; `GenuineWitness G π π' ψ r₁ r₂ := (∃ f, ∀ r, G r → π r = f (π' r)) ∧ G r₁ ∧ G r₂ ∧ π' r₁ = π' r₂ ∧ ψ r₁ ∧ ¬ ψ r₂`; `GenuineWitness.not_adequate`. Limitation `genuineWitness_self`: with π' = π every disagreeing pair is a "genuine witness", so the declared finer description must be argued. Failed use: a first witness classification was vacuous because π' = π, its alternative contradicted an observation, and the query was a thresholded metric.
- evidence/status: Lean proved; accepted as a test framework only. Across 10 + 5 + 5 + 4 drawn records no genuine witness was found.
- why it may matter: a precise, reusable test for "the representation has collapsed a distinction", with the known trap documented.
- importance: medium

### C-09. Location trigger and the metric-observation question (location/metric work held)
- kind: open-question / later-book-intention
- origin: Owner direction (boundary note and trigger, 2026-11-18); Steward nearest question; Governor held it
- sources: `commissions/2March02/authority/OWNER_DIRECTION.md:9-14`; `commissions/2March02/COMMISSION.md:34-38`; `work/2March02/STEWARD_ACCOUNT.md:282-292`; `work/2March03/plans/basis/2March02/GOVERNOR_ASSESSMENT_2March02.md:14, 37-39`; `work/2March02/D1_APPLICATIONS.md:136-141`
- books: II (position, item 20) or III/IV (bearer quantity) — undecided
- statement: When location or relative position becomes consequential, test whether location evidence distinguishes organizational accounts with identical bearer-level descriptions; compare identified interfaces, finer bearer grain and other least structure. Observed: the trigger fired in 7 of 10 records, and each deciding distinction was either available at a finer existing bearer description or was an observed metric compared with a stipulated threshold. Nearest question: how can a warranted metric observation qualify complete organization accounts — (a) a thresholded named relation derived through a stated "band law", or (b) a metric position/orientation structure or a bearer quantity? Any witness test must use the record-qualified family and a non-vacuous finer description.
- evidence/status: Governor declined to open it ("does not choose incidence, a metric structure, or a later-book quantity account in advance"); never commissioned. 2March09 again found metric/directional relations uncovered by every rival (C-41).
- why it may matter: the most frequently recurring unmet need in the drawn evidence.
- importance: high

### C-10. Organizational law (pattern) layer and the five controls
- kind: lean-result
- origin: Steward (2March02, 2026-11-18); reviewer A blocking repair; renamed under Owner's prospective pattern/matching language (2March04)
- sources: `L5/I/Patterns.lean:87-172`; `L5/II/Relations.lean:98-187, 336-427`; `work/2March02/STEWARD_ACCOUNT.md:79-133, 215-217`; `work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:31`
- books: I (`Patterns`, formerly `Laws`), II (`Relations`)
- statement: Book I: `MatchesOn F L := ∀ s, F s → L s` (formerly `LawOn`); `entailed_of_pattern`, `possible_of_pattern`, `conditional_entailed` (if `∀ s ∈ F, L s → P s → Q s` and `Entailed F P` then `Entailed F (L → Q)`), `entailed_on_matching`, `pattern_record_inconsistent`, `record_excluded_inhabited`. Book II: `RelFrame σ B ι` (named relations); per-account patterns `Composes n₁ n₂ n₃`, `Excludes`, `Functional`, `Converse`. Controls on one 5-account grain: no-pattern (antecedents entailed, third relation mixed); pattern-bearing (entailed, and `pattern_not_query`: the matching family differs from the family qualified by the query); open organization; mixed pattern (only `K → n₃ a c` entailed); inconsistency vs inhabited exclusion. Reviewer A's blocking finding on the first draft: in the controls the law was extensionally equal to the query.
- evidence/status: proved in Lean, accepted (2March02 assessment items 1–3); unseated. Owner's direction renamed "law" to "pattern/matching"; a law, a query and a reading have the same type and differ only in role and warrant.
- why it may matter: the reusable inference layer for any relational Book II; role-not-type distinction is a design constraint on a successor.
- importance: medium

### C-11. Joint profile is an adequate summary; pooled relations are not; settled edges miss varying witnesses
- kind: lean-result + counterexample
- origin: Steward (2March02)
- sources: `L5/II/Relations.lean:189-247, 436-480, 512-522`
- books: II (calls Book I `Summaries.Adequate`, pinned `Cascade.Grain.hide_*_iff`)
- statement: `profile s := (mem s, fun n => rel n s)`; `JointSummary F := profile '' F` is adequate for entailed/excluded/mixed/inconsistent of every profile query. Counterexamples: (i) `pooled_premises_false_conclusion`: two accounts, `Composes` in both, pooled relation contains `n₁ a b` and `n₂ b c`, yet `n₃ a c` is excluded because no account holds both premises; (ii) `pooled_not_adequate`: families `{some true, some false}` and `{none}` have equal pooled relations for every name and match the pattern, `n₃ a c` is entailed on the second and not the first, so `¬ Adequate univ PooledSummary`; (iii) `common_hides_varying_witness`: `n₃ a c` entailed through a per-account intermediate while no m has both edges common to the family.
- evidence/status: proved, accepted.
- why it may matter: exact statement of the joint-account discipline; (iii) is the ∀∃ vs ∃∀ phenomenon that recurs in C-13, C-27, C-31.
- importance: medium

### C-12. Five kinds of information change kept apart
- kind: lean-result + counterexample
- origin: Governor commission requirement; Steward (2March02/03)
- sources: `commissions/2March02/COMMISSION.md:119-129`; `L5/II/Relations.lean:536-656, 789-802`; `L5/I/Patterns.lean:138-160`; `work/2March03/STEWARD_ACCOUNT.md:55-60` (file lines 16-21)
- books: I–II
- statement: adding a record, withdrawing a record, reinterpreting through a changed reading, expanding the register (`Extends R R' e`), and changing vocabulary/grain (`merge`, `coarsen`). Controls: `withdrawal_control` (pattern stays when the record goes), `register_expansion_control`, `merge_breaks_functional` (merging two names destroys functionality), `coarsen_breaks_composes` and `coarse_apparent_join` (coarsening bearers breaks composition and creates an apparent join). `reinterpret_eq_sem`: `Reading`/`reinterpret` equals the 1March06 `Revision.Pres.sem` of a one-token presentation.
- evidence/status: proved; accepted.
- why it may matter: patterns such as functionality and composition are grain- and vocabulary-relative; the controls are ready-made tests for any redescription theory.
- importance: low–medium

### C-13. Routes over possible accounts: account–route pairs, three quantifier orders, joint realizability
- kind: lean-result + counterexample
- origin: Steward (2March03, 2026-11-19)
- sources: `L5/I/Lifting.lean:109-262, 469-490`; `work/2March03/STEWARD_ACCOUNT.md:107-128` (file lines 68-89); `work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:11`
- books: I (`Lifting`, proposed chapter)
- statement: `RoutePairs F acc a b ⊆ W × List B` (account with its intermediate list). `PossibleRoute ↔ RoutePairs nonempty`; `EveryRoute ↔ F inhabited ∧ every account has some pair`; `ParticularRoute ↔ ∃ ms, F inhabited ∧ ∀ w ∈ F, (w, ms) ∈ RoutePairs`. `empty_family`: on an empty family all three fail while the unguarded universal holds. `JointlyDominated F acc := ∀ w₁ w₂ ∈ F, ∃ w ∈ F, acc w₁ ≤ acc w ∧ acc w₂ ≤ acc w`; `possibleRoute_of_pooled`: under it a route in the pooled relation is a possible route. Counterexample `legs_in_different_accounts` / `split_not_dominated`: three coarse legs each possible, a pooled fine route exists, no account has the coarse route or the fine route. Records: `pairs_qualify`; `RecordReach obs acc F` (each account's record value with its reachability relation) is adequate for possible/every route after any record value; bare reachability is not (`reach_not_adequate_after_record`).
- evidence/status: proved; assessed at theorem scope. Review residual: prose said pooled route is possible "only under" `JointlyDominated` — it is sufficient, not shown necessary (`work/2March04/review/STAGE2_REVIEW.md:205`).
- why it may matter: `JointlyDominated` (directedness of the family under edge inclusion) is a clean sufficient condition; whether a weaker exact condition exists is open.
- importance: medium

### C-14. Lifting a coarse route: `FiberConnected` works in one account, fails for directed relations; no intermediate premise found
- kind: lean-result + open-question
- origin: Steward (2March03); routes reviewer (join-chain equivalence); Governor named the next question
- sources: `L5/I/Lifting.lean:278-385, 496-515`; `L5/II/Routes.lean:173-241`; `work/2March03/STEWARD_ACCOUNT.md:274-279` (file lines 235-240); `work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:13, 35`
- books: I (lifting), II (named relations)
- statement: `lift_of_fiberConnected`: if `Cascade.Coarsening.FiberConnected π s` and `TransGen (Relation.Map s π π) A A'` then `Relation.Map (ReflTransGen s) π π A A'` (some members of the end wholes are joined, not preselected endpoints). Family forms `possible_lift`, `every_lift` require the premise in the same account as the coarse route. Counterexamples: `second_join_obstructs` (within one account the second join is the first obstruction); `borrowed_link`; `lift_every_not_particular`; `membership_not_lift` (co-membership entailed, coarse route exists, premise fails, no fine route). Stated limitation: `FiberConnected` is never satisfiable for a directed relation on a two-member whole. `JoinChain s x js y` and `route_iff_joinChain : Route s x y ↔ ∃ js, JoinChain s x js y` — a join chain is exactly a decomposition of a route, not a weaker premise. Governor note: `GrainJoinChain` lets a path between contacts leave and re-enter a whole.
- **Open question (Steward and Governor):** is there a lifting premise that is a property of the relation (not of one route), weaker than global fiber connectivity and stronger than restating the route — e.g. per-whole directional entry-to-exit reachability?
- evidence/status: theorems proved; the entry-to-exit premise was never formulated. 2March04 was meant to test it; its return instead developed `Reach`/`Incidence` (no steward account for 2March04 in the folder).
- why it may matter: the exact missing hypothesis for coarse-to-fine route inference with directed relations.
- importance: high

### C-15. Adjacency as "direct relation with no registered intermediate": definition defeated; corrected reading is "bridge step"
- kind: failed-formulation + counterexample + conjecture
- origin: Steward (2March03 definition); reviewer R2 (2March04 defeat); Steward (2March05 withdrawal of interpretation)
- sources: `L5/II/Routes.lean:110-137, 234-241`; `work/2March04/review/STAGE2_REVIEW.md:83-92`; `L5/II/Incidence.lean:444-453, 641-665`; `work/2March05/closeout/RELATION_LEDGER.md:31`; `work/2March05/STEWARD_ACCOUNT.md:71`
- books: II (generic relation part is Book I-statable)
- statement: 2March03: `AdjacencyCandidate n s a b := a ≠ b ∧ rel n s a b ∧ ¬ ∃ m ≠ a, b, Route a m ∧ Route m b`. **Counterexample:** on the undirected path 0—1—2, `g 0 1` holds but the candidate fails (m = 2: 0→1→2 then 2→1 passes through the end 1). Corrected reading `AdjUnmediated g x y := x ≠ y ∧ g x y ∧ ¬ ∃ m ≠ x, y, RouteVia g {z | z ≠ x ∧ z ≠ y} x m ∧ RouteVia g {…} m y`; `adjUnmediated_of_adjacencyCandidate`; `prim_mediated` (a primitive step that is mediated); `expansion_adds_intermediate` (register growth adds an intermediate). Under a self-composing relation the direct relation equals routes and the candidate fails wherever a mediated route exists.
- **Unproved informal claims:** (1) in an undirected grammar `AdjUnmediated` holds exactly for bridge steps (edges on no cycle); (2) the 2March03 form fails for "almost every" step of a symmetric grammar. **Missing theorem:** a formal link between "no registered intermediate" and Book I `Register.RegisterExhaustive`.
- evidence/status: counterexample proved (`candidate_defeated_by_endpoint_detour`); interpretation withdrawn; declaration retained as historical. Also unstable under a split (`unmediated_not_stable`, C-28).
- why it may matter: shows that "nothing in between" is register-, grain- and grammar-relative and is not ordinary adjacency; the bridge characterization is an easy lemma to prove or refute.
- importance: medium

### C-16. Two-sorted organizational account and the projection theorems
- kind: lean-result
- origin: Steward (2March04, 2026-11-19); "the Owner's field" of relations cited in the module header (Owner wording not in my portion)
- sources: `L5/II/Incidence.lean:11-28, 121-131, 146-209, 274-299`; `L5/I/Reach.lean:284-381`
- books: II (`Incidence`), I (`Reach` projection)
- statement: `OrgAccount M W` with `mem : M → W → Prop`, `sub : W → W → Prop` (immediate subwhole), ordered primitive links `lmm`, `lww`, `lmw`. Route grammars on `M ⊕ W`: `inc` (membership as an undirected two-sorted step, `Reach.incStep`), `links`, `nest`. Book I: `route_inl_inl_iff : Route (incStep I) (inl a) (inl b) ↔ Route (CoIn I) a b`; `route_inr_inr_iff : … ↔ Route (ShareIn I) x y`; `route_inl_inr_iff : … ↔ ∃ b, ReflTransGen (CoIn I) a b ∧ I b y`. Book II: `members_route_iff`, `wholes_route_iff`, `coMem_iff_two_step`, `not_inc_members`, `not_inc_wholes`, `directlyConnected_inc_iff`. Explicit note: this incidence is part–whole membership, **not** the deferred interface incidence (ends, contacts, sides).
- evidence/status: proved; discovery-stage, unseated. `route_inl_inr_iff` and `coIn_iff_two_step` have no consumer.
- why it may matter: the cleanest general result of the line — incidence routes are exactly routes of the co-membership / overlap projections; a natural core for a hypergraph/higraph Book II.
- importance: high

### C-17. Relation ledger: which organizational readings collapse, coincide under a pattern, or separate
- kind: lean-result + counterexample
- origin: Steward (2March04/05)
- sources: `work/2March05/closeout/RELATION_LEDGER.md:12-52`; `L5/II/Incidence.lean:212-269, 553-627, 686-816`
- books: II
- statement: Collapses (definitional): containment = membership flipped; "adjacent by shared member" = `Overlap`; "adjacent by co-membership" = `CoMem`; one-step route = the grammar's step. Under `NestClosed` (membership inherited upward) immediate and inherited membership / co-membership / overlap coincide. `LinkFromCoMem`, `LinkWithinWhole` make co-membership imply / be implied by a member link. Matrix account `Z` (members a–h, wholes W1–W7) witnesses every independence: co-members unlinked and disconnected by links; linked non-co-members; overlapping wholes disconnected in the whole-link grammar; disjoint wholes linked; connected but not directly. `inherited_not_immediate`, `empty_shared_sub` (a shared subwhole with no members gives no overlap), `overlap_without_sharedSub`, `nest_adds_route`. The pair (grammar, reading) decides each cell: "overlapping yet disconnected" is impossible for immediate overlap in the incidence grammar, possible for inherited overlap until nesting is a route level, possible in the link grammar.
- evidence/status: proved. No theorem compares the link grammar with the incidence grammar (reviewer R1).
- why it may matter: a tested inventory of candidate primitive/derived relations for the new Book II, with the independence witnesses already built.
- importance: medium

### C-18. Two shared members: robustness and identity under "two members lie together in at most one whole"
- kind: lean-result + generalization-lead
- origin: Steward; reviewer stage 1 (independent derivation and the nesting incoherence)
- sources: `L5/II/Incidence.lean:161-178, 239-253, 789-800`; `work/2March04/review/STAGE1_ANSWER.md:110-130`; `work/2March04/review/STAGE2_REVIEW.md:173-174`
- books: II
- statement: `Overlap2 w w' := ∃ a ≠ b, a, b ∈ w ∩ w'`. `overlap2_robust`: for any x there is a shared member ≠ x. `PairDetermines := ∀ a ≠ b, a, b ∈ w → a, b ∈ w' → w = w'` (the partial-linear-space axiom); `eq_of_overlap2`: under it `Overlap2 w w' → w = w'`; one shared member gives no such conclusion (`one_shared_distinct_under_pattern`). Reviewer: under transitive (inherited) membership any subwhole with two members violates `PairDetermines`, so the rule is coherent only with immediate membership; a control for this was requested and not added. "Withdrawal" is not modelled as an account change (three readings: delete a membership fact, delete the member, pass to a sub-account).
- evidence/status: proved; the nesting control and a withdrawal operation are missing.
- why it may matter: an identity criterion for wholes from membership alone — relevant to the Owner's concern about identifying candidates across accounts (C-36).
- importance: medium

### C-19. Disconnection versus "no known route": cut is exact, completeness is sufficient and not necessary
- kind: lean-result + counterexample
- origin: Steward (2March04); reviewer R3 (correction of necessity claim)
- sources: `L5/I/Reach.lean:131-257, 407-432`; `work/2March04/review/STAGE2_REVIEW.md:94-106`; `work/2March05/closeout/RELATION_LEDGER.md:37-38`
- books: I (`Reach`)
- statement: `Linked r := ReflTransGen (Connected r)` (an equivalence). `not_linked_iff_cut : ¬ Linked r a b ↔ ∃ S, Closed (Connected r) S ∧ a ∈ S ∧ b ∉ S`. Record `k` vs account `r`: `Sound k r := k ≤ r`, `Complete k r := r ≤ k`; `route_of_known` (soundness), `no_route_of_complete`. `excluded_linked_iff_cuts : Excluded F (fun w => Linked (acc w) a b) ↔ F inhabited ∧ ∀ w ∈ F, ∃ cut`. Counterexamples: `unknown_not_disconnected` (sound empty record, route exists); `incomplete_record_no_route` (record missing a link yet no route in the account — completeness is not necessary); `no_known_route_mixed`.
- evidence/status: proved; first prose claimed "'no route' needs completeness", corrected.
- why it may matter: the exact premise an "excluded route" verdict needs; applies to any absence claim.
- importance: medium

### C-20. Reviewer-identified gaps in the route/connectedness layer
- kind: dependency-unestablished
- origin: reviewer (2March04 stage 1 and 2), 2026-11-19
- sources: `work/2March04/review/STAGE2_REVIEW.md:142-155, 171-173, 189-191`; `work/2March04/review/STAGE1_ANSWER.md:34-41`
- books: I–II
- statement: (1) Only weak connectivity is defined (`Conn` = `ReflTransGen` of the symmetrized step); strong connectivity (mutual reachability) has no definition. (2) Loop erasure (`path_within`) is about `SimpleGraph.Walk`; the project's routes are `Relation.TransGen`; there is no bridge lemma, and `SimpleGraph` cannot carry directed grammars. (3) Not covered: when does a route among wholes give a route between particular members if a whole-route step is an explicit whole link not realized by member links. (4) Not covered: the mereological "external connection" reading (linked or induced-linked, and not overlapping) and "induced adjacency" (some member of W linked to some member of V). (5) A stronger erasure example: distinct ends a—x—c with a pendant vertex on x; no path visits the pendant.
- evidence/status: all open at Gen 9 end (external contact reappears as rival C, C-39).
- why it may matter: concrete missing lemmas/definitions for a directed route theory.
- importance: low–medium

### C-21. Failure pattern in case models: the premise is the query (converse of a one-way record; closure premise)
- kind: failed-formulation
- origin: reviewer (2March04 B1, B2, R4, R5); repairs by Steward
- sources: `work/2March04/review/STAGE2_REVIEW.md:26-58, 108-133`; `work/2March05/closeout/RELATION_LEDGER.md:47-49`; `work/2March05/STEWARD_ACCOUNT.md:69`
- books: II (method)
- statement: Abstractly: (a) a record states `A → B` ("sounds together only if linked"); the observation is ¬A; concluding ¬B needs the converse plus a functioning-component premise, and the family must contain the rival "B true, A false for another cause". Repaired result: link excluded only with the converse bridge and the extra premise; mixed with either alone. (b) An "envelope closed" premise equal to the negated route query; repaired as a cut premise strictly stronger than the negated query (`cut_strictly_stronger`). (c) Two rival accounts encoded identically (`cap || trap`) so the discriminating question could not be asked. (d) A link relation false in every account, making an "excluded" verdict true by construction. Exact route characterization adopted from the reviewer's probe: route ↔ `cap ∨ trap ∨ (crack ∧ cavB)`.
- evidence/status: repaired in `2March05-I1` cases.
- why it may matter: a checklist of how a formal case can silently encode its conclusion; relevant to evaluating Version N cases.
- importance: low–medium

### C-22. Correspondence between accounts under two choices of distinctions: four-status transfer
- kind: lean-result
- origin: Owner proposal and approval of 2026-11-18 (cited in the queue-entry text; the Owner document itself is in `commissions/2March05/authority/`, not in the folder); Steward (2March05)
- sources: `work/2March05/deliverables/QUEUE_INTAKE_AND_LIVE_STATE.md:38-45` (file lines of that deliverable); `L5/I/Correspondence.lean:116-135, 163-257`; `work/2March05/STEWARD_ACCOUNT.md:79-99`
- books: I (`Correspondence`)
- statement: Two account types A, B; `Rel : A → B → Prop` (may be partial, one-to-many, many-to-one; warrant external). `Covers Rel F G := ∀ a ∈ F, ∃ b ∈ G, Rel a b`; `CoveredBy` symmetric; `Agree Rel F G φ ψ := ∀ a ∈ F, b ∈ G, Rel a b → (φ a ↔ ψ b)`. **`status_of_related`:** `Covers`, `CoveredBy`, `Agree` ⇒ `(Inconsistent F ↔ Inconsistent G) ∧ (Entailed F φ ↔ Entailed G ψ) ∧ (Excluded …) ∧ (MixedAnswers …)`. Proof idea: apply inherited `Cascade.Grain.status_of_represented` to each projection of the span `{(a,b) | F a ∧ G b ∧ Rel a b}`. Graph case recovers the inherited theorem (`covers_graph_iff ↔ MapsTo`, `coveredBy_graph_iff ↔ SurjOn`). One-way: `entailed_of_entailed_coveredBy` (backward coverage, one-way implication, G inhabited); `possible_of_possible_covers`; `sound_of_covers`. Countermodels for each missing premise (`agreement_without_coverage`, `coverage_without_agreement`, `possible_needs_covers`, `entailed_needs_inhabited`, `sound_needs_inhabited`).
- evidence/status: proved; assessed at bounded theorem/discovery scope; unseated. Reviewer: premises stronger than needed in `sound_of_covers` (one-way implication suffices for two parts) and `possible_of_possible_covers` (coverage of the φ-witnesses suffices; proved in a probe, not adopted).
- why it may matter: the relational generalization of grain projection; base of C-23–C-32.
- importance: high

### C-23. Readability of a fine question on the coarse side = cofiber constancy
- kind: lean-result
- origin: Steward (2March05); reviewer agreed independently
- sources: `L5/I/Correspondence.lean:273-303, 438-440`; `work/2March05/review/STAGE2_REVIEW.md` (A.1 table row Q3, note A-N3)
- books: I
- statement: `Readable Rel F G q := ∃ Q, Agree Rel F G q Q`. `readable_iff_cofiber_constant : Readable Rel F G q ↔ ∀ a a' ∈ F, b ∈ G, Rel a b → Rel a' b → (q a ↔ q a')`. `no_reading_of_split`. Graph case = `Grain.Descends` (`readable_graph_iff_descends`). Control `coarse_settled_fine_mixed`. Vacuity: under the empty relation every question is readable.
- evidence/status: proved.
- why it may matter: exact criterion for when a coarse description can carry a fine question; used again for partial questions (C-30).
- importance: medium

### C-24. Records across a correspondence: commutation conditions; inexpressible record needs a split
- kind: lean-result + failed-formulation
- origin: Steward; reviewer rival P2/P3
- sources: `L5/I/Correspondence.lean:315-342, 510-545`; `work/2March05/review/STAGE2_REVIEW.md` (Rival 1; finding A-R3)
- books: I
- statement: `image Rel F := fun b => ∃ a ∈ F, Rel a b`. `image_qualify_le` (if `ι a → κ b` on related pairs then `image (qualify F ι) ≤ qualify (image F) κ`), `qualify_image_le` (converse condition), `image_qualify_comm` (per-pair `ι a ↔ κ b` ⇒ equality). **Failed control:** the first "unexpressed record" example used a bijective relation, where the record is expressible coarsely (take κ := the corresponding predicate). Correct form `unexpressed_record_loses`: one coarse account with two fine partners (damp, dry); for every coarse ι the two orders differ. Reviewer: the exact condition for `qualify_image_le` is "some ι-partner in F"; a merged-side countermodel is absent.
- evidence/status: proved after repair; exact family-relative conditions were later given in 1March08 `Orders` (outside my portion).
- why it may matter: inexpressibility of a record is a property of a split, not of a relation in general.
- importance: medium

### C-25. Subject correspondence and aggregation; warrant span — unbuilt
- kind: lean-result + open-question
- origin: Steward; reviewer A-R4, A-B1 (blocking), A-N1
- sources: `L5/I/Correspondence.lean:354-363, 398-414, 573-574`; `work/2March05/review/STAGE2_REVIEW.md` (A-B1, A-R4, Rival 3); `work/2March05/deliverables/CROSSWALK_2M05.md:17-19` (section "What remains unbuilt")
- books: I
- statement: `SubjAgree Sub hold hold' a b := ∀ s t, Sub a b s t → (hold a s ↔ hold' b t)` forces every corresponding part to agree; `SubjAgreeSome := ∀ s, hold a s ↔ ∃ t, Sub a b s t ∧ hold' b t` ("some part"). `distinction_variation`: with a bijective account relation and one coarse subject corresponding to two fine subjects, the fine question "is the cavity" has no coarse reading under `SubjAgree`; it has one under `SubjAgreeSome`. `same_name_not_same_subject`. The original blocking finding: the first "distinction variation" control contained no question and showed only that a stipulated relation is not one-to-one.
- **Unbuilt:** aggregations other than "some part" (reviewer suggested `SubjAgreeBy (agg : (T → Prop) → Prop)`); a warrant layer (span of distinct warrants) for `Rel`.
- evidence/status: theorems proved; extensions open.
- why it may matter: whole-to-part question transport needs an aggregation law; 2March09 found a real need for additive aggregation of a conserved quantity (C-35).
- importance: medium

### C-26. Account variation and distinction variation are separate freedoms
- kind: lean-result
- origin: Steward (2March05), after reviewer blocking finding
- sources: `L5/I/Correspondence.lean:374-414`; `work/2March05/STEWARD_ACCOUNT.md:20-24`
- books: I
- statement: Account variation at fixed distinctions: a record removes an account, mixed → entailed (`account_variation`). Distinction variation with accounts held fixed: bijective account relation, one coarse subject ↔ two fine subjects, a fine subject question with no coarse reading (`distinction_variation`). In Book II: `legs_in_two_accounts` is an account-variation fallacy (pooling); `merge_creates_direct` is pure distinction variation in one account.
- evidence/status: proved; controls labelled by freedom.
- why it may matter: precondition for the Owner's four account/distinction/route formulations (C-44).
- importance: medium

### C-27. Reachability and particular routes across a redescription
- kind: lean-result + counterexample + conjecture
- origin: Steward (2March05); reviewer probes P4, P5 and notes A-N5–N7
- sources: `L5/II/Redescription.lean:93-193, 279-330, 404-423`; `work/2March05/review/STAGE2_REVIEW.md` (Rival 2; A-R5; A-N5, A-N6, A-N7)
- books: II (step lemmas are Book I-statable)
- statement: `StepSound π s s' := ∀ x y, s x y → π x = π y ∨ s' (π x) (π y)`; `StepMaps := ∀ x y, s x y → s' (π x) (π y)`. `reach_projects`: `StepSound` and `Route s x y` ⇒ `ReflTransGen s' (π x) (π y)`. `every_reach_transfers`: per-pair vertex maps `π w v` step-sound on related pairs, endpoints mapped to X, Y, `CoveredBy`, G inhabited, `EveryRoute F acc x y` ⇒ `Entailed G (ReflTransGen (acc' v) X Y)`. `particular_transfers`: a **common** map with `StepMaps` carries a particular route to the mapped list. `every_lift_across`: coarse → fine needs `FiberConnected` inside each fine account. Counterexamples: `per_pair_maps_no_particular` (per-pair `StepMaps`, particular fine route, every coarse account reaches, no particular coarse route); `reach_without_particular` (coarse route a, K, b while the fine mediator varies by account); `legs_in_two_accounts`.
- **Conjecture (reviewer, unproved):** the weakest premise for particular-route transfer is per-pair maps that agree on x, ms and y across related pairs in F × G; and `StepSound` with a de-stuttered mapped list would remove the no-collapse requirement.
- evidence/status: theorems proved; conjecture untested. Trivial case flagged: when the endpoints merge the conclusion is `refl` (see C-33 `merged_endpoints_vacuous`).
- why it may matter: the transfer rules a later book would use when changing grain; the conjectured exact premise is a small, definite target.
- importance: medium

### C-28. Directness is stable under neither splits nor merges
- kind: counterexample + open-question
- origin: Steward (2March05); reviewer agreed at stage 1
- sources: `L5/II/Redescription.lean:120-129, 334-391`; `work/2March05/STEWARD_ACCOUNT.md:30-35, 183-191`
- books: II
- statement: `direct_resolves`: a coarse incidence step a–K with fine wholes S, C merged into K: a–S is direct, a–C is mediated (a, S, m, C); coarse co-members a, b are not fine co-members. `merge_erases_boundary` (a fine whole link S→C disappears when S, C merge); `merge_creates_direct` (fine a→m→b, merging m with b gives a direct coarse step); `unmediated_not_stable` (`AdjUnmediated` holds coarsely and fails after a split under a step-sound map). `direct_reflects_some`: if `s' = Relation.Map s π π`, a coarse step has some preimage pair, not a given one. Finding: none of the compared direct readings is stable under both operations; what survives is relative to a declared vertex map and a pattern.
- **Open:** a grain-relative directness pattern, which "needs a stated class of admissible splits and merges, which nothing yet warrants".
- evidence/status: counterexamples proved; no adjacency defined.
- why it may matter: any definition of adjacency must state its grain; this is the evidence.
- importance: high

### C-29. Generic step lemmas sit in Book II and are owed to Book I
- kind: obligation
- origin: Steward (trigger 7), Governor (X-16 debt)
- sources: `work/2March05/deliverables/COVERAGE_PROPOSALS_2M05.md:61-66`; `commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:9` (file line; "X-16 retains the upstream placement debt"); `work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md:41`
- books: I ← II
- statement: `StepSound`, `StepMaps`, `reach_projects`, `pathIn_maps`, `direct_projects`, `direct_reflects_some` (Redescription), `ProjStep` and its lemmas (Applicable), `reach_projects`/`register_projects` (AdjConn), and `route_of_overlap` (Organization) use only relations, maps and routes; they belong beside Book I `Coarse.route_projects`.
- evidence/status: never relocated.
- why it may matter: refactoring guide.
- importance: low

### C-30. Partial questions: two-part report transports under applicability agreement
- kind: lean-result
- origin: Governor question (commission 2March07 §2); Steward proof (2026-11-19)
- sources: `commissions/2March07/COMMISSION.md:17-25` (file lines); `L7/I/Applicability.lean:122-131, 221-283, 318-321`; `work/2March07/STEWARD_ACCOUNT.md:9-20, 146-167`; `commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:7`
- books: I (`Applicability`)
- statement: A partial question is a pair (app, φ). On family G: `NoneApplicable G app := Inconsistent (G ⊓ app)`; `AppEntailed/AppExcluded/AppMixed` are the statuses of φ on `G ⊓ app`. **`report_of_related`:** given `Covers R F G`, `CoveredBy R F G`, `Agree R F G app app'`, and `∀ a ∈ F, e ∈ G, R a e → app a → (φ a ↔ φ' e)`: the four statuses of app transfer both ways, and `NoneApplicable`, `AppEntailed`, `AppExcluded`, `AppMixed` transfer both ways. Proof idea: `covers_app`/`coveredBy_app` restrict the coverages to the applicable parts, then `status_of_related` twice. `appEntailed_backward` (sufficient one-way form). `PartialReadable R F G app φ := ∃ app' φ', Agree … app app' ∧ (answer agreement where app)`; `partialReadable_iff`: equivalent to cofiber constancy of applicability and of the applicable answer. Control `partial_presence`: both coverages and answer agreement hold, applicability agreement fails, reports differ.
- evidence/status: proved; accepted at bounded theorem/discovery scope with the agreements as premises. The 2March09 draw did not exercise the premises (no case had two partner descriptions with two-sided coverage): "populated-untested"; a draw targeting paired descriptions was recommended (`work/2March09/STEWARD_ACCOUNT.md:21, 227`).
- why it may matter: the general transport theorem for questions that do not apply in every account.
- importance: high

### C-31. Totalization, "unnamed" versus "absent", and witness distinctions
- kind: lean-result + counterexample
- origin: Steward (2March07); reviewer F1 (unnamed ≠ absent)
- sources: `L7/I/Applicability.lean:128-194, 328-363, 400-412, 425-550`; `work/2March07/STEWARD_ACCOUNT.md:150-167, 186-210`
- books: I
- statement: `totNo app φ := app ∧ φ`, `totYes app φ := app → φ`. `totNo_faithful_iff`: (for all φ, entailed/excluded of `totNo` agree with `AppEntailed/AppExcluded`) ↔ `∀ s ∈ G, app s`; same for `totYes`. `appEntailed_totNo_mixed`: AppEntailed with some inapplicable account ⇒ `totNo` is Mixed; `noneApplicable_dummy_decides`: none applicable ⇒ `totNo` Excluded and `totYes` Entailed. `totalized_transport_spurious`: totalizing before transport lets `status_of_related` carry a manufactured verdict; `totalization_manufactures_reading`. Naming: `NamedAt Sub s a e := ∃ u, Sub a e s u`; `AdmissibleFor`; `admissible_none_of_unnamed`: a subject named at no related pair admits only target applicabilities with no applicable account; `unnamed_blocks_transport`. Witnesses: `common_witness_backward` vs `perAccount_witness_backward`; `per_pair_subject_no_common`. Orders: applicability is a qualification, so the 1March08 exact commutation conditions apply; `applicable_record_uniform` (uniform `PairAgree` composes); **counterexample `separate_commute_joint_fails`**: a record and applicability each commute exactly on the full family, but the family that is both recorded and applicable is empty at the source and inhabited at the target.
- evidence/status: proved; accepted. Gaps recorded: `NamedAt`/`AdmissibleFor` have no populated Book II use; three-record joint reading (presence plus two records) not handled; `PartialReadable`'s positive direction is a fiat reading.
- why it may matter: exact account of what "treating not-applicable as no" does to verdicts; supported in all five 2March09 E2 cases.
- importance: medium

### C-32. Account relation derived from a declared projection (`ProjStep`): what it warrants and what it does not
- kind: lean-result + counterexample
- origin: Steward (2March07); coverage row B2-R38
- sources: `L7/II/Applicable.lean:123-185, 249-281, 419-460, 641-654`; `work/2March07/STEWARD_ACCOUNT.md:21-29, 212-231`; `commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:9`
- books: II (generic part Book I-statable)
- statement: `ProjStep π s s' := ∀ P ≠ Q, (s' P Q ↔ Relation.Map s π π P Q)`; `ProjRel π acc acc' w v := ProjStep π (acc w) (acc' v)`. Warrants: `stepSound_of_projStep`, `stepRespect_of_projStep`, `direct_iff_of_projStep` (for X ≠ Y, coarse step ↔ realized at some representatives), `projStep_offdiag_unique`, `every_reach_of_projRel` (reach transfer with the step premise discharged, coverage still a premise). Does not warrant: `StepMaps` (`projRel_not_stepMaps`), the diagonal (`selfloop_undetermined`: two coarse accounts related to one fine account differ on a self-step), the lift (`no_lift`), chosen-endpoint directness (`direct_some_not_chosen`), coverage, presence, identity. `merged_endpoints_vacuous`: if π a = π b the coarse reach verdict is entailed trivially. `stipulated_breaks`: with `R := ⊤` both coverages and the fine every-route premise hold, step soundness fails, the coarse conclusion is false. Regression: a 1March08 negative result (`Wall.direct_unrealized`) rests on a stipulated `R := ⊤`; its pair is not related under `ProjRel` (`split_not_projRel`); other ⊤-dependent Wall results unchecked (reviewer hand computation says three survive).
- evidence/status: proved; accepted conditionally. The projection itself and the population of coarse accounts are stipulated.
- why it may matter: separates a derived account relation from a stipulated one; the list of non-consequences is a ready checklist.
- importance: medium

### C-33. Absent, unnamed, negative: organizational controls under stipulated presence
- kind: lean-result + limitation
- origin: Steward (2March07); reviewer N1 (material: applicability contained the answer)
- sources: `L7/II/Applicable.lean:227-232, 296-370, 495-627`; `work/2March07/STEWARD_ACCOUNT.md:30-34, 235-262`
- books: II
- statement: Families `Merge`, `Split`, `WholeGone`. `mediator_inapplicable_vs_false`: two fine accounts with identical links, mediator q absent in one and present-isolated in the other; "route via q" is AppEntailed on one family, Mixed if totalized, AppMixed on the other. `whole_mediates_no_common_member`: the coarse whole mediates in every account, each fine account has some mediating member, none is common. `WholeGone`: a whole absent and a whole present-and-empty have identical incidence and the same derived coarse partner (`presence_not_membership`); `membership_inapplicable_vs_false`, `overlap_inapplicable_vs_false`, `overlap_unreadable`; `membership_aggregates` (coarse membership ↔ membership in some fine whole mapped to it). Failed intermediate version: presence of a whole derived from membership made "member of Cv among present accounts" a tautology.
- evidence/status: proved; presence is a stipulated predicate, well-formed but independent of membership; no physical case.
- why it may matter: link and membership encodings silently totalize; a derived relation cannot distinguish absent from empty.
- importance: medium

### C-34. Owner correction: candidate bearers only; presence possibly a Book IV/V concept
- kind: later-book-intention / limitation
- origin: Owner (Will), directive after 2March07, 2026-11-19
- sources: `commissions/2March08/authority/OWNER_DIRECTION.md:1-30`; `commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:17` (file line)
- books: II now; IV or V for presence
- statement: Gen 9 works with **candidate bearers**; there is no general way yet to identify which candidate is a bearer or the same bearer across accounts, distinctions, grains or descriptions; no settled accounts of identity, boundary, location, role, adjacency or connection. A type variable, a finite name, a subject correspondence, a presence predicate or a declared projection is a formal premise, never an earned identification. The phrase "which organized subject is the question about?" is withdrawn as a reading of 2March07. Owner (tentative, "I'm not entirely sure"): presence "may be a book four or five concept once we can establish the difference between a candidate bearer and a bearer". Required check for each inferential use of subject/named/absent/present/correspondent/bearer/whole/projection: typed candidate index; expressibility at a grain; stipulated relation; witness in one account; common witness; independently warranted identity.
- evidence/status: Owner directive; presence placement is a hypothesis, not adopted.
- why it may matter: states an unmet foundational obligation (candidate bearer vs bearer; cross-account identity) that later books were expected to supply.
- importance: high

### C-35. Missing concepts exposed by the 2March09 draw for the applicability claim
- kind: opportunity / dependency-unestablished
- origin: evaluator workers and Steward (2March09, 2026-11-19)
- sources: `work/2March09/STEWARD_ACCOUNT.md:205-228`
- books: III (time-indexed presence); none assigned (quantitative inference)
- statement: (1) Presence in real cases is time-indexed and established by limited-scope observation. (2) A whole-to-member inference by additivity of a conserved quantity (not reach) has "no current home". (3) "Applicable and named but unknown" is expressible as `AppMixed` but needs a record-to-premise translation (modelling an unmeasured item as a Mixed family).
- evidence/status: recorded as open leads; no count change.
- why it may matter: (2) is an aggregation law of the kind C-25 lacks.
- importance: medium

### C-36. Inside a route grammar, every adjacency reading implies connection
- kind: lean-result
- origin: Steward (2March08, 2026-11-19)
- sources: `L8/I/Layers.lean:50-57`; `L8/II/AdjConn.lean:129-130`
- books: I (`Layers`), II
- statement: `linked_of_le_connected`: if `∀ x y, A x y → Connected g x y` then `A x y → Linked g x y`. Hence "adjacent yet not connected" cannot be expressed by any reading contained in the grammar's steps; such an adjacency must be a relation outside the route grammar.
- evidence/status: proved (trivial); survives 2March09 as a formal conditional.
- why it may matter: fixes the architectural choice: adjacency distinct from connection is extra structure.
- importance: medium

### C-37. Automorphism obstruction to a label-free "row", its escapes, and its corrected scope
- kind: lean-result + counterexample + limitation
- origin: Steward (2March08); reviewer M1 (`count_row`); Owner challenge; 2March09 probe
- sources: `L8/II/AdjConn.lean:138-239, 262-345, 350-471`; `work/2March08/STEWARD_ACCOUNT.md:23-33`; `work/2March09/freeze/FREEZE_2M09_CLAIMS.md:113-117`; `work/2March09/probe/CrossOrgProbe.lean:19-52, 129-199`; `work/2March09/STEWARD_ACCOUNT.md:134-144, 158-168`
- books: II
- statement: `Row R A B C := R A B ∧ R B C ∧ ¬ R A C`. `Auto X`: bijections of members and wholes preserving all five fields; `LabelFree R := ∀ X φ v w, R X (φ.f v) (φ.f w) ↔ R X v w`. **`no_labelFree_row_of_auto`:** if R is label-free and φ ∈ Auto X fixes A and sends B to C, then `¬ Row (R X) A B C` (proof: transport `R A B` to `R A C`). Variant with φ fixing C and sending B to A. Instance `D3` (three wholes, one member each, nothing joined). `account_underdetermines_row`: no function of the account satisfies both rows A B C and A C B. **Escapes:** `marks_row` (a self-link on B; reading "exactly one of v, w is marked") and `count_row` (B has two members; reading "exactly one of v, w has two members") are label-free and satisfy the row with nothing connected; the unsupported premise is that the asymmetry is evidence of adjacency.
- **Scope correction (2March09):** the obstruction is conditional on a single organization. Probe model `MultiOrg K M G` (groups with a distinction kind, membership; automorphisms fix kinds). With only the floor group populated the row w~s, s~x, ¬w~x is blocked (`floorOnly_no_row_wsx`); once room and plumbing groups are populated (w ∈ F2∩Bath, s ∈ F2∩Pl∩Bath, x ∈ F2∩Pl) the label-free reading "co-participate under a non-floor distinction" satisfies the same row (`full_row`) and no automorphism sends w to x (`full_no_swap`). The break depends on kinds being fixed: with kinds free, swapping w, x together with the two groups preserves all memberships (`full_swap_if_kinds_free`). The satisfied row is co-membership, a connection-type reading, not adjacency.
- evidence/status: AdjConn theorems proved in the unseated `2March08-C1`; probe is core-Lean standalone, 19 theorems, r2 not re-reviewed, not compiled together with AdjConn. Owner rejected the 2March08 proposed findings before adjudication.
- why it may matter: a sharp, checkable statement of when relational structure cannot be derived from organization, and of what breaks the symmetry (typed distinctions).
- importance: high

### C-38. Owner hypothesis: organization emerges from interacting organizations under different distinctions; emergence of adjacency open
- kind: conjecture / open-question
- origin: Owner (OWNER_DIRECTION and OWNER_CLARIFICATION_2M09, 2026-11-19; documents not in the folder, quoted in the freeze); tested by Steward and evaluators
- sources: `work/2March09/freeze/FREEZE_2M09_CLAIMS.md:113-117`; `work/2March09/STEWARD_ACCOUNT.md:24-37, 158-168`; `work/2March09/probe/CrossOrgProbe.lean:201-296`; `series/2March/CURRENT_2March.md` (2March09 result row)
- books: II
- statement: Owner: organization emerges from the interaction of organizations disclosed under different distinctions together with observations; the automorphism test omits that interaction. Exposed example: second-floor wall assemblies are among the second-floor elements, and at least one is adjacent to the shower in the second-floor bathroom. Findings: **supported** — overlap across distinction kinds breaks symmetries one organization leaves. **Not shown** — adjacency emerging from overlapping membership alone: with both walls in the same groups no label-free reading separates (w1, s) from (w2, s) (`bath_cannot_select`); a rival table where w1 is also in the plumbing group selects w1 (`bathWet_selects`), but selection is not adjacency (case evidence, not Lean); an "assembly" group containing w1 and s separates them (`surr_selects`), but its natural warrant is the adjacency itself (circular). `adj_not_determined` is elementary and only records that no law ties adjacency to membership.
- **Open:** whether a multi-organization account with **sided boundary elements** derives adjacency of the "two spaces share a separating element" type without a separate premise. First missing premise found in every opened case: a pair-specific contact/boundary observation or a locative statement.
- evidence/status: hypothesis half supported at probe and draw scope, half open; no assessment recorded.
- why it may matter: this is the live Owner proposal for how adjacency should arise in Book II.
- importance: high

### C-39. Four rival structures for adjacency/connection, and the proposed obligation N1
- kind: lean-result + open-question
- origin: Steward (2March08); Owner hypothesis H motivates rival D; reviewer M3 (`gated_trivial`)
- sources: `L8/II/AdjConn.lean:482-758`; `L8/I/Layers.lean:69-83, 182-184`; `work/2March08/STEWARD_ACCOUNT.md:34-41, 61-66`; `work/2March09/STEWARD_ACCOUNT.md:145-156, 251-256`
- books: II
- statement: **A, supplied register:** a relation outside every grammar expresses the row with nothing joined (`register_row`); warrant external. **B, second incidence `inc₂ : M → W → Prop`:** `SecondShared X inc₂ v w := v ≠ w ∧ (∃ m, inc₂ m v ∧ inc₂ m w) ∧ ¬ Overlap v w` expresses the row (`second_incidence_row`); admitting `inc₂` to the grammar (`incPass`) makes it connection (`secondShared_conn_of_passable`), but grammar-wide, not pair-local: the non-row pair A, C also becomes connected (`passable_not_pairwise`). **C, contact primitive:** under `Overlap ⇒ con`, `con v w ↔ ExtCon v w ∨ Overlap v w` with `ExtCon := con ∧ ¬ Overlap` (`con_split`, an excluded-middle identity); contact is blind to a joining link (`con_blind_to_join`). **D, feature-gated register:** `Gated J f L := ∀ x y, L x y ↔ J x y ∧ f x y`; `gate_conn`; `gate_triangle` (register pair unjoined; register pair linked; register pair without the feature yet connected through a third whole); `L3_cell` (connected non-register pair). **`gated_trivial`:** for any J ⊇ lww, `Gated J lww lww` — the gate is always satisfiable by taking the feature to be the link, so D has content only when register and feature are warranted independently. `pooled_gate_not_account`.
- **N1 (proposed next obligation):** construct and warrant a second incidence (the interface incidence) at a stated grain and test `SecondShared` under that warrant across family variation and a declared projection. 2March09 result: N1 is one rival among several; it fits only the shared-separating-element case and needs sidedness; recommended rival set: A–D, N1 with sidedness, E metric/locative, a multi-organization co-participation reading, an independently warranted assembly reading law.
- evidence/status: Lean proved; standing proposed only; Owner rejected the findings pre-adjudication; no selection made.
- why it may matter: a mapped design space with each rival's exact extra premise and its failure mode.
- importance: high

### C-40. Two wholes considered together: composite admission is itself the connection; merge forgets the pair
- kind: lean-result
- origin: Owner hypothesis F (2026-11-19); Steward (2March08)
- sources: `commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:42-50`; `L8/II/AdjConn.lean:775-850, 878-945`; `work/2March08/STEWARD_ACCOUNT.md:43-50, 238`
- books: II
- statement: Owner F: "two wholes that can be either adjacent or connected as a single whole without negating their independent organization as wholes". `adjoin X U V : OrgAccount M (Option W)` adds a composite containing the members of U and V with U, V as subwholes. `adjoin_keeps`: every field on old pairs is unchanged, U ≠ V, local connectedness of old wholes unchanged. `adjoin_joins`: members of U and V become co-members and U, V are connected in the incidence grammar; `adjoin_nest`: connected in the nesting grammar; `adjoin_example`: not connected in the link grammar. Merge: `merge_forgets_register` (a register pair whose ends merge is invisible to `ProjStep`); `register_projects` (a register pair projects at distinct images); `merge_nonregister_images` (a fine non-register pair can have images that are a coarse register pair realized by another fine pair). "As a single whole" stays ambiguous among: common container, admitted composite, a relation, a pair question, a merge.
- evidence/status: proved; none of the readings selected.
- why it may matter: a composite cannot be cited as evidence of connection — it is the connection in two of three grammars.
- importance: medium

### C-41. What the fresh draw says adjacency needs: sidedness, metric/locative relations, dispersive transport
- kind: opportunity / dependency-unestablished
- origin: evaluator worker and Steward (2March09 E3), 2026-11-19
- sources: `work/2March09/STEWARD_ACCOUNT.md:22, 145-168, 230-259`; `work/2March09/eval/STAGE2_EVALUATION_E3.md:48, 160-182, 269-293`
- books: II (interface, orientation), later (metric, transport)
- statement: In every opened case where an adjacency-like relation mattered it came from a direct observation, a metric or locative statement, or a sided boundary element; none came from co-membership or cross-organization overlap. Needs not covered by any stated rival: (1) metric and directional relations ("rival E"); (2) a **sided** interface — which face of a separating element meets which space; double membership of a boundary element breaks symmetry only when the element is known to separate, not merely belong to both; (3) dispersive transport through a volume. Rival B's pattern (contact becomes connection once passable) had natural instances.
- evidence/status: draw evidence (15 fresh families across three batches; discovery/evaluation by same-model workers); no formal construction.
- why it may matter: empirical requirements for whatever replaces N1; ties to C-07 and C-09.
- importance: high

### C-42. Three explanations of a changed relational verdict; family statuses carry no order
- kind: lean-result + later-book-intention
- origin: Governor commission item; Steward (2March08)
- sources: `L8/I/Layers.lean:131-166`; `work/2March08/STEWARD_ACCOUNT.md:56-60`; `work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md:28, 34`
- books: I (`Layers`), II, III dependency
- statement: (i) one distinction, two static accounts: register entailed, connection mixed (`static_family`); (ii) a coarser distinction that forgets links identifies the two accounts (`forget_links_identifies`); (iii) ordered change is not expressible from family statuses: `entailed_reindex`, `excluded_reindex`, `mixed_reindex`, `inconsistent_reindex` (statuses invariant under any bijection of the account index), `status_swap`, `no_order_in_family`. A before/after reading needs added order structure.
- evidence/status: proved.
- why it may matter: the formal reason Book III must add order rather than read it off families.
- importance: medium

### C-43. Adverse result: reading link records jointly needs a state/opening index
- kind: counterexample / dependency-unestablished
- origin: evaluator and Steward (2March09 E1, case 1.5), 2026-11-19
- sources: `work/2March09/STEWARD_ACCOUNT.md:20, 182-203`; `commissions/2March07/authority/1M09_GOVERNOR_ASSESSMENT.md:8-10` (file lines; statement of the 1March09 Book II use)
- books: II (1March09 `ReadLinks`), III
- statement: Claim under test: if two link records with coherent readings each warrant a link and every coherent pair routes, the route is entailed on the inhabited joint family. Adverse abstract pattern: link records taken before and after an intervention that changes an opening; combining them entails a route the original explicitly denies. The warrants and the coherence relation carry no state/opening index. The formal conditional survives (a coherence relation excluding cross-state pairs blocks the misuse); that repair would be a new version. Recurring first discrepancy across the batch: record-to-premise translation — the tying premise is implicit, time-scoped or stipulated.
- evidence/status: adverse result retained; recommended negative qualification on the Book II row and a cross-entry to Book III items 41/42; no assessment recorded.
- why it may matter: a concrete case forcing state-indexed link warrants before organizational routes can be read from records.
- importance: medium

### C-44. Owner hypotheses for Book II (intake F, G, H, I): composite wholes, presence across accounts, a converting feature, four account/distinction/route formulations
- kind: conjecture / open-question
- origin: Owner (Will), 2026-11-19; "Advisor" suggestions are marked as not the Owner's
- sources: `commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:42-87`; `commissions/2March08/COMMISSION.md:29`; `work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md:47-58` (file lines 45-56)
- books: II
- statement: **G:** "a set of routes or organized units that can be present in one and not in another" — under one distinction, can accounts disagree on presence of a route or unit; across distinctions, can a named unit disappear while a route or verdict survives? **H:** adjacency and connection "can't be fundamentally different if they can freely switch, they need to be versions of the same thing with a specific organizational feature or pattern that can convert from true to false". **I (four formulations, preserved in order):** (1) one account may admit more than one distinction along the same route; (2) one distinction may have more than one account on the same route; (3) one route may have more than one distinction in the same account; (4) one route may have more than one account on the same distinction. Questions: what "admits", "same route", "same account", "same distinction" mean; are (1)/(3) and (2)/(4) equivalent. Advisor test (not Owner): a missing-corner control — a route with D₁ in A₁ and A₂ and with D₂ in A₁ does not thereby have a D₂/A₂ instance.
- evidence/status: F addressed in C-40; H given three precise forms (rival B passability, rival C shared member, rival D gate), "freely switch" holds only for supplied conversion premises and D is circular without independent warrant; G bears on C-33; **I and items 32, 33 were not developed** (only the witness and pooling controls `rep_every_no_common`, `pooled_register_feature` bear on them).
- why it may matter: I is an untested Owner proposal with a definite first test; the missing-corner control is cheap to formalize with `RoutePairs` and `Correspondence`.
- importance: high

### C-45. Owner hypotheses about Book I primitives (intake J, K): Book II may reopen them; higraphic account of record/distinction/account
- kind: open-question
- origin: Owner (Will), 2026-11-19
- sources: `commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:89-111`; `commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md:5`
- books: I (with Book II tests)
- statement: **J:** "We may even roll back to Book I to shore-up some of those primitives (are routes, membership, accounts, and distinctions sufficiently or correctly defined?)". **K:** alternatives, none selected: (1) start with a record/distinction pair and its candidate-bearer pairings; "an account is just the full set of record/distinction candidate bearer pairings"; (2) an account is the analog of a candidate bearer, with record/distinction the analog of set/edge in a higraph; (3) other variations — "these things aren't well defined". Advisor test (not Owner): two accounts with the same individual pairings but different joint possibilities — (A,A),(B,B) versus (A,B),(B,A) — show a set of individual pairings needs a compatibility component. Owner (accepting the 1March09 result): leaving record, distinction and account abstract is "currently advantageous", analogous to developing location by organization in the abstract, before saying what they refer to ("presence, rates, length, temperature, location").
- evidence/status: the specific record–distinction derivation of states (L) was rejected for Books I–II (1March09, outside my portion); K's alternatives untested.
- why it may matter: Owner-level statement that the Book I primitives were regarded as not yet well defined.
- importance: medium

### C-46. Owner leads for Book III (intake D, E, L, M, N, O, P): candidate states, degrees of freedom, ordered observations, non-circular entry
- kind: later-book-intention
- origin: Owner (Will), 2026-11-19; Advisor glosses marked separately
- sources: `commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:22-40, 113-167`; `work/2March08/placement/items_41_42.txt:1-2`; `commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md:5`
- books: III (title in the stubs: "Time, States, and Histories")
- statement: **D:** concern that state, time and history may bring "propositional or even exponential growth"; which correlations must a query-relative summary retain. **E:** "each whole has a degree of freedom more than routes and organization". **L (challenged by M):** candidate bearer ↔ account; sets/edges ↔ records/distinctions; routes from set–edge interaction ↔ states from record–distinction interaction; "We would have candidate bearers and candidate states … just as we don't always know the bearer when we make an observation, we also don't know the state"; possibly joint bearer–state candidates (a record may support (A, wet) and (B, dry) without the crossed pairings). **M:** "the question about state is a question about the organization at different times"; state perhaps built from sets rather than edges, or needing a restriction making change linear; is cyclicity (A→B→A, A→B→C→A) significant. **N:** three questions — members (degrees of freedom, e.g. activation), entry conditions (groupings admitted by candidate bearers), order (one-dimensional, one-way) — "That's closer but still wrong"; placement: these belong in Book III because they introduce "a new variable fact, which is not dependent on anything in book one or book two". **O:** "re-description is an ordering of observations that can allow different distinctions to appear"; test case: at t₀ two wholes observed adjacent under a distinction, at t₁ the same wholes observed connected under it. **P:** "future physical response cannot be the entry point into state because response is a kind of state, so we would have a circular definition … We are still dealing with sets of candidate bearers and some other new set that will become something like state".
- evidence/status: placed as common-queue items (30–42 range), no standing; no state definition selected. Static preconditions proved: C-42.
- why it may matter: the Owner's own sequence of Book III ideas and corrections, including two explicit rejections (state as analog of grain/route lifting; response-first definition).
- importance: high

### C-47. Later-book titles and placements visible in this portion
- kind: later-book-intention
- origin: unclear (destination stubs carried from setup); individual placements by Steward
- sources: `L5/III.lean`, `L5/IV.lean`, `L5/V.lean`, `L5/VI.lean` (each 5 lines); `work/2March02/STEWARD_ACCOUNT.md:149, 289`
- books: III–VI
- statement: Stub titles: Book III — Time, States, and Histories; Book IV — Interfaces and Interaction; Book V — Materials, Laws, and Deterioration; Book VI — Performance, Norms, and Failure. Steward placements: a current-conservation closure law is "a physical warrant, Book VI"; a bearer quantity would belong to "Books III/IV". Owner's tentative placement of presence: Book IV or V (C-34).
- evidence/status: destination stubs only; no content.
- why it may matter: the Gen 9 view of the book sequence.
- importance: low

### C-48. Inherited `BookII.Assembly` set aside; pairwise compatibility does not give a joint witness
- kind: generalization-lead
- origin: inherited source (prepared placement); Steward comparison (2March01)
- sources: `L5/II/Assembly.lean:1-30`; `work/2March01/evidence/FORMULATION_COMPARISON.md:30`
- books: II
- statement: Inherited chapter: `Compat` (two formed presents match when boundaries agree — the pullback), `Reconstructs` (every matching pair is the pair of readings of one larger present), `reconstructs_iff_mixingClosed`, `chain_compat_assoc`, hiding/replacement `replace_exact_iff_image_eq` (exact replacement ⇔ equality of boundary images). Set aside for the membership question because it starts from formed presents and boundaries; its warning (`coarse_not_reconstructs`) parallels `pooled_relation_not_an_account`.
- evidence/status: inherited, "local Gen9 compilation and assessment pending"; never connected to `OrgFrame`/`OrgAccount`.
- why it may matter: a boundary-based composition theory exists unused; a link to interface incidence (N1, rival B) was never attempted.
- importance: low–medium

### C-49. Prepared but never enacted: T-0001…T-0003 and Option B″
- kind: obligation (process, with content pointer)
- origin: Steward (2March03–05); Governor held all
- sources: `work/2March05/STEWARD_ACCOUNT.md:152-162`; `work/2March05/seating/SEATING_PLAN_2M05.md:18-36` (file lines); `work/2March04/plans/QUALIFICATIONS_NOTE.md:6-9`; `work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:27-29`
- books: I–II
- statement: Three disposition plans (T-0001: six 1March06 Book I findings; T-0002: five 2March01 findings; T-0003: six 2March02 findings) and seating Option B″ (install `2March05-I1` with `Patterns`, `Lifting`, `Reach`, `Correspondence` reachable but not listed in the Book I entry; exclude one unreviewed case). All PROPOSED; dry runs only.
- evidence/status: never approved or enacted; the register stayed at genesis.
- why it may matter: confirms that no result in this line has formal standing in Gen 9; the plan JSON holds the Governor's per-finding scopes and qualifications if a later pass wants them.
- importance: low

---

## Lean artifacts worth refactoring

Latest, most complete bytes for each module (all unseated; all reported sorry-free with standard axioms only).

| Path | Content |
|---|---|
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Organization.lean` | `OrgFrame`; fixed membership vs relation; membership-only record; `route_of_overlap` (C-01–C-04) |
| `work/2March05/lean_candidate/CascadeGen9/Books/I/Patterns.lean` | pattern (law) layer over families; `Reading`/`reinterpret` (C-10, C-12) |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Relations.lean` | `RelFrame`, named patterns, five controls, joint vs pooled summaries, information change, adequacy sentinel (C-08, C-10–C-12) |
| `work/2March05/lean_candidate/CascadeGen9/Books/I/Lifting.lean` | `RoutePairs`, `JointlyDominated`, record-reach adequacy, fiber-connected lifting, `JoinChain` (C-13, C-14) |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Routes.lean` | named-relation lifting; historical `AdjacencyCandidate` (interpretation withdrawn) (C-14, C-15) |
| `work/2March05/lean_candidate/CascadeGen9/Books/I/Reach.lean` | `routeVia_trans`, `Linked`, cut characterization, sound/complete records, two-sorted incidence projection (C-04, C-16, C-19) |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Incidence.lean` | `OrgAccount M W`, relation ledger, matrix witnesses, `AdjUnmediated`, `Overlap2`/`PairDetermines` (C-15–C-18) |
| `work/2March05/lean_candidate/CascadeGen9/Books/I/Correspondence.lean` | relational correspondence, `status_of_related`, readability, record commutation, subject agreement (C-22–C-26) |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean` | `StepSound`/`StepMaps`, reach and particular-route transfer, directness controls (C-27, C-28) |
| `work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean` | partial questions, `report_of_related`, totalization, naming, witnesses (C-30, C-31); needs 1March08 `Orders` (not in this portion) |
| `work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean` | `ProjStep`/`ProjRel`, Merge/Split/WholeGone controls (C-32, C-33); imports 1March08 `OrderUse` |
| `work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean` | inside-grammar ⇒ linked, `Gated`, relabelling and reindexing invariance (C-36, C-39, C-42) |
| `work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean` | automorphism obstruction, escapes, rivals A–D, `adjoin`, projection of registers (C-37, C-39, C-40) |
| `work/2March09/probe/CrossOrgProbe.lean` | core-Lean standalone multi-organization probe (C-37, C-38); not a candidate module |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Assembly.lean` | inherited boundary-compatibility chapter, unused by this line (C-48) |

Caveat: `2March07-C1` and `2March08-C1` are changed-file sets over a base that includes 1March08 `Orders`/`OrderUse` and 1March09 `Readings`/`ReadLinks`; those bytes are outside this portion and the 2March09 Steward reported the 1March08 files absent from the Gen 9 folder.
