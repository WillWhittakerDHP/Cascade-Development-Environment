# Gen 9 recovery — portion A: MathTest01–09 (series/MathTest, commissions/MathTest01–09)

## Coverage note

Path aliases used in `sources:` (all relative to `/home/claude/gen9`):

- `BI` = `commissions/MathTest05/reissue/basis/books/BOOK_I_Records.md` (second-draft Book I)
- `BII` = `commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md` (second-draft Book II)
- `VER` = `commissions/MathTest05/reissue/basis/books/VERIFICATION.md`; `SDF` = `.../books/SecondDraftFull.lean`
- `CUR` = `series/MathTest/CURRENT_MathTest.md`
- `A04` = `commissions/MathTest06/basis/returns/MathTest04/STEWARD_ACCOUNT.md`
- `A05` = `commissions/MathTest06/basis/returns/MathTest05/STEWARD_ACCOUNT.md`
- `A06` = `commissions/MathTest07/basis/returns/MathTest06/STEWARD_ACCOUNT.md`
- `A07` = `series/MathTest/MathTest07/STEWARD_ACCOUNT.md`; `W07` = `series/MathTest/MathTest07/WORKED_ACCOUNT.md`
- `A08` = `series/MathTest/MathTest08/STEWARD_ACCOUNT.md`; `A08A/B/C` = `series/MathTest/MathTest08/workers/{A,B,C}/ACCOUNT_{A,B,C}.md`
- `A09` = `series/MathTest/MathTest09/STEWARD_ACCOUNT.md`
- `GBT` = `commissions/MathTest06/basis/governor/BEARER_STRATEGY_TESTS.md`

**Read in full:** BI, BII, VER; CUR; commissions for MathTest01, 02, 04, 06 (most), 07, 08, 09; all Owner-direction files for MathTest04–09; the Governor relay on bearers; Governor bearer-strategy tests and its review; MathTest03 test rejection; MathTest06 Governor assessment; Steward accounts for MathTest04–09; MathTest07 worked account; MathTest08 worker accounts A, B, C, METHOD, strategy insertion; MathTest09 backward check, repair report, inherited-side report (first 70 lines); MathTest01, 02, 04 Lean in full; MathTest02 independent review; MathTest03 correspondence review (most).

**Sampled (statements/declaration lists, not every proof):** MathTest05, 06, 07 Lean; MT08_Scott, MT08_Reference, MT09_Repair, MT09_Review2 (key statements); MathTest08 reviews phase 1 and 3; MathTest09 review (verdicts and O1–O4); MathTest06 case evidence (§9 only beyond the account); MathTest08 FREEZE (outcome codes); MathTest08 development drivers (head); proposed scientific strategy v6 (book table and Notes B–F only).

**Skipped, and why:** all `lean_evidence/`, `env_evidence/`, `tools/`, `draws/`, `placement/`, `disposition/`, route/cache diagnosis (process only); frozen earlier revisions under `review/frozen_rev*`, `*_reviewed_*`, `FREEZE_v1/v2/v2_1` (superseded; latest read instead); MathTest08 comparison question/score files, C3 encodings, `DEV_CASES.md`, MathTest09 `comparison/enc*` (case-text driven; brief forbids copying case narratives — only the abstract outcomes are recorded from the accounts); MT08_Comp/C3*/Dev Lean bodies (case drivers); Python finite-check scripts (outputs taken from accounts). No Lean was compiled by me: "compiled / sorry-free" below is as the Gen 9 accounts report, plus my own word-boundary grep for `sorry|admit|native_decide` across every MathTest Lean file (no hits other than an English word in a comment).

**Standing caveat for every Lean item.** All MathTest Lean was checked with `lake env lean` per module against inherited `Cascade.lean` 3.0.0 (sha 2b7e2310…8fab), Lean 4.35.0, Mathlib 56a00585…; none was placed in `lean/CascadeGen9`; none was scientifically accepted. MathTest04–09 import the *inherited* `Cascade` and (from 06 on) `SecondDraftFull`; refactoring onto Version N needs those dependencies replaced.

**Origin caveat.** The second-draft Books I–II are a Fable (Claude) draft return carried into MathTest05 as basis; I record them as origin "Steward (Fable second-draft return)". Their drafting date is not in my portion (files placed 2026-11-16).

---

# Part 1 — The second-draft Books I and II (basis documents)

### A01. Identification of a referent is a determination verdict
- kind: lean-result
- origin: Steward (Fable second-draft return; carried 2026-11-16)
- sources: BI:40–56; SDF:41 (`description_determines_referent_iff`)
- books: I
- statement: Bearers X, names N with `ref : N → X` (neither injective nor onto assumed), description δ : X → B. On the family `ref` with record δ and question `id_X`, δ determines the referent iff δ is injective on `ref(N)`. Corollary [I]: if x ≠ x′ are both referred to and δ x = δ x′, every question q on bearers is determined on names only if q x = q x′; identity is "the first question lost".
- evidence/status at Gen 9 end: Lean theorem in `SecondDraft` (no axioms per VER:22); sorry-free per VER.
- why it may matter: makes "names/reference maps need no new primitive"; reused by MathTest04 (singleton case of the product theorem), MathTest05 (`entailed_same_of_injective_match`), MathTest07 (record subjects as case-indexed questions).
- importance: high

### A02. A description that identifies in each case can fail across cases
- kind: counterexample
- origin: Steward (Fable second-draft return)
- sources: BI:58
- books: I (and III via persistence)
- statement: X = {x₁,x₂}, E = {e,e′}, attribute colour with a(e,x₁)=red, a(e,x₂)=blue, swapped in e′. Colour is injective on bearers in each case, yet on the family of all (case, bearer) pairs with record (c,x) ↦ a(c,x) and question (c,x) ↦ x, the pairs (e,x₁),(e′,x₂) are conflated. Repair: the record must retain enough of the case (ρ₀(c), a(c,x)), or the attribute must be case-constant on the relevant fibres.
- evidence/status: paper example; MathTest05 instantiated its shape in Lean (`undated_reading_conflates`, `place_role_conflate_motor`).
- why it may matter: the canonical witness that "the red one" needs a stage/case tag — the entry point to dated records and persistence.
- importance: medium

### A03. Deferred: persistence as a correspondence between stage carriers
- kind: later-book-intention
- origin: Steward (Fable second-draft return); reinforced by Governor relay 2026-11-16
- sources: BI:64; BI:272; commissions/MathTest05/reissue/authority/Gen9_Governor_Relay_Bearers_and_Organization.md:23
- books: I → III
- statement: Book I stipulates one carrier X for all cases, so "same bearer in two cases" is equality in X. If cases are stages each with carrier X_t, sameness across stages is extra structure, a correspondence X_t ↔ X_t′, and "whether it is a function, a partial function or a relation is a law of the history." Likewise a map of cases U : X → X is used in I.9 only as a function; any use as a successor law (iteration, reachability under U, invariance) moves the statement to the dynamics book.
- evidence/status: deferred; never constructed in MathTest. MathTest07 found a common carrier with stage-specific presence sufficient for its questions and named split/merge as the case that would force a correspondence (see G07).
- why it may matter: explicit forward obligation for Book III.
- importance: high

### A04. Status trichotomy on an interval, and three inherited re-proofs it compresses
- kind: lean-result
- origin: Steward (Fable second-draft return)
- sources: BI:210–218; BII:420–428; SDF:66 (`status_on_Icc`), SDF:93 (`reach_determined_iff_of_interval`), SDF:105 (`reach_status_between`)
- books: I (7.2), II (8.14, 8.15, R12)
- statement: Preorder (α,≤), lo ≤ hi, φ upward closed on [lo,hi]. Over F = [lo,hi]: φ entailed ⇔ lo ∈ φ; excluded ⇔ hi ∉ φ; mixed ⇔ lo ∉ φ ∧ hi ∈ φ. Instances: reach a R* b over step relations between lo ⊆ hi (8.14); "all members agree on reach" ⇔ (hi reaches ⇒ lo reaches) (8.15); enabled edge sets (R12). The inherited source proves the reach trichotomy three separate times with no general lemma.
- evidence/status: Lean, no axioms (VER:22). R12 derivation is stated [S,I] not re-proved in Lean.
- why it may matter: a proven compression; BII:339 and GBT:108 both note the interval hypothesis is *not* satisfied by correlated families, so this is not the general tool for constrained families (open, see A12).
- importance: medium

### A05. Joint realization of n records needs sequential keyed mixing-closure
- kind: lean-result (n = 3) + paper-proof (general n)
- origin: Steward (Fable second-draft return)
- sources: BI:244–248; SDF:447 (`three_records_of_sequential`); VER:67
- books: I (8.6)
- statement: Occurrences O, key : O → K, records f,g,h. If (f,g) is keyed-mixing-closed and the paired record o ↦ (f o,g o) is keyed-mixing-closed with h, then for any o₁,o₂,o₃ with one key value there is one o with that key and f o = f o₁, g o = g o₂, h o = h o₃. Paper: by induction the same for f₁…f_n when each prefix (f₁..f_j) is keyed-mixing-closed with f_{j+1}; the keyed (not unkeyed) form is needed because the induction must keep the key. Contrast (inherited): pairwise mixing-closure of three records does not give a common occurrence.
- evidence/status: n=3 Lean (no axioms); general n paper only — unformalized.
- why it may matter: the positive companion to "pairwise ≠ joint"; MathTest07 proposed reading stage as the key (G09) but never exercised it.
- importance: medium

### A06. Classical converse: non-determination yields a conflated pair
- kind: lean-result
- origin: Steward (Fable second-draft return)
- sources: BI:101; SDF:29 (`conflates_of_not_determines`)
- books: I (3.4)
- statement: If ρ does not determine q on the family ι, there exist i,j with q(e_i) ≠ q(e_j), ρ(e_i) = ρ(e_j). Uses `Classical.choice`; the inherited source has no theorem for this direction.
- evidence/status: Lean.
- importance: low

### A07. Logical cost of total answer keys (noted for software)
- kind: limitation
- origin: Steward (restating inherited source)
- sources: BI:141
- books: I (4.5, 4.8)
- statement: Under determination a total key g : B → A exists iff B = ∅ or A ≠ ∅; as schemas over all types the forward direction is equivalent to excluded middle and the backward implies weak excluded middle. Descent to classes, the partial answer on occurring values, and a key from a section need no such principle.
- evidence/status: inherited Lean (`Cascade.AnswerKey.Strength.*`).
- why it may matter: "difference between a lookup that may be undefined and one that must invent defaults" — design input for any application layer.
- importance: low

### A08. Status of a containment of unions over all incidences with a given containment order
- kind: paper-proof (+ partial lean-result)
- origin: Steward (Fable second-draft return)
- sources: BII:72–84; SDF:347 (`union_subset_of_hoare`); VER:65
- books: II (2.7)
- statement: Fix a preorder ≤ on labels G; 𝓜(≤) = all incidences M ⊆ X×G (any X) whose containment preorder (ext g ⊆ ext h) is exactly ≤. For D, D′ ⊆ G, with ext(D) = ⋃_{g∈D} ext g: (a) ext(D) ⊆ ext(D′) is entailed over 𝓜(≤) iff every g ∈ D lies below some g′ ∈ D′; (b) it holds for some member iff every g ∈ D lies below every common upper bound of D′; (c) excluded iff (b) fails, mixed iff (b) ∧ ¬(a). Proof idea: label sets of bearers are up-sets; M ∈ 𝓜(≤) iff label sets are up-sets and each a ≰ b is separated by some bearer. (a⇒) use bearers = G with x M g ⇔ x ≤ g. (b⇐) for each a ≰ b supply a bearer with label set ↑a if ↑a misses D or meets D′, else ↑a ∪ ↑g′ for some g′ ∈ D′ with g′ ≰ b (exists, else b is an upper bound of D′ forcing a ≤ b). Smallest mixed case: three pairwise incomparable labels g,a,b with D={g}, D′={a,b}.
- evidence/status: only the sufficient half of (a) is in Lean; (a⇒),(b),(c) rest on paper + exhaustive finite check (all preorders on ≤ 4 labels, 92,800 instances).
- why it may matter: exact account of what a hierarchy/containment order does and does not settle about assemblies of parts; unformalized.
- importance: high

### A09. Gluing given local descriptions vs existence of a whole from alternatives
- kind: lean-result (3.1, 3.4a) + counterexample (3.3) + paper-proof (3.4b)
- origin: Steward (Fable second-draft return)
- sources: BII:92–116; SDF:314–337 (`glue`, `glue_necessary`, `glue_unique`); VER:66
- books: II (3)
- statement: (3.1) Blocks B_i ⊆ S, descriptions s_i : S → V. A single t agreeing with s_i on each B_i exists iff s_i = s_j on B_i ∩ B_j; unique on ⋃B_i. (3.3 counterexample) S={a,b,c}, V={0,1}, blocks {a,b},{b,c},{c,a} with alternative sets "equal on {a,b}", "equal on {b,c}", "different on {c,a}": pairwise consistent, multiplicity 2 everywhere, no jointly admissible whole. (3.4a separator product) blocks cover S, multiplicity ≤ 2, pairwise consistent, each A_i ≠ ∅, and within each part any target matched on each overlap separately is matched by one alternative on all ports ⇒ a whole exists (instance of inherited `Propagation.Joint.serial_of_blockSerial` with constraints constant in the input). (3.4b running intersection) parts ordered so each B_i (i>1) meets the union of earlier ones inside a single earlier block B_{p(i)}, each alternative of B_{p(i)} agrees on the overlap with some alternative of B_i, A₁ ≠ ∅ ⇒ a whole exists. Proof of (b): choose s₁; inductively choose s_i agreeing with s_{p(i)}; for j<i, B_i∩B_j ⊆ B_{p(i)} so s_i = s_{p(i)} = s_j there; glue by 3.1. Neither condition is necessary.
- evidence/status: 3.1 Lean; 3.4(a) Lean against full source (`Full.whole_of_separatorProduct`, in a `FullChecks.lean` not present in my portion); 3.4(b) paper + finite (three shapes exhaustive, fourth 1% sample) — unformalized.
- why it may matter: "which properties of an assembly can be recovered from summaries of its parts" is posed as a Book I record question (BII:116); 3.4(b) is a tree-decomposition/junction-tree style result awaiting Lean; an exact (necessary and sufficient) criterion is open.
- importance: high

### A10. Stitching theorem and port summaries
- kind: lean-result (6.2) + paper-proof (6.3) + obligation
- origin: Steward (Fable second-draft return); obligation restated by MathTest06 Steward and Governor 2026-11-16
- sources: BII:169–179; SDF:358–375 (`Shared`, `Stitched`, `reflTransGen_of_stitched`, `stitched_of_reflTransGen`); VER:67; A06:235; series/MathTest/MathTest06/CASE_EVIDENCE.md:244; commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:15
- books: II (6.2, 6.3)
- statement: Blocks (B_i), local relations R_i ⊆ B_i×B_i, R = ⋃R_i; p is shared if it lies in two distinct blocks. (6.2) x R* y iff x = y or there are parts i₁..i_m and x = p₀,…,p_m = y with p_{j−1} R_{i_j}* p_j and every intermediate p_j shared. (6.3) With port summary σ_i = R_i* restricted to shared bearers of B_i and Σ = ⋃σ_i: x R* y iff x=y, or x R_i* y for some i, or ∃ shared p∈B_i, q∈B_j with x R_i* p, p Σ* q, q R_j* y. Hence reach across an assembly is a function of every part's port summary plus the two end parts' local relations; membership alone does not supply σ_i (assemblies 𝒜/ℬ: same membership and ports, Run's summary {c→d,c→f,d→f} vs {d→f}).
- evidence/status: 6.2 Lean (arbitrary index sets, classical on index equality; hypothesis R_i ⊆ B_i×B_i used exactly once). 6.3 paper from 6.2 + 30,000 random assemblies; **"a general Lean port-summary factorization" is recorded as an outstanding mathematical result** by MathTest06 and "remains open" in the Governor's assessment.
- why it may matter: the core Book II compositional interface; MathTest09 showed `Shared` on blocks defined from subjects is just e = d (a justified abbreviation), so the theorem's premise is where evidence must enter.
- importance: high

### A11. Completeness of the closed lift for covers is exactly "overlaps joined"; partial membership open
- kind: lean-result + open-question
- origin: Steward (Fable second-draft return)
- sources: BII:209
- books: II (6.8(f))
- statement: If every bearer has a label, the closed lift (LabelSteps)* is complete (contains Endpoint: some member of g reaches some member of h) iff any two labels sharing a member are joined by lifted steps. So for a cover completeness can fail only at zero-step overlaps. "With unlabelled bearers a chain can also pass through one and no criterion is offered" (first-draft question G-3 answered for covers only).
- evidence/status: Lean `Full.complete_iff_overlap_joined_of_total` (in FullChecks, not in my portion); criterion for partial membership **open**.
- importance: medium

### A12. Forced and possible pairs of a coarse record; lower witness and constrained families open
- kind: lean-result (a–c) + paper-proof (d,e, 8.3, 8.4) + open-question
- origin: Steward (Fable second-draft return)
- sources: BII:311–341; SDF:247–291 (`Rmax`, `Realizable`, `push_Rmax`, `reach_le_of_record`, `possible_of_Rmax`, `ForcedWalk`, `forced_of_forcedWalk`); VER:68–69
- books: II (8.2–8.4)
- statement: r : X → Y, T ⊆ Y×Y realizable (every arrow has occupied ends), 𝓕(r,T) = {R : r(R) = T}. (a) (y,y′) ∈ r(R*) ⇒ y T* y′, both occupied. (b) R_max = {(x,x′): r x T r x′} ∈ 𝓕 and r(R_max*) = T* on occupied labels. (c) a T-walk is *forced* if it has ≥1 step and every internal label has a one-point fibre; a forced walk y→y′ gives (y,y′) ∈ r(R*) for every R ∈ 𝓕. (d) choose arrival/departure points arr_y ≠ dep_y in each fibre with ≥2 points; R_min = {(dep_y, arr_y′) : y T y′} ∈ 𝓕 and r(R_min*) holds exactly at y=y′ occupied or forced walks. (e) status over 𝓕 of "(y,y′) ∈ r(R*)": entailed iff y=y′ occupied or forced walk; excluded iff y unoccupied or ¬ y T* y′; mixed otherwise. (8.3b) over all step relations, the coarse record determines coarse reach iff r is injective or ≤ 2 labels are occupied. (8.4) a T-route lifts for every R ∈ 𝓕 iff each internal entry has a one-point fibre; a pair can be forced while a given route is not: fibres {0},{1,2},{3},{4}, T={0→1,1→3,0→2,2→3}: (0,3) forced via label 2 but route [0,1,3] does not lift in R_min.
- evidence/status: (a)–(c) Lean; **(d), (e), 8.3, 8.4 paper + exhaustive finite only (1,594,728 instances) — "the lower witness (d) is not formalized"**. Scope limitation stated by the draft: if admissible fine relations are constrained (symmetric, acyclic, bounded degree, respecting parts), R_max and R_min may leave the family; only the bound (a) and forcing (c) survive restriction — "the attainment statements … need a fresh argument for each constraint." Open.
- why it may matter: 8.2 became the workhorse of MathTest07 and 09 (registration read as r); MathTest09 showed its one-point-fibre hypothesis is the junction premise itself (I02). The exact status theorem for constrained families is an unaddressed generalization.
- importance: high

### A13. Coarsening unifications (R7, R9, 8.6′, 8.12)
- kind: lean-result
- origin: Steward (Fable second-draft return)
- sources: BII:225–233, 347–355, 367–369, 412; SDF:154–198, 225–234, 415
- books: II
- statement: (R7) for M the incidence of a map r: GroupConnected(M,R) ⇔ FiberConnected(r,R); Sound(M,R) ⇔ ReachExact(r,R); all labels inhabited ⇔ r onto. The equivalence Sound⇔ReachExact is special to maps; general incidences have separate soundness and completeness. (R9) erasure of a context index is exact iff single-context reach is reflexive and transitive, derived from the coarsening theorem via the image index `Img` (removes the universe mismatch; non-circular). (8.6′) for o : A → O, steps S on A, T ⊇ o(S): every T-route is the image of an S-route iff T ⊆ o(S) ∧ RoutesLift(o,S) — the two independent failure modes "introduces a step" and "splices real steps". (8.12) MiddleRecoverable R S is `Determines id (M ↦ R;M;S) id`.
- evidence/status: Lean (`groupConnected_ofMap_iff`, `sound_ofMap_iff_reachExact`, `allInhabited_ofMap_iff_surj`, `erasureExact_iff_refl_trans_via_coarsening`, `routes_realised_iff`, `middleRecoverable_iff_determines`).
- why it may matter: compression candidates; 8.6′'s splice mode is what MathTest07 used with stage as the index.
- importance: medium

### A14. Reuse ledger and duplication findings in the inherited source
- kind: generalization-lead
- origin: Steward (Fable second-draft return)
- sources: BI:161–169, 268, 278; BII:155, 454–484
- books: I, II
- statement: Identified duplicates/instances: R1 `FamilyTransfer.determines_restrict` = I 5.1; R2 refine-record = compose with 3.6(c); R3 `determines_of_agree` = half of 5.5; R4 `not_determined_of_pair` = 3.3; R5 `KeyLevels.Correct` = `HasAnswerKey`; R6 change-preservation theorem = 5.3 after absorbing the family; R8 `Incidences.Inner M R g = Confinement.restrict {a | M a g} R` by `rfl` (two lemmas proved twice); R10–R12 interval trichotomy. BII:60 — "shared members" written inline 21 times in the propagation part without relating blocks to incidence. Where reuse stops: R7 needs right-uniqueness and left-totality of M; "excursion-closed" cannot replace "no exit" in the steps-from-U record unless answers are restricted to U.
- evidence/status: paper ledger; a few checked by `rfl`/`example` in SecondDraft.
- importance: medium

### A15. Boundary of Book II: availability vs passage; six words; deferred material
- kind: later-book-intention
- origin: Steward (Fable second-draft return)
- sources: BII:488–503
- books: II → III (dynamics), IV (interaction), language
- statement: To pass from "connection available" to "something passes" needs (i) a carried quantity with values, (ii) a rule assigning an amount to each connection in a situation, (iii) a junction law (conservation or its failure), (iv) a response law for situation-dependent parts (one-way valve, trap seal), (v) an order of situations. (i)–(iii) ⇒ interaction; (v) ⇒ dynamics. Deciding premises for six words: context→state needs a successor/admissibility relation on C; step→"what happens next" needs reading list index as time; interface→"what crosses" needs an amount on middle pairs; change→succession needs iteration of U along a history; "state" unused; "transfer" splits three ways (matching successors / amounts / sentences). Deferred with reasons: coherent matching of successors on blocks and frozen interfaces; propagation along runs and schedules; sign-convention/transfer-case material; series dividers and five-element chain; balance laws; language and rank.
- evidence/status: design statement. MathTest07 exercised (i)–(v) as a "bounded interaction interface" and concluded it is a missing physical model, not missing mathematics (G06).
- why it may matter: the draft's own list of what Books III/IV must supply and which inherited parts were postponed.
- importance: high

### A16. Remaining small Book II paper items and unread-source limitation
- kind: limitation
- origin: Steward (Fable second-draft return)
- sources: BII:66 (2.5); BII:281–289 (7.4); BI:308; BII:505; VER:27
- books: I, II
- statement: (2.5) multiplicity of a bearer is not monotone in the membership level in either direction (paper examples). (7.4) replacement at coarsened ends — allocated covers, counting condition `replaceable_iff_capCover`, theta family minimally non-replaceable — "statements and introductions read; proofs not read". Large stretches of the inherited source were not reviewed for either book (listed line ranges), and the full-source compile "is not an audit of the source's statements".
- why it may matter: places where the drafts' [S] claims are weakest; "an apparent missing capability may already exist" (strategy note F).
- importance: low

---

# Part 2 — MathTest01–03 (time/threshold cases; later rejected as a discovery test)

### B01. One relaxation law serves interval recharge and pulsed decay (ASI-based)
- kind: lean-result
- origin: Steward (2026-11-15)
- sources: series/MathTest/MathTest01/lean/MathTest01.lean (whole file; summary at lines 6–24); CUR:87
- books: III (state/time/history) as Gen 9 saw it; depends on inherited ASI (`ASIMath.Run`, `ASIMath.RealRate`), not Cascade
- statement: `RelaxLaw k e`: on [a,b], p t − e = (p s − e)·exp(−k(t−s)) for a ≤ s ≤ t ≤ b; it is an `ILaw` (ext, glue, mono proved). `period_run`: decay over [t,t+T] then one injection of size V is a `Run` from x to e^{−kT}x + V. `stored_closed`: after n injections from empty, stored·(1−q) = V(1−qⁿ); `stored_lt_steady`: finite peaks < V/(1−q). `post_peak_damaging_iff`: 2V < V/(1−q) ⇔ q > 1/2; `pre_peak_damaging_iff`: 2V < qV/(1−q) ⇔ q > 2/3. `relax_rbound`: a relaxation segment satisfies the rate bound ρ = k|x−e|, so the inherited first-crossing theorem applies (`relax_first_crossing`: start below θ, end ≥ θ ⇒ exact first crossing τ with θ − x ≤ k|x−e|(τ−a)).
- evidence/status: compiled in an isolated build (qualified by a Git execution breach); accepted by Will "at the assessed scope" as working evidence (commissions/MathTest03/decisions/MathTest01-02_ACCEPTANCE.md:5). No sorry by my grep.
- why it may matter: a worked ILaw instance and threshold algebra for a later time/history book; needs ASI sources (outside my portion).
- importance: medium

### B02. A cut at an event instant admits both pre- and post-event presents; the side must be recorded
- kind: counterexample + lean-result
- origin: Steward (MathTest01/02, 2026-11-15); independently recomputed by reviewer
- sources: series/MathTest/MathTest01/lean/MathTest01.lean:17–21 (`cut_at_injection`); series/MathTest/MathTest02/lean/MathTest02.lean:60–83; series/MathTest/MathTest02/evidence/INDEPENDENT_REVIEW.md:23–31
- books: I (determination) applied to III
- statement: For a periodic pulse history with retention q ∈ (0,1) and injection V, query "steady post-injection peak V/(1−q) > 2V" (depends on q only). An instrument returning the stored value at an injection instant with the side forgotten does not determine the query: reading x is a post reading of history q=1−V/x (answer [x > 2V]) or a pre reading of a history with peak x+V (answer [x > V]); they disagree exactly for 1 < x/V ≤ 2 (witness: x = 1.5V from q = 1/3 post, not damaging, and q = 0.6 pre, damaging). The side-tagged record (side, x) determines it with key g(pre,x) = [x > V], g(post,x) = [x > 2V], algebraically exact for q ≠ 1. The inherited `Run.cut` forces neither witness; nothing in `Dyn`/`Run` fixes periodicity or peak selection.
- evidence/status: paper + numeric (reviewer CONFIRMED X1-1..3); Lean wrappers are generic (case facts as hypotheses) — the key's correctness is not formalized (series/MathTest/MathTest03/review/CORRESPONDENCE_REVIEW.md:34–36).
- why it may matter: concrete requirement for any event/cut semantics: a readout at an event time is two-valued unless side-tagged.
- importance: medium

### B03. Endpoint, cut and cap: what retained levels determine about threshold crossing
- kind: counterexample + paper-proof
- origin: Steward (MathTest02); reviewer qualifications
- sources: series/MathTest/MathTest02/lean/MathTest02.lean:19–58; series/MathTest/MathTest02/evidence/INDEPENDENT_REVIEW.md:5–22; CUR:88–90
- books: I applied to III
- statement: Piecewise-constant forcing, linear relaxation per segment. (i) The outer-endpoint record (first and last level) conflates "ever reaches threshold θ" (two schedules, same endpoints, one crosses). (ii) The record of all segment-boundary cuts determines "reaches θ" with key [θ ≤ max cut], because each constant-forcing segment is monotone; uncapped, the cut record is injective on schedules (each segment's forcing is recovered from consecutive cuts), so it determines every question. (iii) With a ceiling (clamp), two schedules can have identical cut records and different first-crossing times and durations: cuts no longer determine time questions, though reach is still determined. (iv) "reach = level ≥ θ" vs "positive time above θ" differ on a schedule touching θ only at one instant. (v) Reviewer: the rate-bound first-crossing theorem cannot detect an interior excursion that returns below θ by the next cut (tent function with equal cut values); monotonicity is sufficient not necessary — a rate bound ρ alone gives peak ≤ (h_a + h_b + ρL)/2, so cuts both more than ρL/2 below θ exclude a crossing ("weak but real" margin route).
- evidence/status: paper + 40-digit recomputation; Lean file is a set of generic wrappers, compiled later in MathTest03. Accepted at assessed scope.
- why it may matter: explicit statement that "the proposed reusable link from ASI histories to threshold queries remains open, including the distinction between a momentary event level and positive duration" (ACCEPTANCE.md:6). The needed bridge was named "a monotone-segment cut key linking ASI runs to Cascade determination" (CUR:90). Never built.
- importance: medium

### B04. The "contrary strategy" (why MathTest01–03 were rejected as discovery)
- kind: limitation
- origin: Owner (rejection, 2026-11-15/16: "I don't reject the findings of MathTest03. I reject the test") + Governor (analysis)
- sources: commissions/MathTest04/basis/MathTest03_REJECTION_DIRECTION.md:3; commissions/MathTest04/basis/MathTest03_TEST_REJECTION.md:5–25; series/MathTest/MathTest03/review/CORRESPONDENCE_REVIEW.md:34–36
- books: method (all books)
- statement: Pattern to avoid (Governor's wording): "start with a supplied model, solve within it, attach a downstream Cascade implication, then treat a check of that implication as evidence that the project modeled the physical case." Reviewer's concrete form: all seven MathTest02 theorems are generic wrappers whose case facts are hypotheses; where the key g is universally quantified the hypothesis already is the conclusion. Replacement discipline (Governor proposal, provisionally accepted by Will for trial): the unit is one mathematical question across varied case families; "a paper counterexample with warranted physical alternatives can do more discovery work than compiling such an implication"; distinguish absent observation / questionable idealization / existing construction needing a bridge / gap in mathematics. Sequence proposed: Book II questions test Book I by making identity matter to membership/overlap/route; "a Book III question then asks which presents and changes are admitted for a specified organization"; extend to Book IV "when these cases expose a precise question about physical interaction, such as what makes a shared connection conserve something or what makes storage and discharge determine a history."
- evidence/status: Owner rejected the test; interpretation accepted provisionally.
- why it may matter: explains the standing of B01–B03 and gives Governor-origin later-book question templates.
- importance: medium

---

# Part 3 — MathTest04–06 (same bearer with open identity; grain; organization)

### C01. Criterion for "same bearer, identity open" and the product obstruction
- kind: lean-result
- origin: Steward (MathTest04, 2026-11-16); question posed by Governor under Will's approval
- sources: A04:9–20, 120–128; series/MathTest/MathTest04/MathTest04.lean:44–145
- books: I (1, 2.2, 8)
- statement: Common carrier X; F ⊆ X×X the jointly admissible referent pairs with observations held fixed; `Same p := p.1 = p.2`, `FirstIs a p := p.1 = a`. (1) `same_entailed_iff_sub_diag`: Entailed F Same ⇔ F ≠ ∅ ∧ F ⊆ diagonal. Same-and-open ⇔ F nonempty, sub-diagonal, first marginal non-singleton. (2) `product_same_entailed_iff`: for a product family S×T, Entailed Same ⇔ ∃x, S = T = {x}; `product_not_same_and_open`: on a product, Entailed Same and MixedAnswers (FirstIs a) never coexist. (3) `keyedRejoin_is_product` (by `rfl`): at a fixed key value k, inherited `KeyedRejoin key f g k` is the product of the two keyed marginals; hence `keyedRejoin_same_entailed_iff`, and `open_common_registration_not_keyedNoSpurious`: if key o = key o′ and r o ≠ r o′ then ¬KeyedNoSpurious key r r. (4) `registration_same_entailed_iff`: for F = Reg U r₁ r₂ = {(r₁ o, r₂ o) : o ∈ U}, Entailed Same ⇔ U ≠ ∅ ∧ r₁ = r₂ on U; `registration_identity_mixed_iff`; `common_registration_same_and_open`. (Every F has this form with U = F — a restatement.)
- evidence/status: Lean, 14 theorems, axioms none/propext/Quot.sound, compiled against inherited Cascade; not accepted. Frozen premises P1–P4 (A04:122–128): P3 = product premise (records linked only via separate admissible sets or a shared label/key); P4 = registration premise (both records produced on one occasion registered to one body).
- why it may matter: "identification is the only route through separate records"; a shared name/label/key cannot support same-without-which. MathTest09 later showed `Reg U r r` supplies sameness by writing one map twice (I04).
- importance: high

### C02. Common bearer is strictly weaker than common origin; `Determines` with a constant record misreads the empty family
- kind: counterexample (Lean)
- origin: Steward (MathTest04); first rewritten after reviewer objection
- sources: series/MathTest/MathTest04/MathTest04.lean:108–116, 199–213; A04:20, 61, 72, 105
- books: I (2.2, 3, 8.7)
- statement: (a) `coBearer_without_coOrigin`: O = Bool×Bool, key o = o.1, ref o = !o.1. Every same-key pair of occurrences has one bearer, yet inherited `CoOriginSound key ref ref` fails (two distinct occurrences share key and value; via `coOriginSound_iff_separating`). (b) `constRecord_determines_empty`: the empty family "determines" every question under the constant record while its status is `Inconsistent` — so for held-fixed observations the four-status vocabulary, not `Determines`, is the right instrument. (c) `controls_are_source_pair`: the diagonal/crossed controls on Bool are the inherited pair (id,id),(id,not) of `no_reconstruction_from_projections` — equal marginals, different joint families.
- evidence/status: Lean.
- importance: medium

### C03. Open Book II question: does stitching through two shared bearers use a coupling as registration or assume identification?
- kind: open-question
- origin: Steward (MathTest04 proposal, 2026-11-16)
- sources: A04:130; CUR:73
- books: II (2.4, 6.2) testing I
- statement: Two parts g,h with |B_g ∩ B_h| = 2. Each records "the port where it meets the other" as incidence pairs (x,g),(x′,h); the evidence is one physical coupling. Does the 6.2 requirement ("a route through a shared bearer must use the same bearer under both names") use the coupling as a common registration (P4, giving the diagonal over the two shared bearers), or assume the shared bearer is identified? Test: build the two-shared-bearer example and check whether a route can be lifted with the port left open.
- evidence/status: never run as posed. Partially answered by MathTest09's chamber branch (route entailed with port identity open given body count + part law; I03) and by ∀∃ vs ∃∀ (I05). The series close-out says a question MathTest recommended "carries no priority" (CUR:3).
- importance: medium

### C04. Coverage limit: no drawn case warranted same-with-open-identity; co-production evidence is what is missing
- kind: limitation / opportunity
- origin: Steward (MathTest04), reviewer-corrected
- sources: A04:22–32, 175
- books: I
- statement: Over five drawn families no actual evidence gave a sub-diagonal non-identifying family; the one candidate was protocol-conditional (two readings "at one device" would give the diagonal; the text admits the crossed pair). Adverse shapes observed, abstractly: a shared label with possibly common provenance; a discriminating attribute plus an undiscriminated "others" pair; a type-level common cause; a shared table label across different table sets. Suggested: a future draw targeting cases with co-production evidence (shared test events, one-instrument records) to test P4 on real observations.
- evidence/status: observed limit; not followed up within MathTest (MathTest06/07 again found same-open only in stipulated controls: A06:47).
- importance: medium

### D01. Owner lead: separate identities for bearer, location and role — and not only those
- kind: opportunity
- origin: Owner (direction relayed 2026-11-16; exact quote); Governor (examples and indexing hypothesis)
- sources: commissions/MathTest05/reissue/authority/OWNER_DIRECTION.md:7; commissions/MathTest05/reissue/authority/Gen9_Governor_Relay_Bearers_and_Organization.md:15–29; CUR:62
- books: I, II, III, IV
- statement: Owner, verbatim: "We need to be open to more things than identifier location and role. We can't say what a bearer is yet, and we can test them but we can't limit ourselves to them." Governor relay (marked "proposed controls … a design hypothesis"): for two records ask separately whether evidence forces the same physical bearer, the same location, or the same role in the assembly; an identifier is evidence about a referent whose usefulness depends on what it was assigned to and its scope. Controls: wall bay (one sheet vs two; replacement), pump (moved vs replaced), service line (replacement on same alignment vs bypass with old pipe abandoned). Indexing hypothesis: assignments of a bearer to a place/connection/role can have a period of validity; whether identifiers, locations, roles serve as unique keys is "a claim about a stated family of cases". Proposed future check: can a representation tell which material is still present, which line is currently connected, and which line a dated material observation concerns — with a case leaving one of the three open. Per-book questions: II which memberships/adjacencies/connections/roles are preserved; III what belongs in each history across an edit; IV which connected bearers participate in the interaction.
- evidence/status: MathTest05 tested the service-line control with a finite rows-and-keys script (passes at that one control; D06).
- importance: high

### D02. Status is monotone in the question; exact grain-transport table for a fixed map
- kind: lean-result
- origin: Steward (MathTest05, 2026-11-16)
- sources: A05:7–16; series/MathTest/MathTest05/MathTest05.lean:74–120, 126–140
- books: I (2.2, 5.2)
- statement: If φ w → ψ w on F: Entailed F φ ⇒ Entailed F ψ (`entailed_of_imp`); Excluded F ψ ⇒ Excluded F φ; MixedAnswers F ψ ⇒ MixedAnswers F φ ∨ Excluded F φ. For subjects s₁,s₂ : W → X, `Same s₁ s₂ w := s₁ w = s₂ w`, and a fixed π : X → Y: entailed fine same ⇒ entailed coarse same (`entailed_coarse`); excluded coarse ⇒ excluded fine; mixed coarse ⇒ fine mixed or excluded; `sameOpen_fine_of_coarse`: fine sameness entailed ∧ SameOpen at coarse grain ⇒ SameOpen at fine grain. Counter-witnesses: coarsening can close an open identity (two possible common sheets, one bay: `sameOpen_not_coarsened`); coarse entailed with fine excluded (`coarse_entailed_fine_excluded`). Note: Book I 5.2 (coarsen the question κ∘q) does not cover "π s₁ = π s₂", which is not of that form. The Steward "did not find" status monotonicity in the inherited `QuestionStatus` sections checked.
- evidence/status: Lean (43 theorems in file; 26 axiom-free); not accepted.
- why it may matter: a small general lemma apparently absent from inherited Book I; the transport table is the hierarchy/grain interface between Books I and II.
- importance: high

### D03. Outside the fixed-map table: alternative-dependent maps, per-record boundaries, continuity conventions
- kind: counterexample + dependency-unestablished
- origin: Steward (MathTest05); Governor adversaries (GBT:52); Steward (MathTest06 generalization)
- sources: A05:14–16, 34, 69–72; series/MathTest/MathTest05/MathTest05.lean:152–212; GBT:50–52; A06:49–62; series/MathTest/MathTest06/MathTest06.lean:297–372; A06:238
- books: I ↔ II, III
- statement: (a) Continuity convention: assemblies = housing × motor; identity carried `byHousing` or `byMotor`. With all physical facts fixed, "same assembly" for (moved pump) and (replaced-in-place pump) flips with the convention (`sameAsm_by_convention`); indexing alternatives by convention with a constant record conflates it (`physical_facts_conflate_sameAsm`). "Which convention a record uses is evidence about the record, not about the objects." (b) MathTest06: for π : W → X → Y varying with the alternative, define `Stable F π s := ∀ w w′ ∈ F, s w = s w′ → π w (s w) = π w′ (s w′)`. Then `sameOpen_fine_of_coarse_stable`: Stable ∧ fine sameness entailed ∧ coarse SameOpen ⇒ fine SameOpen (generalizes D02; a fixed map is stable). `entailed_coarse_shared`: a map shared inside each alternative carries per-alternative equality upward even if it varies between alternatives. With record-specific maps π₁,π₂: upward transport needs `AgreeOn` (π₁ w (s w) = π₂ w (s w)), which given fine sameness restates the conclusion — its content is an independent warrant. Counterexamples: one known pump that is lead in one alternative and backup in the other (`pump_role_open_identity_fixed`: roles agree within each alternative, role open across them, identity fixed — downward transport of open identity fails); a witnessed role swap (`swap_physical_same_role_differs`: same physical subject, different role subjects — upward transfer fails for record-specific stage maps); stage-tagging subjects changes the question (`stageTag_excluded`).
- evidence/status: Lean. **Open (explicit): "Sharp necessary conditions for grain transport with varying maps"** — only sufficient packages and counterexamples (A06:238). "A continuity relation for wholes" is "mathematics absent from the sources checked" (A05:72).
- why it may matter: the precise place where hierarchy (part/whole, role assignment) interacts with identity; Book III dependency.
- importance: high

### D04. Same-open as a Book I verdict pair; retained records and open fibres
- kind: lean-result
- origin: Steward (MathTest05)
- sources: series/MathTest/MathTest05/MathTest05.lean:34–63; A05:17
- books: I (2.2, 3.1, 3.2)
- statement: `SameOpen F s₁ s₂ := Entailed F (Same s₁ s₂) ∧ ∃ w w′ ∈ F, s₁ w ≠ s₁ w′`. `sameOpen_iff_conflates`: SameOpen ⇔ Entailed Same ∧ Conflates (adm F) (constant record) s₁. `determines_iff_no_open_fiber`: if sameness is entailed, a retained record ρ determines the common bearer s₁ on F iff no fibre {w ∈ F : ρ w = b} is SameOpen.
- evidence/status: Lean. Coincides with MathTest04's criterion (Steward disclosed prior exposure to the MathTest04 summary).
- importance: medium

### D05. Matched-feature warrant
- kind: lean-result
- origin: Steward (MathTest05); "matching physical feature" suggested in Governor relay
- sources: series/MathTest/MathTest05/MathTest05.lean:220–235, 263–300; A05:33
- books: I (1.2)
- statement: `entailed_same_of_injective_match`: if F ≠ ∅, every admissible alternative takes both subjects from a candidate set C, the feature values match (δ(s₁ w) = δ(s₂ w)), and δ is injective on C, then sameness is entailed. `match_admits_two_of_not_injOn`: if δ is not injective on C, the family of all δ-matching pairs from C admits different subjects. Controls: a through-body feature leaves two whole-sheet alternatives (same sheet, identity open — premise assumed); a seam excludes; a matching print line is not injective on candidates; temporal reading (possible replacement between inspections) is mixed.
- evidence/status: Lean; the physical premise (feature is through-body, mark is unique over a stated population and period) is a named missing case-to-math connection (A05:65–68).
- importance: medium

### D06. Carried premise P-MT05 and the per-book questions it raises
- kind: open-question
- origin: Steward (MathTest05)
- sources: A05:78–91
- books: II, III, IV
- statement: P-MT05: two intervention records concern one persisting defect (equivalently, the later, finer localization identifies the earlier record's subject). With it, the locus grain gives same bearer with identity open; without it, mixed at every non-degenerate grain. Questions retained — II: which memberships survive replacements/cuts; does "branch ⊂ side" need a period of validity; can knowledge of the assembly (where the cut was, what a valve isolates, whether the distribution is a tree) warrant a common subject, or does Book I need a finer distinction between *isolation* and *membership*? III: to which bearer does a running history belong when it crosses replacements; what correspondence could carry "the defect" across a self-stop or "the side" across a component replacement? IV: which bearers take part in the flow during each closure test (a crossflow changes what a closure isolates).
- evidence/status: carried forward; the kitchen adverse check in MathTest06/07 kept the localization conditional on four premises (F08).
- importance: medium

### D07. Rows-and-keys representation hypothesis (finite test only)
- kind: opportunity
- origin: Governor (hypothesis, D01); Steward (test)
- sources: A05:103–115
- books: I/II representation; III
- statement: Separate rows for bearers, alignments and roles; occupancy and connection assignments carry validity periods; an unknown end has a known lower bound; a record links to a bearer only when exactly one bearer satisfies its located evidence at its date. On the service-line variants it preserves the right ambiguity (same-alignment replacement: "old pipe present" mixed; an undated record is a family over its possible dates — the date is what links it). Adverse runs kept: unknown end of occupancy made earlier presence unknown (fixed by a lower bound); "undated" as a single date NOW was wrong.
- evidence/status: regression test against stipulated expectations at one control; "settles neither subject types nor a schema."
- importance: low

### E01. Applicability before answer; guard co-reference by a present common bearer
- kind: generalization-lead
- origin: Governor (bearer strategy tests, 2026-11-16); reviewer; adopted as exposition by MathTest07 Steward
- sources: GBT:38–48; commissions/MathTest06/basis/governor/REVIEW.md:8; W07:379
- books: I (2.2, 3.1, 4.1, 6.1)
- statement: For a question that may not apply (subject absent in some compatible cases), use an optional answer type and report in order: consistency of the original family; the status of the guard "subject exists"; the status of the yes/no answer on the inhabited applicable subfamily. Five distinct outcomes: ∅ (inconsistent); defined throughout and mixed; {none} (subject absent throughout); {none, yes} (applicability open, yes whenever applicable); material open though the subject exists. This differs from Book I 4.1's partial key (about which *record values* occur). "Comparing two optional references by bare equality would make two absent subjects a common bearer. Guard co-reference by requiring an actual present bearer common to both." Also: giving every unlisted subject the same "other" token can falsely equate distinct unlisted bearers (GBT:83).
- evidence/status: finite controls; MathTest07 used it ("no first receiver" kept apart from "mixed"; a record's subject valued in X ∪ {none, plural}); MathTest08 `Pairing.optFiber` results formalize part (H06).
- why it may matter: a definitional pitfall for any formal `Same` over partial references.
- importance: high

### E02. Subject possibilities and organization possibilities must be stored jointly
- kind: counterexample
- origin: Governor (2026-11-16)
- sources: GBT:68–85
- books: I (8), II (7.2)
- statement: Families {(A,A),(B,B)} and {(A,B),(B,A)} for (record subject, first receiver) have equal marginals; "was the record's subject the first receiver?" is entailed in one and excluded in the other, so separate storage of the subject family and the organization family loses the verdict. A stage-combination middle {(a1,b1),(a2,b1),(a2,b2)} lacking (a1,b2) is not difunctional, so no single common equality key presents it (Book II 7.2); an explicit middle retains it.
- evidence/status: finite controls.
- importance: medium

### E03. Proposed capability: a local interface summary that certifies answers across unenumerated completions
- kind: opportunity
- origin: Governor (2026-11-16)
- sources: GBT:102–108; commissions/MathTest06/basis/governor/REVIEW.md:15
- books: II (5, 6.3, 7, 8.2, 8.14)
- statement: "Can a local interface summary certify an answer across admissible completions, including concealed or replaced members, while preserving the correlations a later observation needs?" A new construction would earn its place by computing the same verdict from validated local records without enumerating all organizations, or by certifying an answer over an open candidate scope. The Governor notes Book II 8.14's exact bounds need the full interval hypothesis, "which a correlated family need not satisfy"; and concludes "the unresolved capability is an evidence-to-summary construction and its guarantee … no missing abstract theorem for the finite families already supplied."
- evidence/status: MathTest06 answered a first instance with the boundary lemma (F01) and a rule-based summary validated on 32 settings (F06); the general construction is open.
- importance: high

### F01. Boundary (first-exit) certificate without enumerating the interior
- kind: lean-result
- origin: Steward (MathTest06, 2026-11-16); retained by Governor as a working result
- sources: series/MathTest/MathTest06/MathTest06.lean:479–506; A06:107; commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:8
- books: II (5.3)
- statement: `ExitsAt U R D := ∀ a b, a ∈ U → R a b → b ∉ U → b = D`. `reach_drain_of_exitsAt`: ExitsAt U R D, s ∈ U, b ∉ U, R* s b ⇒ R* s D (induction on the chain; first exit). `drain_entailed`: for organizations Rel : Org → X → X → Prop, family F ≠ ∅, a subject s : Org → X possibly varying with the organization, if ∀ o ∈ F: s o ∈ U, ExitsAt U (Rel o) D, and (liveness) s o reaches some point outside U, then Entailed F (fun o => (Rel o)* (s o) D). Liveness is a separate premise (a capped/dead-end interior satisfies the certificate and fails it); an untraced exit defeats ExitsAt (`untraced_outlet`).
- evidence/status: Lean; Governor: "recommend qualified retention … as working results"; no formal acceptance. Reused in MathTest07 (BOUND + FREE).
- why it may matter: a confinement-style theorem that certifies a status for an *unnamed, varying* subject — first concrete answer to E03; candidate for Book II confinement chapter.
- importance: high

### F02. Earned route: minimal sufficient evidence sets, and what a label-only record manufactures
- kind: paper-proof (finite) + lean-result
- origin: Steward (MathTest06, MathTest07); reviewer (tee rival)
- sources: A06:12–33, 112–118; A07:35–49; W07:88–131; series/MathTest/MathTest06/MathTest06.lean:45–64, 199, 281
- books: II (5.3, 6.2, 7.1, 8.2), I (3.2)
- statement: `FirstReceipt Inlet R t i`: i is an inlet reached from t along R cut at inlets (`cutAt Inlet R a b := ¬Inlet a ∧ R a b`); monotone in R; obtained through a stitched chain or through an explicit middle (`firstReceipt_of_stitched`, `firstReceipt_through_middle`). `shared_bearer_is_eq_middle`: the shared-junction form is the equality middle of 7.1. Abstract result: a unique-first-receiver verdict is warranted when (i) a stage-matched chain of local connections composes through named middles or shared bearers, (ii) exclusivity is certified by a confining (no-exit) set, (iii) coverage by boundary evidence, (iv) each link dated to the queried stage. Removing the junction observation yields a conflated pair under any record not keeping the middle; a record keyed by part labels loses exactly the port identity (`labelRecord_conflates`: the closed lift joins source to both receivers because the chain meets at a label whose fibre has two points — Book II 8.2 "not forced"). Over 2,304 organizations per stage (MathTest07) the unique inclusion-minimal sufficient set had six items, one per premise kind; "A is among first receivers" needs only four. A view at the junction mouth does not exclude a tee further along.
- evidence/status: finite enumeration + Lean on small closed models; stipulated control only; candidate space excludes some cross-connections (limits A06:161–165).
- importance: medium

### F03. No individuating characteristic is "first": incomparability of body, role, socket under edits
- kind: counterexample
- origin: Steward (MathTest06); Governor qualification (relative to tracking criterion and edit menu)
- sources: A06:64–71; commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:9; commissions/MathTest06/COMMISSION.md:48–54
- books: I (bearers), II (roles), III (edits)
- statement: For a tracked subject and an edit menu, a characteristic's preservation set is the set of edit pairs on which it keeps its value. On the socket-tracked subject: material identity and role are incomparable (rerouting keeps body, moves role; replacement keeps role, changes body). On both tracks: kind ⊋ role ⊋ anchored whole-connection profile. On the body-tracked subject: socket ⊋ role on the issued edits; incomparable once a relocation edit is added. "A universal 'first' bearer characteristic is an open hypothesis" (commission); result: bounded incomparability.
- evidence/status: stipulated controls, finite.
- importance: medium

### F04. Topology does not determine role; a paired dated record does
- kind: counterexample (Lean)
- origin: Steward (MathTest06)
- sources: series/MathTest/MathTest06/MathTest06.lean:442–465; A06:73–75, 237
- books: I (8.8), II, IV
- statement: A duplex structure with fields `setting` (controller channel) and `wiring` (channel→pump); `leadOf` is their composite. The hydraulic record (constant) conflates lead; the setting alone conflates it; the wiring alone conflates it; the pair determines it (`setting_wiring_determine_lead`) — a physical instance of Book I 8.8 (the pair determines a question neither record determines). "Lead as first activation under stated float conditions" is a further, dynamics-level question, left open.
- evidence/status: Lean.
- importance: low

### F05. Rule-based staged summary vs exact joint family; where it failed under Governor probes
- kind: failed-formulation / limitation
- origin: Steward (construction); Governor (adverse probes, 2026-11-16)
- sources: A06:95–110; commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:13–17
- books: I (6.3), II
- statement: A summary of ≤ 6 facts (coverage on the source side, boundary exhaustiveness, liveness of unnamed receivers, closure of the junction region, hidden-junction set) never read interior variants; over 32 evidence settings it was never wrong and withdrew only at exact "mixed"; equality with the exact joint family in the fully evidenced setting; Lean `summary_status_exact` instantiates inherited `Grain.status_of_represented`. Governor's adverse variants: (1) with extra evidence fixing an old record to A, exact status is entailed while the summary still says mixed (incomplete); (2) with an empty middle set (outside the 32 settings) exact status is *inconsistent* while the summary can say entailed (unsound on inconsistency); (3) the reroute test rebuilt a single-stage family and so could not verify preservation of an older record's subject — "the longitudinal test [is] outstanding". Also: the Lean theorem concerns "A is a first receiver" (membership), not unique first receipt.
- evidence/status: summary retained only as closed-model evidence; "general port-summary factorization remains open."
- why it may matter: concrete failure modes any summary/certificate construction must handle (inconsistency, later evidence, longitudinal reference).
- importance: medium

### F06. MathTest06 remaining obligations (named later questions)
- kind: obligation
- origin: Steward (MathTest06)
- sources: A06:233–238; series/MathTest/MathTest06/CASE_EVIDENCE.md:238–244
- books: II, III, IV
- statement: Membership — general Lean port-summary factorization (Book II 6.3) and a staged record of every link. Continuity — a correspondence for bodies across replacement (Book III): when does a socket/installation record carry to the material body? Dynamics/interaction — P_flow (an open path to a breach gives metered flow) and CAUSE (a stop was caused by the intervention) as consequences of flow laws and instrument response. Mathematics — sharp necessary conditions for grain transport with varying maps. Representation lacking — stage on every link, not only on records; stage-indexed role assignment rather than stage-tagged subjects; port identity in part records; the record–organization correlation kept jointly.
- evidence/status: all open at Gen 9 end as far as my portion shows.
- importance: high

---

# Part 4 — MathTest07 (observation-first worked account)

### G01. Owner direction: start from observations; state change can establish organization; dependency order without a circle
- kind: opportunity (Owner intention)
- origin: Owner (direction, 2026-11-16, quoted in full in the source)
- sources: commissions/MathTest07/basis/OWNER_DIRECTION.md:11–27
- books: I, II, III, IV; rewrite of Book I
- statement (Owner's points, close paraphrase with key quotes): Book II "has mathematics for reasoning from an organization once we have specified the bearers, memberships, and connections. An inspection often starts with those very things in question." Wanted: what evidence warrants a join, which alternatives survive when it is hidden, what can still be concluded across alternatives (two routes may reach the same downstream collector while the first receiver is undetermined). "State change can establish organization and refine bearers" — a switch/response intervention; "Flap motion and measured exhaust are different observations. A shared route, a separate control signal, and a flap responding to air pushed through a duct can have different implications even when some of the visible motions agree." "That is the kind of refinement I expect every book to be able to make. Organization can establish membership or role. State and history can give us evidence of connection, continuity, or change. Physical interaction can tell us which parts actually participate and by what mechanism." Reason in both directions (observation → surviving arrangements; surviving alternatives → discriminating observation). "The order in which an inspector learns things and the order in which mathematical definitions depend on one another can differ. A later-book result about a response over time can supply evidence for an earlier-book claim about organization or reference. We still need to be able to trace the justification without a circle." "If the tests produce stable mathematics, we may ask Fable to rewrite Book I."
- evidence/status: carried out as MathTest07; decision on rewrite reserved to Will.
- importance: high

### G02. Seven-layer dependency account; the induced family; five premise kinds
- kind: generalization-lead + lean-result
- origin: Steward (MathTest07, 2026-11-16), after two review phases
- sources: W07:28–61; A07:15–33; series/MathTest/MathTest07/MathTest07.lean:38–61
- books: I (opening), II
- statement: Layers, each defined only from earlier ones: L0 observation event (act, stage/setting, instrument, anchors, outcome value); L1 anchors and a registration map r : fine bearers → places fixing the grain at which an event's end is registered; L2 candidates H (per stage an organization on a common carrier with stage-specific presence; response laws; the reading and reference of each older record; unnamed bearers; background); L3 for each event e an outcome map ω_e : H → V_e *computed from the candidate* at e's own stage; L4 family F = {h : ∀e, ω_e h = observed value} — a record fibre; L5 questions q : H → answer with status over F, applicability reported first; L6 a next test t determines q on F iff its outcome record does. Acyclicity rule: no question appears in the definition of an outcome map or family; the relation sought is a component of every candidate and becomes a claim only as a status. Lean: `Induced obs o := {h | obs h = o}`; `settled_of_factor` (q a function of obs and fibre nonempty ⇒ entailed or excluded); `mixed_of_two`. Every consequential exclusion in three cases used one of five premise kinds: P1 registration grain, P2 response/operating law, P3 closure (no other path/outlet/source/actuator), P4 stage match, P5 non-coincidence.
- evidence/status: worked on stipulated controls; Lean lemmas trivial but checked; reviewer forced the rule "no outcome map used to infer an answer is defined as that answer" after finding several that were (A07:177–181). Governor accepted MathTest07 "with qualifications" as four findings (disposition prepared, not seated: A08:140–152).
- why it may matter: the template for "Book I opens with events, registration, candidates, induced families before bearers" (G08).
- importance: high

### G03. Forcing from the observed direction only; point vs region registration
- kind: lean-result + counterexample
- origin: Steward (MathTest07); reviewer phase 2 corrected the claim from "removes" to "decomposes"
- sources: series/MathTest/MathTest07/MathTest07.lean:95–193; W07:116–131, 390
- books: II (8.2, 6.2, 7.1)
- statement: `forced_of_forcedWalk_observed`: r : X → Y, R on X, T on Y. If every recorded coarse arrow is realized (∀ b b′, T b b′ → Relation.Map R r r b b′ — only the *observed* direction, not r(R) = T) and there is a forced walk b → b′ in T (internal labels have one-point fibres), then Relation.Map R* r r b b′. `point_registration_forces`: with trace ends registered to a junction place holding one fine bearer, every fine organization realizing the two observed traces joins source to target. `region_registration_mixed`: registering the same two traces only to a region holding two fittings leaves "source reaches target" MixedAnswers over all R with that exact record (witnesses `Rjoined`, `Rsplit`: first trace arrives at v₁, second leaves from v₂). Consequence: Book II 6.2/7.1 used directly "take the join as a premise"; 8.2 with r read as registration *decomposes* that stipulation into an observation (contact registration of both ends) plus a stated one-node premise with its own warrant (a trace through the place, a view inside it); a fitting registered by contact could still be two non-communicating ports.
- evidence/status: Lean (uses `SecondDraft.ForcedWalk`). MathTest09 sharpened: the one-node premise is exactly 8.2's `hm`, relocated not derived (I02).
- importance: high

### G04. Splice across stages; persistence must cover every component the question reads
- kind: counterexample + lean-result
- origin: Steward (MathTest07)
- sources: series/MathTest/MathTest07/MathTest07.lean:201–257; W07:148–165; A07:51–53
- books: II (4.6, 8C, 8D) with stage as index → III
- statement: A two-stage history `Hist : Stage → Node → Node → Prop` in which each dated record is true at its own stage, the stage-erased union composes a route (`erased_route : MixedReach Hist t iA`), and no single stage has it (`no_single_stage_route : ¬ OneContextReach Hist t iA`) — Book II 8D's spliced route with stage as the index. `route_of_persist`: if R s a b, the link persists (R s a b → R s′ a b) and R s′* b c, then OneContextReach R a c. Finite result: continuity of the link of interest alone, or of it plus one more component, leaves the later-stage answer mixed; only continuity evidence covering *every component the question reads* restores the entailment. "No result here composes links across stages without such a premise."
- evidence/status: Lean for the splice and reachability form; the "every component" claim is finite-only.
- importance: high

### G05. Cross-stage reference: a later edit must not reassign an older record; what summaries lose or invent
- kind: counterexample (Lean) + limitation
- origin: Steward (MathTest07); Governor requirement in commission
- sources: series/MathTest/MathTest07/MathTest07.lean:266–300; W07:167–204; A07:55–70
- books: I (1, 3), III
- statement: Histories with fields (fr0, fr2) = first receiver at two stages; an older record's subject is `qSubject h = h.fr0` under the attributive reading. `latestOnly_conflates` / `latestOnly_not_determines`: the summary keeping only the latest stage conflates the record's subject; `dated_determines`: the dated pair determines it; `rerouted_not_reassigned`. A latest-only store *invents* (record → new subject); a stage-union store *loses* the old subject and the current answer and *invents* a current receiver. Two readings of a descriptive record (attributive: whatever satisfied the description at its date; belief: what the writer thought) — over both readings the subject is mixed unless the record has its own registration; a vaguer description fails to identify (value "plural"). Same socket vs same body: entailed vs mixed; a dated replacement excludes same body; a marking match alone is mixed (same model/batch); marking match + uniqueness of marks entails — "no replacement" must be earned by an observation whose outcome is not the answer plus a uniqueness premise.
- evidence/status: Lean on a two-field model + finite.
- importance: medium

### G06. Intervention evidence: response ≠ emergence ≠ assembly membership; the bounded interaction interface
- kind: counterexample + later-book-intention
- origin: Steward (MathTest07); Owner's case; reviewer (emergence vs assembly, weak-source stall)
- sources: W07:208–334, 393–395; A07:72–98, 130; series/MathTest/MathTest07/MathTest07.lean:310–400
- books: IV (interaction) feeding II
- statement: Candidates carry a finite response law / flow network (running source pushes along its duct; pushes add; a weak source stalls where it would merge with a running one; a free flap opens above a threshold, a motorized one follows its circuit). Findings over 86,016 candidates: (1) a single on/off trial establishes no response relation (coincident background change); a repetition under non-coincidence does. (2) Flow observed at the terminal, or a tracer injected at the source, does not attribute the air (rival: source dumps into a void and a separate mover draws it in). (3) "The source's own air emerges at the terminal" needs a bounded intervention on the source (seal its intake, terminal closes) or continuity plus operation. (4) Emergence is not assembly membership: a disconnected duct whose jet crosses a gap reproduces every emergence outcome; membership needs a continuity observation — and a two-part one (holds pressure *and* releases at the terminal; "holds" alone mixes blocked-continuous with capped). (5) A second source opening the same terminal gives a response record, not a contribution (miswire; shared-circuit actuator). (6) Two hidden routes with one termination stay mixed under every test except route access. Verdict: every use of Book II 10 (i)–(v) here is "a missing physical model, not missing mathematics"; Book I applies unchanged once candidates carry a finite response law. Comparison with static traces: intervention draws response distinctions and becomes organizational only through a continuity observation; it needs non-coincidence and a closure of *movers* where the static case needs closure of *outlets*.
- evidence/status: finite + seven Lean theorems on a reduced model (`tracer_leaves_emergence_mixed`, `tracer_block_give_emergence_and_mover`, `tracer_block_leave_assembly_mixed`, `ductp_hold_only_mixed`, `ductp_gives_assembly`, `route_mixed`, …). Stipulated control; rivals outside the space listed (A07:188–194).
- why it may matter: a worked specification of what an interaction book must hand back to organization: computed outcome maps, junction laws (additivity, stall), thresholds, protocol premises, closure of movers at a terminal.
- importance: high

### G07. Verdicts on Books I/II: no structural revision shown needed; what actually fails
- kind: limitation / later-book-intention
- origin: Steward (MathTest07), corrected by reviewer phase 2
- sources: W07:368–412; A07:116–142
- books: I, II, III
- statement: Survive unchanged: Book I statuses, determination, conflated pairs, fibre statuses; Book II organizations, families, confinement, middles, 8C/8D (which diagnose the splice). Exposition changes: record subjects are case-indexed questions built from descriptions, with "none" and "plural" as values and the reading part of the case ("no inherited definition forced a subject to be stipulated"); applicability then answer; "a history is a case; persistence is a family restriction" — no successor relation used, stage order enters only as data. Not required by these questions but open: a partial correspondence between stage carriers (a split or merge makes "same body" one-to-many and a common carrier would have to stipulate which piece is "the same"); a successor relation "where an order of stages enters an inference". What fails, in dependency order: (1) Book II 6.2/7.1 used directly take the join as a premise; (2) every intervention inference needs a response law (and some static ones need an operating law); (3) every cross-stage composition and every "no replacement" needs a continuity observation. Self-correction preserved: revision 2 had overstated three "first failures" (I.1 as needing repair; 8.2 as removing the stipulation; II.10 as a missing construction).
- evidence/status: Steward verdicts on stipulated controls; Governor accepted with qualifications. Later MathTest09 reopened Book II 8's fixed-carrier setting (I02), which this account did not find.
- importance: high

### G08. Exact new obligations for history, interaction, the Book I rewrite and Book II
- kind: obligation
- origin: Steward (MathTest07)
- sources: A07:252–274; W07:416–434
- books: I, II, III, IV
- statement: History — dated outcome maps; persistence premise covering every component read; stage-matched composition; an older record's reading and reference fixed at its own date (re-evaluation only by explicit premise); replacement as change of presence on a common carrier; open: split/merge correspondence, successor relation. Interaction — a finite response law per candidate; junction laws (additivity, stall of a weaker source); non-coincidence premise with warrant; registration of every trial to one terminal; thresholds; computed semantics for tracer, sealing and two-part continuity tests with protocol premises; closure of movers and sources at a terminal. Book I rewrite — open with events, registration, candidates and induced families before bearers; record subjects are questions built from descriptions; applicability precedes answer. Book II would need to supply — registration maps and the one-node premise for 8.2; "history is a case; persistence is a family restriction"; a bounded interaction interface.
- evidence/status: open; this is the last explicit MathTest statement of what a rewrite should build on before MathTest08–09.
- importance: high

### G09. Two "readings, not exercised"
- kind: generalization-lead
- origin: Steward (MathTest07)
- sources: W07:377, 395
- books: I (8), II (5.3)
- statement: (a) Stage as key: the keyed rejoin of (stage, link) would be the joint dated store and the unkeyed rejoin the stage-union summary; two response outcomes read as facts about one terminal fall under Book I 8.7's common-origin premise. No rejoin was computed. (b) Closure of sources/actuators at a terminal as Book II 5.3 no-exit applied to the *converse* "can-act-on" relation; the encoding enumerated movers instead.
- evidence/status: unexercised suggestions.
- importance: medium

---

# Part 5 — MathTest08 (observation tokens / Scott information systems vs family of cases)

### H01. Owner direction: what must be given for an observation to exist; attribution before bearer; prior art first
- kind: opportunity (Owner intention)
- origin: Owner (2026-11-16; original direction quoted, with a later revision summarized by the Governor)
- sources: commissions/MathTest08/authority/OWNER_DIRECTION.md:7–35; commissions/MathTest08/basis/PRIOR_ART.md:1–28
- books: I (foundation), II; method for all books
- statement (key quotes): "take seriously the possibility that Book I should start with observations and their content." "Leave dates, times, instruments, and other metadata out of the starting definition. Introduce additional structure when an inference earns the need for it." One hypothesis: content expressed "using possible bearers, possible attributions or descriptions, and relationships among them" — ask "whether the candidate sets need to be given independently, whether they can be recovered from the admissible pairings, and which pairings come from the observation versus an interpretation of it." "One capability I particularly want is being able to reason about an attribution before knowing its bearer." Keep "the observed condition, the surface it is observed on, and competing accounts of its source distinct". Compare formulations by checked translation: "Plausibility, a successful compile by itself, and a prose judgment about elegance are insufficient evidence for choosing a foundation." "The books should remain open to revision as the mathematics develops." Revision (as recorded by the Governor): look first for mathematics Cascade can adopt — Scott information systems (Vickers as guide), Imieliński–Lipski incomplete relations/certain answers, Heim file change semantics, Ciardelli–Groenendijk–Roelofsen inquisitive semantics, Reiter diagnosis.
- evidence/status: executed; adoption of any presentation reserved to Will (A08:164–171). Not decided in my portion.
- importance: high

### H02. Scott information systems, translation to the four statuses, and the canonical round trip
- kind: lean-result
- origin: Steward worker A (Fable 5.2, MathTest08, 2026-11-16); axioms from Zhang–Shen 2006 Def 4.2 / Zhang 2002 Def 1 (Scott 1982 not reached)
- sources: series/MathTest/MathTest08/lean/MT08_Scott.lean:48–79, 384–435; A08A:31–62; A08:11–15
- books: I
- statement: `InfoSys α`: Con on finite token sets, Ent : Finset α → α → Prop with ∅ ∈ Con, Ent X a → Con X, Con downward closed, singletons consistent, Ent X a → Con (insert a X), Con X ∧ a ∈ X → Ent X a, and transitivity *with* a `Con X` side condition (`literal_trans_forces_con`: the literal unguarded transitivity axiom would force every X consistent as soon as ∅ ⊢ c). States = closed finitely-consistent sets; `combine_iff`/`incon_union`: two finite observations have a combined state iff their union is in Con, and if not, no state contains both and nothing is entailed. For a model class `sat : α → E → Prop`, `fam sat X = {e | ∀a∈X, sat a e}`, `ext sat a`: Inconsistent ⇔ ¬Con X; Entailed ⇔ X ⊢ a; Excluded ⇔ Con X ∧ ¬Con(X∪{a}); Mixed ⇔ Con(X∪{a}) ∧ ¬(X ⊢ a) — "exclusion is a Con fact; no token is entailed by it". `induced sat` is an InfoSys iff the class is nonempty and every token is satisfied somewhere. `canonical_roundtrip`: system → its states → induced system is the identity (equality of structures). `token_status_transfer`: for any nonempty class in which every token holds somewhere, all four statuses of token questions over finite observations agree between the class and the states of its induced system.
- evidence/status: Lean, clean combined build of MT08 modules, axioms ⊆ {propext, Classical.choice, Quot.sound}; returned, not assessed (CUR:10). Not formalized: Scott/Zhang Theorem 4.3 (domain representation). Scott 1982 unread — flagged as something that "would reverse" the reading if it differs materially (A08:45).
- why it may matter: a complete, checked alternative presentation of Book I's status calculus at token level; decision "adopt as presentation and premise diagnostic" was left to Will.
- importance: high

### H03. The roster-free presentation is exactly the Horn fragment; what it cannot state
- kind: lean-result + counterexample
- origin: Steward worker A + reviewer R (complement-token construction), MathTest08
- sources: series/MathTest/MathTest08/lean/MT08_Scott.lean:1080–1183; A08A:64–84, 164–198; A08:16–19; series/MathTest/MathTest08/review/REVIEW_PHASE1.md:19–41
- books: I
- statement: `Stated α` = finite list of Horn rules (Y ⊢ a) and finite list of nogoods; its free class = all Bool-valuations satisfying exactly those. `statedSys_eq_induced`: the syntactic system (forward chaining + "no nogood inside the Horn closure") equals the system induced by the free class (sound and complete: `icon_iff`, `ient_iff`). `model_and`: free classes are closed under pointwise AND; `not_stated_of_not_and_closed`: any set of valuations not closed under AND is the model class of no `Stated`. Hence not statable: "a or b" (`disj_not_stated`), "exactly one of a, b" (`bivalence_not_stated`), closed-world premises. `disj_not_entailed`: any `Stated` admitting each of two alternatives alone leaves their disjunction MixedAnswers on the empty observation. General form over canonical states: `canonical_disj` — a finite disjunction of tokens is entailed by X iff one disjunct already is. `Roster.roster_obstruction`: classes W2 (exactly one of two sources) and W3 (adds "neither") induce the *same* system but "one of the two" is Entailed over W2 and Mixed over W3 — exhaustiveness of an explanation family is not recorded in Con and ⊢. `Cases.case_split_gap`: a conclusion common to two of three exhaustive alternatives is entailed over the class but not derivable from the per-alternative rules. With complement tokens (reviewer): the exhaustive family becomes the Horn rule {noRoof, noTub} ⊢ cond with nogoods {x, noX}; then `noCavity` is *Excluded* roster-free (`Compl.noCavity_excluded`) while `cavity` stays Mixed; what is then missing for *Entailed cavity* is bivalence of one token pair (`bivalent_class_entails`), which no `Stated` expresses.
- evidence/status: Lean. Limits: definite Horn rules and nogoods over Bool valuations only; no executable forward chaining given.
- why it may matter: a sharp, proved classification of premises — Horn-statable vs needing a model class (exhaustiveness, bivalence, closed world). Proposed use: label every conclusion that rests on a stipulated explanation family.
- importance: high

### H04. Reference before bearer needs a shared index on both sides; order of forgetting matters
- kind: lean-result + counterexample
- origin: Steward workers A, B (MathTest08)
- sources: A08A:86–101; A08B:87–98; A08:20–22
- books: I (1, 8)
- statement: `Coref.coreference_needs_parameter`: atomic tokens read existentially ("wet somewhere", "stained somewhere") do not entail "wet and stained at one place"; tokens with a place parameter do, and with mismatched parameters the inference is gone. `Coref.referent_attribution`: with worlds carrying an unresolved referent coordinate, place-free tokens entail recurrence while "which place" is Mixed — the shared reference then sits in `sat`, not in Con/⊢; `bearerQ_not_token`: the bearer question is not the extension of any token. Marked variables (Imieliński–Lipski): `shared_certain` — with one variable "some bearer is both P and Q" is a sure answer; `indep_certain_iff` — with two variables it is sure iff the domain has ≤ 1 bearer; `shared_entailed_identity_open` — joint attribution Entailed while "the bearer is a" Mixed (MathTest04's same-open reached from the I&L side). Interpretation families R : I → Set (X×V): `forget_entailed_iff` — a single-pairing question has the same status over the union as over the joint family; but `Wet.joint_entails_same` vs `Wet.forget_mixed_same` — "one source for two marks" is Entailed jointly and Mixed once assignments are formed from the union; forgetting *after* forming joint assignments keeps it (`image_entails_same`). `product_recovers_iff_mixingClosed`: recombining projections equals the union iff inherited `MixingClosed` holds for the constant key; using the interpretation index as key removes the spurious pair. "What a marked variable needs: a warrant that the two occurrences are one unknown. The formalism records that warrant; it does not supply it."
- evidence/status: Lean (MT08_Scott §Coref, MT08_Reference).
- importance: high

### H05. Overlapping alternatives are not a single partition question; cover form retains them
- kind: lean-result (obstruction + representation)
- origin: Steward worker B (MathTest08), from inquisitive semantics
- sources: series/MathTest/MathTest08/lean/MT08_Reference.lean:899–960; A08B:51–56, 100–106
- books: I (2, 3)
- statement: Issue = nonempty downward-closed set of states (sets of cases); alternatives = maximal states. `ofQuestion q` (states on which q is constant); `determines_iff_resolves`: ρ determines q on F ⇔ every ρ-fibre of F settles `ofQuestion q`. `overlap_not_partition`: if an issue Q has two distinct alternatives sharing a case, no q : E → A has `ofQuestion q` = Q. `Issue.states_eq_ofCover` / `ofCover_mem_iff_entailed`: every issue is the cover issue of its own states and is resolved exactly when some member of a family of yes/no questions is Entailed. Example: "name a source" when two sources may co-contribute — the *exhaustive* reading is an ordinary question with answer type Bool×Bool (jointly determined by two yes/no questions); the *name-one* reading needs the cover form; evidence can resolve the latter and not the former. Origin of a question: induced by content, supplied for a purpose, or carried by an interpretation index (forgetting the index turns a partition question into a cover issue).
- evidence/status: Lean. Declared the "one genuine difference in form" found among the rivals (A08B:10).
- why it may matter: a candidate extension of Book I's notion of question (families of yes/no questions with "some member entailed" as resolution).
- importance: high

### H06. Pairings: when candidates are recoverable; three distinct failures; open vs closed coverage
- kind: lean-result
- origin: Steward worker B (MathTest08)
- sources: A08B:81–85, 108–112
- books: I
- statement: Pairing R ⊆ C×D. `dom_eq_iff`: dom R = C iff no candidate is unpaired; `ran_eq_iff` dually. `relation_not_determines_candidates`: over all pairings R does not determine C; on pairings with no unpaired candidate dom R does. `ThreeFailures.three_statuses`: for one question, an unpaired candidate gives Excluded, an absent subject (empty fibre) is an Inconsistent *fibre* inside a consistent family, and an empty interpretation is Inconsistent throughout — three different objects. "No applicable bearer": empty fibre (Inconsistent) vs an admitted `none` case (`none_only_excluded`, `possibly_none_mixed`) differ in status. Uncertain coverage = open-world reading: `open_absence_not_entailed` (absence of a row is never entailed) vs `closed_absence_entailed_iff`. Certain answers: `entailed_iff_certain_closed` (any query), `entailed_iff_certain_open` (monotone queries only). `naive_incomplete_on_singleton`: on a one-element domain naive evaluation of a positive query says "no" where the sure answer is "yes" (worker's own counterexample to dropping the infinite-domain hypothesis).
- evidence/status: Lean. Unformalized: I&L table-level representation theorems (whether table-level evaluation is worth having "is open"); Excluded/Inconsistent halves of some transfers not restated.
- importance: medium

### H07. Files (Heim) and diagnosis (Reiter) as Book I instances
- kind: lean-result
- origin: Steward worker B (MathTest08)
- sources: A08B:43–65; series/MathTest/MathTest08/lean/MT08_Reference.lean:1204–1209
- books: I; Reiter "sits after Book II"
- statement: Files: truth = not Inconsistent (`File.isTrue_iff`); update = restriction (`update_entailed`); `familiar_incompatible_novel_compatible`: incompatible evidence at one index makes the file false, the same evidence at two indices leaves it true — "whether two observations share an index is a premise with consequences, not bookkeeping." Diagnosis: cases W = models of the system description, record `ab : W → Set Comp`; `diagnosis_iff_minimal_hitting`: for an arbitrary set M of admissible abnormality sets, minimal members of M = minimal hitting sets of the conflict sets (conflict K := no admissible set avoids K) — a semantic re-proof with no finiteness; `predicts_iff_entailed`; measurement = restriction, not monotone on diagnoses (`new_diag_superset` bounds new ones, needs finite Comp). COMPONENTS and the system description are premises not derivable from observation content.
- evidence/status: Lean; only atomic file update formalized; Reiter Prop 3.1 one direction only.
- importance: medium

### H08. Book II through tokens: Horn reach = single-context reach; erasure; exclusion needs a closed family
- kind: lean-result + counterexample
- origin: Steward worker C (MathTest08); defect found by worker F's development driver
- sources: A08C:22–42, 111–149, 168–187; A08:24–27
- books: II (4.6, 5.3, 8C)
- statement: Tokens `step c x y | reach c x y` over an index c; rules refl, step⇒reach, reach∘step⇒reach, and (repair) reach∘reach⇒reach. `horn_complete_reach`: for any finite observation X, rule entailment of a reach token = semantic entailment over all organizations satisfying X = R* of `canOf X` (recorded steps plus observed reach pairs). `old_rules_strictly_weaker`: without the transitivity rule, {reach x y, reach y z} ⊬ reach x z. `step_incomplete`: completeness for *step* tokens fails on observations containing reach tokens (on a two-place carrier an observed reach forces the step; no rule concludes a step) — a carrier-size effect. `indexed_iff_oneContextReach`, `erased_iff_mixedReach`, `translation_exact_iff`: indexed entailment = single-context reach of the least recording organization; erased-index entailment = mixed reach; the two agree everywhere iff `ErasureExact`. Witness: with three interpretation indices, erasing the index invents a route no single interpretation has (`wet_mixed`, `wet_not_one`) — qualification: the invented route exists because one junction is a single node at that grain; a finer carrier would also remove the splice. Negative side: `open_never_excluded` — over all organizations no token question is ever Excluded; `closed_excluded_iff_noExit` — over a declared family, Excluded(reach) ⇔ some member satisfies X and every member satisfying X has a no-exit set containing x and omitting y; `closed_no_infoSys` — a closed family's induced Con is the Con of no InfoSys on the full token type (a token true in no member breaks "singletons consistent"; the roster shapes the syntax before any observation).
- evidence/status: Lean. Unresolved (worker's list): whether a closed class can be justified for any actual house; a token-side expression of closure conclusions ("only through X"); behaviour when the model class depends on membership; exact characterization of entailed steps; the hard direction of 6.2 not carried across.
- importance: high

### H09. Membership/overlap as tokens; registration is the working premise on both sides
- kind: lean-result
- origin: Steward worker C, after reviewer finding F3 (MathTest08)
- sources: A08C:52–88, 151–166; series/MathTest/MathTest08/review/REVIEW_PHASE1.md:43
- books: II (2.3, 6.2)
- statement: Tokens `mem x g`, `reg o x`, derived `shared x g h`, `overlap g h`, `obsShared o g h`; rules mem,mem ⊢ shared; shared ⊢ overlap; reg,shared ⊢ obsShared. `reg_functional`: two registrations of one observation to distinct bearers are inconsistent. `horn_complete_membership`; `ent_shared_iff_bookII` and `ent_overlap_iff_bookII`: on base-only consistent observations, entailed shared/overlap tokens coincide with `SecondDraft.Shared` / block intersection of the recorded membership. `ent_obsShared_iff_reg`: ⊢ obsShared o g h ⇔ ∃x with reg o x, mem x g, mem x h all in X; `reg_token_does_the_work`; `obsShared_forced_on_one_bearer` (on a one-bearer carrier the conclusion holds semantically with no registration token and no rule derives it — a carrier premise is needed for completeness). Baseline side: `shared_of_coregistered`, `route_through_coregistered` (via stitching's easy direction). "Evidential compatibility is not shared membership."
- evidence/status: Lean. MathTest09 treated exactly these supplied `reg` tokens as a convenience definition that hands over the conclusion (`mt08_supplied_tokens_countercomparison`; and `B2_token_baseline_silent`: this token baseline cannot state same-bearer-with-identity-open at all).
- importance: medium

### H10. Outcome of the foundational comparison and what would reverse it
- kind: limitation / open-question
- origin: Steward (MathTest08) with reviewer R; decision reserved to Owner
- sources: A08:28–45, 102–120, 164–171; series/MathTest/MathTest08/review/REVIEW_PHASE3.md:20–39
- books: I
- statement: At the tested scope "no ground for replacing Book I's starting point": the token start is equivalent to the family-of-cases account on Horn content, with a strictly smaller premise language. Proposed adoption (undecided): observations as token sets, the stated system, the translation theorems, and a classification of every premise as Horn-statable or needing the family, as a *presentation and diagnostic*. Reviewer's reading of the blind comparison (5 families, one encoder per side — descriptive): at equal scores the structured (family) side *derives* conclusions from a situation type, which also commits it to more (e.g., a Boolean field gives bivalence for free; an "exactly the uncovered places" definition adds a converse); the token side *states* consequences as rules whose head is the conclusion (19 added rules vs 6 named premises), and in two families a token rule hid a premise the structured encoding exposed (occasion persistence; cause vs presence) — "the token presentation hides structure that the questions later needed." Shared gap: graded support ("most likely", "supports") is represented by neither side. Would reverse: a family where native Book I encoding forces an unjustified premise the token presentation avoids; an unlabelled closure in the baseline; a later book (histories, interfaces) where Horn-presentable content lets an earlier result be used under strictly weaker justified premises; Scott 1982 differing from the Zhang formulation.
- evidence/status: returned, not assessed. The earlier 10-family comparison had no power (baseline had been encoded as the rival's free class — a tie by `statedSys_eq_induced`).
- importance: high

### H11. Method (Note L) — translation first, obstruction locates the differing premise
- kind: generalization-lead (method)
- origin: Steward (MathTest08 proposal; adoption status not in my portion)
- sources: series/MathTest/MathTest08/METHOD.md:39–48, 109–138; series/MathTest/MathTest08/governance/STRATEGY_INSERTION.md:16–52
- books: all
- statement: For any proposed change of primitives: write the opportunity as an unmet capability; check prior art against it; recover the strongest baseline (never fix one bearer/source in advance where alternatives can be kept); build translations on a declared class, proving round trips as equalities and obstructions as theorems — "the obstruction locates the premise that differs. That premise, not the vocabulary, is what the comparison is about"; carry at least one later-book result on each side; record whether each conclusion was derived from structure or stated as a rule. Step 10 (reopening and tracing dependents when a later book exposes a gap) is "designed only; provisional" — never exercised.
- evidence/status: proposal; Steward judged the routine needs one more trial with step 10 exercised and two encoders per side.
- importance: low

---

# Part 6 — MathTest09 (rebuild one chain from observation contents to a Book II route)

### I01. Owner direction: rebuild the full chain; a convenient definition that supplies the answer is a finding
- kind: opportunity (Owner intention)
- origin: Owner (2026-11-16, exact text)
- sources: commissions/MathTest09/authority/OWNER_DIRECTION.md:5–21
- books: I → II; routine for all books
- statement (quotes): "When can two observations support joining through one physical bearer even though neither observation identifies that bearer on its own? … Distinguish two records locating their subjects in the same place, two records concerning one physical bearer, and two records concerning distinct bearers connected by an independently warranted relation. Show what each licenses in the downstream proof." "A new entry point that hands the old theorem a ready-made shared bearer or registration map does not do this work." "If we have to concoct a convenient definition to make the old proof go through, that is a finding. Show me the first place we're tempted to do it. Unfold the definition and show what it supplies. … An abbreviation is fine when it packages structure we have already earned. Any substantive new definition needs a mathematical job we can justify independently of preserving the old proof." "Carry forward a way to tell when a later-book result has genuinely been rebuilt from earlier foundations and when a definition has been added to preserve it. … The old mathematics is allowed to change."
- evidence/status: executed as MathTest09 (returned, not assessed).
- importance: high

### I02. The junction premise of Book II 8.2 is relocated, not derived; identity-open joining needs a per-realization carrier
- kind: lean-result + limitation (reopens Book II 8 "Fix carriers")
- origin: Steward + worker N + reviewer (Fable), MathTest09, 2026-11-17
- sources: A09:7–15, 22–33, 132–135; series/MathTest/MathTest09/lean/MT09_Repair.lean:40–52, 130–152, 160–213, 458–476; series/MathTest/MathTest09/review/REVIEW.md:25–30, 48–59; series/MathTest/MathTest09/lean_I_REPORT.md:21, 34–40; series/MathTest/MathTest09/lean/MT09_Inherited.lean:286, 366–373
- books: II (8 setting, 8.2), I
- statement: Realization `RealS Cat` = (inst : Cat → Prop installed bearers; R communication on catalog candidates; e, d subjects of trace 1 and 2; le, ld ends of a continuity test); `Rin w x y := R x y ∧ inst x ∧ inst y`; loc : Cat → Place. Tokens: `arr P`: i, e installed, loc e = P, Rin* i e. `dep P`: b, d installed, loc d = P, Rin* d b. `one P`: any two installed bearers at P are equal. Results: `diag_of_one2`: arr P ∧ dep P ∧ one P ⇒ e = d (one instantiation of `one P`). `routeI_direct`: then Rin* i b. `one_iff_fibre`: `one P` ⇔ the one-point-fibre hypothesis `hm` of 8.2 at P on the installed carrier {x // inst x} with coarse map loc. `routeI_by_forcedWalk_label`: 8.2(c) in observed-direction form (G03) applied pointwise on each realization's installed carrier. Family level: `B2I_route_entailed`; `B2I_same_entailed_id_mixed` (sameness Entailed, identity of the middle Mixed). On a *fixed* carrier the inherited 8.2 gives only: Mixed (catalog fibre at P not one-point: `catalog_record_mixed`, and no forced walk exists) or identity fixed in advance (one-fitting carrier: `one_carrier_identity_entailed`, `one_carrier_not_sameOpen`, `carrier_choice_is_identity_choice`). So "same, identity open, route entailed" requires the carrier (or an occupancy predicate) to vary with the realization, in either formulation; "the inherited theorems apply pointwise because they are polymorphic; nothing in the book sets this up." The exact inherited `forced_of_forcedWalk` (needing r(R) = T as an iff) is *not* reached: its closed-world record hypothesis fails for compatible realizations (`exact_record_fails_step`, MT09_Chain.lean:864).
- evidence/status: Lean (clean combined build; 613 theorems; no sorry). Verdict as returned: "preserved with a moved premise, in a changed setting. Not 'rebuilt'." **Warrant gap (open):** an exhaustive node-grain count over P, of the same kind, extent and stage as the traces, is not shown obtainable — "a count with that access has plausibly seen the junction itself." Declined de-identifications still in force: the shared `inst` (kind counted vs where traces ended) and shared extent P.
- why it may matter: the single most consequential finding of the series for Book II — the "Fix carriers" setting for families of organizations must admit varying carriers; and 8.2's one-point fibre is a premise needing evidential warrant.
- importance: high

### I03. A route that needs no node identity: body count + single-chamber part law
- kind: lean-result + counterexample
- origin: worker N after reviewer objection O1; reviewer's deletion witnesses (MathTest09)
- sources: A09:11–12; series/MathTest/MathTest09/lean/MT09_Repair.lean:130–152, 549–563; series/MathTest/MathTest09/lean/MT09_Review2.lean:39–70; series/MathTest/MathTest09/lean_REPAIR_REPORT.md:29–33
- books: II (7.1 form)
- statement: body : Cat → Body. `oneBody P`: any two installed bearers at P have one body. `chamber` (part law): any two installed bearers of one body communicate through installed bearers (names no bearer and no trace). `composite_of_oneBody`: traces + body count give the composite Rin* i e ; SameBody ; Rin* d b; `routeI_of_chamber` discharges the middle by the law. `Ch_route_entailed` with `Ch_same_mixed`, `Ch_id_mixed`, `Ch_fibre_not_point` (a compatible realization has the route while `one P` is false and the installed fibre at P is not one-point). Deletion witnesses with unchanged trace contents: divided body (`Ch_without_chamber_mixed`), two bodies (`Ch_without_oneBody_mixed`). Reviewer: `count_range_needed` — a count that is not exhaustive over all installed bearers at P leaves no route; `chamber_stage_needed` — the part law holding at a different stage leaves no route. Wording correction: this is "one chamber with port identity open", not "without node identity".
- evidence/status: Lean. Exhaustiveness and same-stage premises "not yet separate tokens". The part law is "a physical model, not missing mathematics".
- why it may matter: the physically earned alternative to the one-point fibre; answers C03's question in the affirmative under an explicit part law; a 7.1-style composite through a *relation* middle rather than an identity.
- importance: high

### I04. Same place licenses nothing; a link needs registration of its ends; supplied registration is a convenience definition
- kind: counterexample (Lean)
- origin: worker N, worker I, reviewer (MathTest09)
- sources: A09:12–13, 65–79; series/MathTest/MathTest09/review/REVIEW.md:67–72; series/MathTest/MathTest09/lean/MT09_Repair.lean:653–667; series/MathTest/MathTest09/lean_I_REPORT.md:42–55
- books: I, II (6.2, 7.1)
- statement: (a) Two traces located at one place leave both sameness and route Mixed (`B1I_mixed`); one fitting body without the chamber law leaves the route Mixed. (b) Link branch: `link` := Rin* le ld with its *own* ends; `regS`: le = e; `regE`: ld = d. `Reg_route_entailed` on {arr, dep, link, regS, regE}; `Link_route_mixed` without registrations (reviewer's `link_registration_needed`: a true continuity observation between two other bearers, no route); `Reg_one_end_mixed`; `Reg_same_mixed` (registrations do not give e = d; with `apart`, sameness Excluded and no shared bearer — the route is then not stitched by the two trace parts, only with the connector as a third part). (c) Convenience definitions unfolded, each certifying on same-place evidence what that evidence leaves mixed: a named middle block (Shared by construction); `Reg U r r` (sameness by writing one map twice: `fun _ _ => rfl`); MathTest08's supplied `reg` tokens; a one-fitting fixed carrier; in v1, a link whose ends reused the trace-subject fields and a single stage index. Justified abbreviations: `Shared` on blocks defined from the subjects is exactly e = d (`shared_e_iff`); `common_registration_same_and_open` reaches the occupancy branch only through an equality proved from the diagonal — "it restates sameness and does not establish it."
- evidence/status: Lean (MT09_Repair, MT09_Inherited, MT09_Review).
- importance: high

### I05. ∀∃ versus ∃∀ for the joining witness
- kind: lean-result
- origin: worker N (MathTest09); required by commission
- sources: series/MathTest/MathTest09/lean/MT09_Repair.lean:479–511; A09:9, 61
- books: II
- statement: `Q_joinI w := ∃ p, loc p = chase ∧ Rin* i p ∧ Rin* p b`. `B2I_forall_exists_not_exists_forall`: on the occupancy evidence, Q_joinI is Entailed (every compatible realization has some joining node at the middle place) but there is no single p at that place such that "Rin* i p ∧ Rin* p b" is Entailed. The ∃∀ form must be worded about the middle: at an endpoint it is trivially true.
- evidence/status: Lean.
- importance: medium

### I06. Stage is load-bearing: persistence of the arrival restores the route; persistence of the departure does not
- kind: lean-result + counterexample + failed-formulation
- origin: worker N and reviewer; the Steward's own brief was wrong (MathTest09)
- sources: series/MathTest/MathTest09/lean/MT09_Repair.lean:747–824; series/MathTest/MathTest09/lean_REPAIR_REPORT.md:39–49; A09:14, 129
- books: II → III
- statement: Dated tokens (stage × token) over a history H : Stage → RealS. `stage_mismatch_no_route`: all dated tokens true, `one` true at both stages, traces at different stages, no route at either stage. `route_of_persist_arr`: if the s₁ arrival subject still satisfies the arrival content at s₂ (installed, at P, reached from i) and `dep`, `one` hold at s₂, the route holds at s₂. `persist_dep_alone_insufficient`: the s₁ arrival subject installed and reaching b at s₂, `one` at both stages, yet no route at either stage — nothing joins i to it at s₂ (the brief's persistence premise as worded was unprovable). `route_of_persist_dep` (arrival persists + a dated departure *for the same subject*) is classified by the reviewer as a supplied registration across stages, not persistence. Reviewer: `persist_arr_without_count`.
- evidence/status: Lean, concrete catalog only; stage explicit for {arr, dep, one} only, not for chamber and link branches.
- importance: medium

### I07. Ghost route: reach must be over installed bearers
- kind: counterexample (Lean)
- origin: reviewer (MathTest09 O2)
- sources: series/MathTest/MathTest09/review/REVIEW.md:61–65; series/MathTest/MathTest09/lean_REPAIR_REPORT.md:19–27; A09:71
- books: II (8), I
- statement: If trace tokens assert R* over the whole candidate catalog while occupancy constrains only installed bearers, the decisive theorem certifies a route passing through a candidate that is not installed (`wGhost`: installed i, b, ua; steps i → vb → ua → b with vb not installed), and the installed-only route is MixedAnswers on the same evidence. Repair: state reach as (R ∧ inst × inst)*. Check to carry: "exhibit a realization where the Lean conclusion holds and the physical statement fails" — match the *domain* of the relation, not only its grain.
- evidence/status: Lean (`ghost_catalog_route`, `ghost_not_arr`, reviewer `B2_instRoute_mixed`).
- importance: medium

### I08. 8.2 not exercised on a one-internal-label walk; two-internal-place walk never built
- kind: open-question / dependency-unestablished
- origin: reviewer O6; Steward (MathTest09)
- sources: A09:32–33; series/MathTest/MathTest09/lean_REPAIR_REPORT.md:59; series/MathTest/MathTest09/BACKWARD_CHECK.md:6, 24
- books: II (8.2)
- statement: On a coarse walk with one internal label, the forced-walk theorem adds nothing to the diagonal step (`routeI_direct` proves the same conclusion without it — the "idle-theorem test"). "A walk with two internal places would exercise it"; none was built, and "the exact book statement is not reached."
- evidence/status: open.
- importance: medium

### I09. Backward proof check (reusable procedure)
- kind: generalization-lead (method with mathematical tests)
- origin: Steward + reviewer (MathTest09)
- sources: series/MathTest/MathTest09/BACKWARD_CHECK.md:1–24; A09:145–160
- books: all
- statement: Classify each consequential premise of a later-book theorem as R (reconstruction), A (justified abbreviation), H (hidden assumption — a definition, carrier, index, registration map, block or shared field that puts in the bearer/junction/alignment sought), E (evidential premise), S (stipulated interpretation), G (gap). Tests: conclusion-domain match; idle-theorem test (re-prove without the imported theorem); de-identification (give each observation its own copy of every shared field, index, predicate; every equality that must be added back is a premise to classify); instance test (if the conclusion follows from a premise by instantiation alone, require a warrant that does not observe the conclusion); relocation flag (premise equivalent to a hypothesis of the later theorem by a trivial iff ⇒ "relocated", not "reconstructed"); ∀∃ vs ∃∀; deletion and grain collapse in both directions; common-design check on two encodings (if types and tokens coincide, prove the translation and record a tie); after repair — named-subject test (a premise stating one observation's content of another's subject is a registration), grain audit, list declined de-identifications with the countermodel showing they are load-bearing. **Where to try next:** Book II 6.2 with blocks defined from subjects; 7.1 with a stated middle; 8.2 on a walk with ≥ 2 internal places; Book I 8 combining of records (rejoin over a key).
- evidence/status: v2.1; used once.
- importance: medium

### I10. What the rebuilt vocabulary still lacks; comparison undecided
- kind: limitation
- origin: Steward + blind encoders + reviewer (MathTest09)
- sources: A09:16–20, 81–111, 132–143; series/MathTest/MathTest09/review/REVIEW.md:40–46
- books: I, II
- statement: Missing representational distinctions: adjacency vs location (trace contents say "ends located in P", not "adjacent to"); several departure subjects (one subject per trace is stipulated); stage co-reference; response/intervention and timing evidence; graded support; magnitudes and extent; several candidate inlets. Stipulated, not derived: the catalog of candidates, loc, body, one subject per trace, persistent catalog individuals across stages. The comparative claim (rebuilt vs inherited) is **undecided**: on constructed controls the two Lean encodings were one design (reviewer proved the translation `inherited_B2_is_rebuilt_B2`); no independent native inherited comparator was built for the repaired version; on five drawn families no status differed, two expressibility items were adverse to the rebuilt vocabulary, and no text exercised the target (no case gave two located traces with a count, a part law or an observed link). Development draw showed the target's shape abstractly: co-location without communication; several lines sharing one run; a link only a named further observation would supply; a reported connector; a non-injective landmark (class membership, not identity).
- evidence/status: returned, not assessed.
- importance: medium

---

# Part 7 — Later books and MathTest10–14, as visible from this portion

### J01. Book sequence and Governor notes on later books (proposed strategy carried in MathTest04/08 packets)
- kind: later-book-intention
- origin: Governor (proposed strategy v6 text carried 2026-11-16; repeated in the v8 proposal drafted by the MathTest08 Steward) — not Owner wording
- sources: commissions/MathTest04/basis/proposed_scientific_strategy_v6.md:135–140, 295–321; series/MathTest/MathTest08/governance/proposed/strategy_v8_proposed.md:293–317
- books: I–VI
- statement: Working titles: I Bearers, Distinctions, and Records; II Organization, Connections, and Routes; III Time, States, and Histories; IV Interfaces and interaction, including passage, loading, storage, stress, and release; V Materials, Laws, and Deterioration; VI Performance, Norms, and Failure. Notes: Book IV wording "deliberately leaves the earlier 'Interfaces, Stress, and Release' sequence open. Sustained loading, steady transfer, storage, and interaction without a release event must fit naturally"; "General mathematics about laws may be needed in Books III or IV even if particular material laws, their applicability, and deterioration belong in Book V. The Books V–VI boundary also remains a subject of testing." Findings attributed to earlier Fable book experiments (returns not in my portion): Book III first draft — "four constructions share a comparison involving a middle known only by a key, while retaining different sufficient premises" (a reuse lead with an integration obligation; correspondence to Mathlib-dependent definitions not mechanically established); "static assembly does not by itself supply a lawful present or lawful history; formation and gluing need additional premises"; several matching-endpoint examples rejected as one theorem (different witnesses and questions); a possible interpretation gap "between a history's own ordered event list and a separately produced record". Book IV outline — developed interaction mathematics in the domain companion had been omitted from earlier maps; "connection → stress → release" challenged as a universal ladder, with relations expressing both passage and sustained load proposed; a supplied readout/reference coupling distinguished from a conserving physical junction (including the second participant's load changes the equilibrium in the worked thermal example); a proposed bridge between an organized junction account and a port-relation account "with limits involving terminal count, storage, and the balance form" — "a research proposal, not an established universal reduction." Also a general caution (Note D): a zero coefficient is not interchangeable with a nonzero one — in c·dx/dt = u, c = 0 leaves u = 0 and removes the evolution equation.
- evidence/status: design notes; the underlying Book III/IV returns should be sought in other portions.
- importance: medium

### J02. What the folder says about MathTest10–14
- kind: limitation (record of absence)
- origin: Steward (ForwardStrategyAlignment record in the series entry, citing Will's direction of 2026-11-17)
- sources: CUR:3; (outside my portion, pointers only) CURRENT.md:32; series/1March/CURRENT_1March.md:11; commissions/1March01/COMMISSION.md:17–23; commissions/2March01/GOVERNOR_SELECTION.md:33; commissions/ForwardStrategyAlignment/authority/OWNER_DIRECTION.md
- books: I, II
- statement: "Series closed at MathTest14 by Will's direction of 2026-11-17 … No successor and no theorem selection; a question MathTest formerly recommended carries no priority into Scientific Strategy v8 selection. MathTest10–14 ran without access to this folder: their instruments and returns are not held here, and their experimental and outstanding standings remain as returned." Nothing in `series/MathTest/` or `commissions/MathTest01–09` describes what MathTest10–14 did. Traces elsewhere in the folder (for the investigators holding those portions): a MathTest11 `Opening.lean` (register, `Admits`, `Built`, `Bearer`, `Scheme`, `Possibility`, `restrict`; "a possibility supplies one attributed subject and proofs of eligibility and support for every reading") with an `InheritedBridge.lean`; a MathTest12 `MT12Iface/Admitted.lean` (`AdmittedScheme.attr_admitted`) and a "positional hazard" file with intentional negative checks; an "unaccepted MathTest13 `Routes`" source carried as `commissions/2March01/basis/experimental/Routes_MathTest13_unaccepted.lean`; a "MathTest14-issued Gen9 tree" used as the portable reference for 1March01, whose "MathTest13 Book II/case modules are absent from the maintained `lean/` and remain portable-only". The 1March entry states the question these left: "Whether that [admitted entry] is the subject originally proposed is a separate correspondence question wherever the representation changes. Restricting a family cannot justify that correspondence."
- evidence/status: MathTest10 and MathTest14 returns are not located anywhere I looked; MathTest09's own return was never assessed.
- importance: medium

### J03. Consolidated list of obligations left open by MathTest01–09
- kind: obligation (index to records above)
- origin: compiled by this investigator from the cited records
- sources: see records
- books: I–IV
- statement:
  1. Lean port-summary factorization (Book II 6.3) — A10, F06.
  2. Book II 8.2: formalize the lower witness (d), status (e), 8.3, 8.4; exact statuses for constrained families — A12.
  3. Book II 2.7 necessity and (b),(c) in Lean — A08. Book II 3.4(b) running intersection in Lean; a necessary-and-sufficient gluing criterion — A09.
  4. Completeness criterion for closed lifts with unlabelled bearers — A11.
  5. n-record sequential mixing-closure induction in Lean — A05.
  6. Sharp necessary conditions for grain transport with alternative-dependent or record-specific maps — D03.
  7. A continuity/correspondence relation across stage carriers (replacement, split/merge); a successor relation where order enters — A03, G07, G08, F06.
  8. Book II 8 "Fix carriers" → families with varying carriers / occupancy; evidential warrant for one-point fibres; 8.2 on a walk with ≥ 2 internal places — I02, I08.
  9. Part laws (one body = one communicating chamber) and counts as separate, staged tokens — I03.
  10. A bounded interaction interface: finite response laws, junction laws, thresholds, closure of movers; P_flow / CAUSE as derived — G06, G08, F06.
  11. Evidence-to-summary construction with guarantees across unenumerated completions; handle inconsistency and later evidence — E03, F05.
  12. Co-production evidence for same-with-open-identity on actual cases — C04.
  13. ASI-run → determination bridge (monotone-segment cut key; momentary vs positive duration; side-tagged event readings) — B02, B03.
  14. Decision on adopting the Scott/Horn presentation and premise classification; formalize domain representation theorem; graded support unrepresented — H02, H03, H10.
  15. Questions as cover issues (families of yes/no questions) — H05. Applicability-then-answer and guarded co-reference as definitions — E01.
  16. Token-side expression of closure conclusions; entailed-step characterization — H08.
- importance: high

---

# Lean artifacts worth refactoring

All paths relative to `/home/claude/gen9`. All import inherited `Cascade` (3.0.0); none is `sorry`-bearing per the returns and my grep. Line counts in parentheses.

| Path | What it holds |
|---|---|
| `commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean` (~460) | Second-draft Books I–II new results: `description_determines_referent_iff`, `conflates_of_not_determines`, `status_on_Icc`, `reach_status_between`, PathN/ReachLE lemmas, R7 trio (`sound_ofMap_iff_reachExact` …), `erasureExact_iff_refl_trans_via_coarsening`, `coarseRecord_hasAnswerKey`, `middleRecoverable_iff_determines`, `Rmax`/`ForcedWalk`/`forced_of_forcedWalk`, `glue*`, `union_subset_of_hoare`, `Shared`/`Stitched` and both stitching directions, `routes_realised_iff`, `three_records_of_sequential`. (`FullChecks.lean` with `whole_of_separatorProduct`, `complete_iff_overlap_joined_of_total` is referenced but not in my portion.) |
| `series/MathTest/MathTest04/MathTest04.lean` (217) | Joint referent families: `Same`, `FirstIs`, `PairProd`, `Reg`; product obstruction; keyed-rejoin-is-product; `coBearer_without_coOrigin`; `constRecord_determines_empty`; finite controls. |
| `series/MathTest/MathTest05/MathTest05.lean` (504) | `SameOpen`; `sameOpen_iff_conflates`; `determines_iff_no_open_fiber`; status monotone in the question (`entailed_of_imp`, `excluded_of_imp`, `mixed_or_excluded_of_imp`); fixed-map grain transport; continuity-convention model; matched-feature lemmas. Second half is a case-specific finite encoding (low reuse). |
| `series/MathTest/MathTest06/MathTest06.lean` (614) | `FirstReceipt`/`cutAt` and composition lemmas; `shared_bearer_is_eq_middle`; `Stable`, `sameOpen_fine_of_coarse_stable`, `AgreeOn`, `entailed_coarse_agree`; duplex setting/wiring determination; **`ExitsAt`, `reach_drain_of_exitsAt`, `drain_entailed`**; `summary_status_exact`. Imports MathTest05 and SecondDraftFull. |
| `series/MathTest/MathTest07/MathTest07.lean` (400) | `Induced`, `settled_of_factor`, `mixed_of_two`; **`forced_of_forcedWalk_observed`**; point vs region registration (`point_registration_forces`, `region_registration_mixed`); stage splice (`erased_route`, `no_single_stage_route`), `route_of_persist`; latest-only summary conflation; reduced intervention model (seven theorems). |
| `series/MathTest/MathTest08/lean/MT08_Scott.lean` (1360) | `InfoSys` (Zhang–Shen Def 4.2), states/closure/combination, induced systems, status translation, `canonical_roundtrip`, `token_status_transfer`, `canonical_disj`, rule systems (`Gen`, `hornSys`), `Stated`/`statedSys` Horn completeness, AND-closure characterization, `Roster`, `Cases`, `Compl`, `Sparse`, `Coref`. Imports `Cascade` only — the most self-contained module of the series. |
| `series/MathTest/MathTest08/lean/MT08_Reference.lean` (1353) | `Pairing` recovery and three-failure statuses; interpretation families, forgetting/recombining via `Cascade.Reconstruction`; marked variables and certain answers (open/closed); Heim files; `Issue`, `ofQuestion`, `ofCover`, `overlap_not_partition`, `determines_iff_resolves`; Reiter `diagnosis_iff_minimal_hitting`. Imports `Cascade` only. |
| `series/MathTest/MathTest08/lean/MT08_BookII.lean` (1427) | Token reach rules with completeness (`horn_complete_reach`, `step_incomplete`), indexed/erased ↔ single-context/mixed reach, `translation_exact_iff`, exclusion over closed families (`closed_excluded_iff_noExit`, `closed_no_infoSys`), membership/registration tokens (`memSys`, `ent_shared_iff_bookII`, `ent_obsShared_iff_reg`), `shared_of_coregistered`, `route_through_coregistered`. |
| `series/MathTest/MathTest09/lean/MT09_Repair.lean` (828) | Latest rebuilt chain: `RealS`, `Rin`, `sat2`; `diag_of_one2`, `routeI_direct`, **`one_iff_fibre`**, `routeI_by_forcedWalk_label`; chamber branch (`composite_of_oneBody`, `routeI_of_chamber`, `Ch_*`); own-ended link with registrations (`Reg_*`, `Link_route_mixed`); dated tokens and persistence (`stage_mismatch_no_route`, `route_of_persist_arr`, `persist_dep_alone_insufficient`); ∀∃/∃∀. Imports `MT09_Chain`, `MathTest07`. |
| `series/MathTest/MathTest09/lean/MT09_Inherited.lean` (1116) | Inherited-side comparator and the unfolded convenience definitions: fixed-carrier 8.2 (`catalog_record_mixed`, `one_carrier_*`), named middle, common registration, MathTest08 token baseline (`B2_token_baseline_silent`), 6.2 via `shared_e_iff`, 7.1 composite (`identity_middle_iff_same`), body-grain variants. |
| `series/MathTest/MathTest09/lean/MT09_Review.lean` (275), `MT09_Review2.lean` (80) | Reviewer countermodels: ghost route, `link_registration_needed`, translation `inherited_B2_is_rebuilt_B2`, `count_range_needed`, `chamber_stage_needed`, `persist_arr_without_count`. |
| `series/MathTest/MathTest09/lean/MT09_Chain.lean` (932) | v1 chain, superseded by Repair but still the only home of attribution/compatibility (`PS₁`, `PS₂`, `Compat`, `Joint`), the Scott link, grain-collapse and `exact_record_fails_step`. |
| `series/MathTest/MathTest01/lean/MathTest01.lean` (~170) | Relaxation `ILaw`, pulse dynamics, periodic thresholds, rate-bound first crossing — depends on ASI (`ASIMath.*`) and Mathlib analysis, not on Cascade. |
| `series/MathTest/MathTest02/lean/MathTest02.lean` (~85) | Generic determination wrappers only (low value; case facts are hypotheses). |
| `series/MathTest/MathTest08/lean/MT08_Dev.lean`, `MT08_Comp.lean`, `MT08_C3*.lean` | Case drivers and comparison encodings — tied to case texts; reuse only as regression examples. |
