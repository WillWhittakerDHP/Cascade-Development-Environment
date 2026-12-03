# B3-A07 independent critic

**Scope.** I reviewed the investigator's modules `Kinds`, `Existence`, `Presentations`, `Correspondence`, `Readings`, `Change`, `SourcedOrganization`, `Rivals`, `Reconstruction`. No README account was present when I reviewed them. I checked them against the brief, Will's proposal, the two live records, and locked N-r2 Book I §§3, 4.4–4.5, 8, 9.5, 14.2 with their Lean (`Cascade/Family.lean`, `Cascade/Supply.lean`). My Lean is `CriticProbe.lean` (namespace `CascadeResearch.A07.Critic`). It imports the investigator's modules and edits none of them. It compiles with `~/lc.sh Kinds Existence Presentations Change CriticProbe`, with no errors and no `sorry`. Nothing here is adopted.

All of the investigator's proofs that I compiled check. My objections concern what the theorems are said to show.

## Findings

### 1. "Supply is not a family operation" does not show that Book I begins too late *(overstatement, consequential)*

`Reconstruction.supply_not_family_operation` shows that no map `F` on families makes the **unsupplied** question `isOpen.eval` have the supplied field. That follows from the codomain alone, because `isOpen.eval` never returns `inapplicable`. Book I already proves the same point and draws the same moral. §8.1 says "supplying a meaning can move a field outside the old field, so it is not a filter of a fixed family", and the Lean is `Cascade.Supply.meaning_change_not_restriction`. §8 then treats a meaning as a parameter with its own reading space.

Book I's own operations already express supply. §4.4 expansion pairs each case with interpretations of new vocabulary, and §4.5 calls "the interpretation of a new word" an act with a trace. The critic probe proves this directly. Expand the family by the meanings in play and ask the one question "the answer under the paired meaning". Then the unsupplied field and the supplied field are the fields of that single question on two restrictions of one family (`supply_as_restriction`, `vp_supply_is_restriction`).

**What should change.** Drop `supply_not_family_operation` as evidence for an upstream layer, or restate it as a variant of `meaning_change_not_restriction`. The live Book I question is one of **order and prominence**. Supply appears in §§3.3, 8, 9.5 and 14 after the family algebra of §4, and Will's "begins too late" may be a sequencing claim. It is not evidence that the family algebra cannot express supply. A real argument that Book I begins too late would need something the expansion encoding cannot preserve. Examples would be a meaning space that depends on organization, which `IQ` partly supplies, or provenance of who supplied a meaning. That argument has not been made.

### 2. The supply/accept non-commutation is the as-made versus re-read distinction *(alternative / reinterpretation)*

On the expanded family, supply and acceptance are both restrictions, so they commute by Book I's `restrict_comm` (`supply_accept_commute_expanded`). The pair that fails to commute in `Presentations.supply_accept_noncommute` is something else. One side is a report whose content is **frozen** under the meaning in force when it was accepted. The other is the same report **re-read** under the supplied meaning (`fibre_asMade`, `fibre_reread`, and the instance inside `vp_supply_is_restriction`). Book I §4.5 already has a neighbouring law: evidence in new vocabulary acts through its shadow and cannot be moved before the expansion that introduces it.

This reading is more useful than the investigator's. It ties the result to `Change.asMade_preserved_iff`, where an earlier assertion keeps its subject only if its as-made designation is kept. The same rule appears for meaning: an earlier acceptance keeps its content only if its as-made meaning is kept. That is a single provenance principle across designation and meaning, and it is the shared question for B3-A10. `supply_accept_commute_iff` is correct, but it is stated as a fact about two operations when it is really about two report semantics.

### 3. Schematic freedom is a restatement, and it deflates "different logical structure" *(overstatement / weakness)*

Over the investigator's chosen class, the evidence restrictions of a law family, schematic freedom is just freedom on the law family itself (`schematic_restrictions_iff`). So `coupled_schematically_free` adds nothing to `designation_existence_coupled.1`. The class is also chosen by the investigator ("fixed by the kinds' own laws"), which makes it a supplied premise.

More importantly, non-derivability does not register logical structure. Two Boolean coordinates of one Boolean product are schematically free of each other (`same_structure_schematically_free`). Will's sentence has two halves. "Cannot be derived from each other" is fairly captured. "Different logical structures … that is what it means to be an irreducible degree of freedom" is not captured at all. As a *strongest* reading of Will, schematic freedom is a deflation.

**What should change.** Keep schematic freedom as the reading of the non-derivability half. Add a structural criterion for the other half (see Alternative A).

### 4. The merge locality obstruction is an artifact of the closure law *(weakness)*

`merge_not_single_flag` is true, but merge is exactly the lattice join of the current identification with a single-pair identification. In other words it is a one-flag update followed by the transitivity closure. The probe proves this for every equivalence on three handles (`merge_eq_join_pair`). So the non-locality is the transitivity law the brief asks us to treat as substantive structure. It is not evidence that the encoding is bad. An encoding that keeps the law also needs the closure, and a label encoding fails "single coordinate" updates in the same way. What the obstruction actually points to is that join on identifications is not coordinatewise ∨. The probe turns that into a class-relative theorem (Alternative A).

### 5. The planned-absent discrepancy builds in the common subject as a premise *(error of framing)*

`Existence.plannedFamily` fixes `desig = some 0` in every case and has the site observation fix `ex 0 = false`. Both the identification of the plan entry with candidate 0 and the identification of the site observation with candidate 0 are premises. This is exactly the brief's first attack question. The type even declares a second planned candidate (`Cand := Fin 2`) and never uses it.

With the plan entry's designatum open between the two planned candidates, conformance becomes **underdetermined**, while the absence of candidate 0 stays determined (`planned_open_designation`). So the determined discrepancy is a consequence of a supplied designation. The account should say so and connect the case to A03's identification machinery. It should not present the case as a property of dual-domain designation.

### 6. "N-r2's reference *is* the inner-domain restriction" and the free-logic sourcing *(overstatement)*

- No theorem relates `DualCase` to `Cascade.Reference.World`. The only native link is `native_ref_exists`, which is denotation-implies-existence. `innerRef` is a construction from which N-r2-style reference *can* be obtained. The identification is an analogy, not a result.
- N-r2 already has the outer domain. Its bearers are tokens with an existence assignment (Book I §3.1), and the native `exists_ b` formula answers *no* about an absent candidate token, as A02 recorded. What is missing is **designation** into non-existent bearers, not non-existent bearers. `refExists_ne_no` concerns a description-presupposing existence question that the native language does not force anyone to use. It is correctly stated as "description-based", but the prose leans on it as if it showed an inexpressible *no*.
- On sourcing: dual-domain semantics for positive free logic is correctly attributed to Leblanc–Thomason (1968) and Lambert. Standard dual-domain semantics makes every singular term denote in the outer domain, though. `DualCase.desig : Option C` keeps a gap for non-designation, and `positiveRead` returns `none` there. The construction is therefore a hybrid: positive over the outer domain and neutral (gappy) for failed designation. It should be named that way. The negative-free-logic collapse (`negative_eq_collapse_neutral`) is correctly characterized.

### 7. Several Readings results are restatements, and warrant is truth by fiat *(overstatement)*

- `misdesignation_leaves_target_open` takes underdetermination on a subfamily as its hypothesis and concludes it on the larger family. That is `Field.mono`.
- `plan_observation_never_settles` assumes `hfree`, which already says the installation varies within each plan fibre.
- `anchored_report_settles` restricts to `about m = t`. This is the common-subject premise again, now stated as a theorem.

None of these is wrong, but the docstring's "reading frame" of intended, installed, observable and warranted has no structure linking the four maps. "Warranted" never appears separately from "accepted = restricted to cases where the report is true". So the module **confuses warrant with truth of the observed value**, and the brief asks critics to check for exactly that. A report that is accepted but possibly mistaken (a source-reliability parameter, or Book I §9.1's "reading a report both ways") is never modelled. The docstring should say "accepted" where it says "warranted".

### 8. Organization as a sourced attribution avoided the organizational change *(weakness)*

`SourcedOrganization` represents organization as a Boolean "has part p" with a domain law. `strict` and `ifPresent` are Book I §3.2's `strict` and `ifDenotes` policies transposed from denotation to part-presence. The withdrawal result is `Supply.no_withdraw_on_families` again, and the module says so. No connections, interfaces, placements or regroupings appear. Those organizational changes are what motivated the claim (Book II), and they are where a "different logical structure" for organization would show itself. The headline "organization as something attributed and revised" claims more than the module supplies. A test that would discriminate: a claim "p and p′ are connected" under withdrawal of a part claim, with the connection presupposing both parts.

### 9. Formed presents restate a Book I remark *(overstatement of novelty-in-scope)*

`Formed Adm Resp u` is definitionally Book I's `expand Adm (fun c => {c' | Resp c u c'})` (`formed_eq_expand`, proved by `rfl`). `formed_fst` is `fst_image_expand` (`formed_fst_from_book`). The §4.4 remark already says time-like extension by a transition contract is an expansion that preserves present answers exactly when every member has a successor. `field_formed_eq_iff` is the per-question version of `expand_fixed_not_necessary`. These results belong in the account as transfers that relate the historical `formed_iff_hasSucc` to Book I. They should not be described as "proved here generically", and they do not decide the dependency order of PA-B04/G01.

### 10. The observational rival is weakened by the twins' stipulation *(weakness)*

`Rivals.identity_records_separate` concludes that every separating record is an identity record. That follows from `twinAttr` ignoring the body. The twins are attribute-indiscernible *in the chosen record vocabulary*. A fair rival would include relational and occasion-indexed records, such as position or continuity of tracking between occasions. Those separate ordinary twins without naming the body. The only robust form of the rival's limit is invariance: records whose satisfaction is invariant under a swap of the twins cannot separate them, as with Black's spheres. The conclusion should be restated relative to a vocabulary invariant under a stated symmetry. The "relocates identity" verdict then holds only for those symmetric cases.

### 11. Smaller points

- `Kinds.joint_represents` is `Field.comp`.
- `Reconstruction.dependent_trichotomy` is `Field.trichotomy`.
- `Correspondence.crossed_same_field_opposite` restates A01.

These are fine as connective lemmas but should not be counted as findings. `transport_iff` is the most solid general result in the return, and it is honestly stated.

## Productive alternatives (in `CriticProbe.lean`)

**A. Operation-faithful irreducibility of identity (class-relative).** Take the identity kind among three handles with its own operations: merge-closure `joinF` and common refinement `meetF`. Its lattice is not distributive. The three crossing identifications {01}{2}, {02}{1}, {12}{0} violate distributivity (`crossing_facts`). Therefore no map into **any** distributive lattice can be injective on identifications and carry merge and refinement to `⊔` and `⊓` (`no_distributive_encoding`). In particular, Boolean existence attributions of three candidates (`Fin 3 → Bool`, pointwise operations) cannot encode identity with its operations (`identity_not_existence_shaped`).

This is the kind of statement the brief asks for: an irreducibility claim that names the class of reductions it excludes. It is also a strongest reading of "different logical structure" in a form non-derivability cannot express. **Limits:**
- It assumes merge and refinement are the kind's operations, which is supplied.
- It says nothing about the values being independent of existence.
- It does not exclude encodings in which the operations are not lattice operations, such as pair flags with a closure step.
- The analogous claim for organization (Book II's operations) is open and is the natural next test.

**B. Supply as expansion and restriction, and the as-made principle.** `supply_as_restriction`, `supply_accept_commute_expanded`, `fibre_asMade` and `fibre_reread` give a reconstruction in which Book I's existing §4 algebra expresses supply. The real asymmetry sits in how a report's content is bound to the meaning in force when it was accepted. This suggests a Book I change smaller than a new upstream layer, and better supported by the mathematics: state the as-made binding of reports (meaning and designation) as one provenance principle beside §4.5's shadow law and §9's supports.

**C. The planned-absent case with designation open** (`planned_open_designation`). This is the control the existence account was missing.

**D. Formed presents as expansion** (`formed_eq_expand`). This places the formed/admissible distinction at Book I §4.4 rather than as a new carrier.

## Where the investigator is right

- **Separating non-derivability, free combination and coupling.** The separation is clean and correct, and `designation_existence_coupled` keeps both of the brief's live points without building in either verdict.
- **`Presentations`.** Absent coordinates are not null values; the null encoding is faithful exactly under the domain law (`mem_range_nullEncode_iff`). The four absences are realized distinctly. `uninterpreted_survives_evidence` is a real distinction from open evidence.
- **`transport_iff`.** It shows precisely what a transport theorem assumes (totality and respect of labelled answers), with honest composition through the middle family. `field_trStatus` and `trStatus_comp` give a usable partial-reorganization calculus.
- **`criterion_as_admission`.** It captures the valve worry from the record well.
- **`asMade_preserved_iff` and `same_answer_different_change`.** These correctly separate correction from physical change at the level of admitted worlds, even though the socket example builds the disjointness in.
- **Tone of scope.** Most docstrings say "scoped obstruction" and "not a universal impossibility". The overstatements above are mostly in the interpretive glosses (findings 1, 3, 6, 7, 9), not in theorem statements.

## Unresolved disagreements to put to the investigator

1. Is there any supply phenomenon that the expansion encoding fails to preserve? Two candidates are meanings whose space depends on organization, and provenance of the supplier. If there is, *that* would be the evidence that Book I begins too late.
2. Should "different logical structure" be read algebraically, as in Alternative A? If so, what are the operations of the organization kind, and is that algebra distinct from both the identity and existence algebras?
