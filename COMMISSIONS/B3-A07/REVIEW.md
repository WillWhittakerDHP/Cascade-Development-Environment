# B3-A07 — managing review and connected questions

**Reviewed December 2, 2026 (America/New_York); provisional research, not adoption.** A07 substantially advances the broad [issued inquiry](README.md), especially through an operation-preserving obstruction for identification, an exact correspondence theorem and connected work on meaning supply and revision. Its internal critic improved the mathematics and the framing. The return does not establish a complete theory of attribution kinds, a full free-logic interpretation of Cascade or a finished reconstruction of Books I–II. Its written engagement with external theories is less developed than its internal Lean mathematics.

Following Will's [current direction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#live-questions-without-permanent-tracks), the findings and objections are reconciled into the existing research register. No successor commission or permanent attribution track is created.

## Exact sources and verification

| Source | Identity |
| --- | --- |
| Return | [PR #33](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/33), head `889866c907bca42fe451dee24dec5665bdd3e8f1` |
| Issued base | `a55503a78af2507dab09d974972ab513afb0ce70`, branch `research/b3-a07-attribution-meaning` |
| Account and formal development | [Twelve modules and explanation](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/889866c907bca42fe451dee24dec5665bdd3e8f1/COMMISSIONS/B3-A07/attribution) |
| Criticism and response | [CRITIC.md](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/889866c907bca42fe451dee24dec5665bdd3e8f1/COMMISSIONS/B3-A07/attribution/CRITIC.md), `CriticProbe.lean`, `Response.lean` and the account's response table |
| Comparison foundation | Exact [N-r2 receipt](../B3-A01/FOUNDATION_LOCK.md), source commit `1487703e509dd1acffe533448e7d486028aa15e1`; native prose and definitions checked directly |
| Connected return | [A08 review](../B3-A08/REVIEW.md), preserving its different formation, factorization and operational assumptions |

**Independent verification passed.** The [source-bound report](review/SOURCE_BOUND_VERIFICATION.json) records fresh elaboration of all twelve submitted Lean modules at exactly the head above, compared with the issued base. The checker performed 38 module elaborations because local dependencies are rebuilt for entry points; the twelve distinct modules contain 658 persisted declarations. The admitted-proof controls all behaved as expected, including rejection of a hidden `sorryAx`. Persisted-declaration audits report only `Classical.choice`, `Quot.sound` and `propext`. Compiler warnings are retained in the report.

This reused a verified N-r2 foundation build after checking the 372-file manifest, toolchain, package pins and build identity; it was not a fresh replay of all foundation proofs. Admission checks combine Lean's `hasSorry` diagnostics with persisted-declaration audits; explicitly suppressed anonymous examples are outside the latter scope. The return's [research CI run](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/47002264695) also passed. These checks establish the submitted formal consequences, not the adequacy of their interpretations. The additional small examples below are analytical review arguments, not new Lean results. Historical preparation results count as transferred only at the scope actually re-proved.

## 1. Different logical structure: a meaningful obstruction

The critic's `no_distributive_encoding` is the strongest structural result. Consider identifications of three fixed handles, with **merge-closure** as join and **common refinement** as meet. The five possible equivalence relations form this small lattice; moving upward adds identifications:

```mermaid
flowchart BT
    D["0 | 1 | 2"] --- A["01 | 2"]
    D --- B["02 | 1"]
    D --- C["12 | 0"]
    A --- T["012"]
    B --- T
    C --- T
```

Let the three middle identifications be `a`, `b`, `c`. Then `b ∨ c` identifies all three, so `a ∧ (b ∨ c) = a`. But `a ∧ b` and `a ∧ c` are both discrete, so `(a ∧ b) ∨ (a ∧ c)` is discrete. Distributivity fails.

Consequently, **no injective encoding into any distributive lattice can carry both these operations to its join and meet**. Boolean coordinates with pointwise OR and AND are one excluded target. This gives a precise mathematical reading of one aspect of Will's proposal about different logical structures. It strengthens the A08 lesson: a change of coordinates cannot remove this obstruction while preserving the specified operations.

The choice of operations remains supplied. The theorem concerns equivalence relations on fixed handles, not a complete account of physical identity, partial reference, changing handles or temporal continuity. Boolean flags with transitive closure remain a faithful representation; a new identity primitive is not forced. Nor does the theorem establish arbitrary independent selectability of existence and identity values.

Two surrounding claims need correction. `labels_not_faithful` shows that unnormalised label vectors contain redundant names: globally renamed labels decode to the same identification. It does not rule out faithful canonical labels, such as the least member of each class. `joint_represents` preserves questions factoring through the selected pair of attributions. It does not preserve every world question, provenance or subsequent operation, and does not show that no field comparison could ever expose a loss in a specified encoding class.

## 2. Non-derivability, free combination and the chosen law family

`designation_existence_coupled` cleanly separates non-derivability from free combination. Denotation implies existence, giving three admitted value pairs:

| Exists | Denotes | Admitted |
| --- | --- | --- |
| No | No | Yes |
| Yes | No | Yes |
| Yes | Yes | Yes |
| No | Yes | No |

Neither attribution determines the other, although their values do not combine freely. Conversely, free combination with nontrivial marginal fields does imply mutual non-derivability. This supports a generous reading of separately borne kinds that still obey coupling laws.

The direction under evidence matters: restricting a family while keeping the attribution maps fixed can **create derivability**, not destroy an existing derivation. The PR description's statement that evidence can create non-derivability reverses this; `derivable_antitone` and the README state the correct direction.

`SchematicallyFree` distinguishes a particular inquiry from a chosen class of inquiries. Its union characterization is exact, and over all evidence restrictions it reduces to freedom on the original law family. It remains relative to the supplied maps and family. It does not make the property intrinsic to a bearer or uniquely identify the correct interpretation of the owner's hypothesis. Two Boolean coordinates with the same algebraic structure can already be mutually free; the structural obstruction in §1 does additional work.

## 3. Organization: a useful summary with operation-specific losses

For three fixed parts and undirected links, `Response.comp_join`, `comp_not_meet` and `comp_surjective` prove that connected components form a surjective, join-preserving summary of link sets, which does not preserve intersection as common refinement.

This is informative, but grouping is determined by the links; the two layers are not independent degrees of freedom or a classification of all organization. A chain with links `{01,12}` and a triangle with `{01,02,12}` have the same current grouping. Delete link `12`: the chain separates part 2, while the triangle remains connected. Thus the current component summary cannot determine every later link-deletion answer. This analytical example connects A07 to A08 and A06's operation-relative sufficiency questions.

Directed reach, hierarchy, ports, placements, varying membership and meaningful reorganization remain outside this finite fragment. `SourcedOrganization` studies part presence and state-report policies, not all those structures. Its withdrawal example is sound: a strict state claim can continue to establish part presence after the explicit presence source is withdrawn, whereas a conditional claim need not. Equal currently accepted families can therefore need different withdrawal results (`same_family_before`, `no_withdraw_on_family`). This calls for adequate retained support, not necessarily a complete history or a new primitive beyond enriched families.

## 4. A precise correspondence theorem, without supplied sameness becoming a conclusion

`transport_iff` says that labelled fields agree for **every source subfamily** and its relational image exactly when:

1. Every admitted source case has an admitted target counterpart.
2. Every admitted related pair gives the same labelled answer.

The converse is substantive: testing singleton subfamilies forces both requirements. `transport_comp` correctly uses admitted middle cases. Common coarse views supply positive examples, and `internal_counterpart_iff` characterizes factorization through the view, with its nonempty answer-type hypothesis.

These results assess a proposed correspondence. They do not discover common subject, occasion, quantity meaning or a justified matching from equal fields. For agreement over all target restrictions in the opposite direction, converse totality is a further requirement. It is **not A06's zigzag condition**: the latter concerns chains of shared-inside/shared-outside links within an interface fibre. The README's identification of the two should be removed.

The partial transport `trStatus` assigns `uninterpreted` when a new case has no old counterpart. This is a defined transport policy, not a theorem that the new case cannot receive an independent interpretation. Its composition law is useful at that stated policy.

## 5. Missing coordinates, missing meaning and diagnostic statuses

`Pres` supplies a heterogeneous dependent carrier with organizations, candidate attribution and organization-specific coordinates and value types. The optional-coordinate encoding theorem is narrower: it concerns `UPres C V`, one common coordinate universe and one value type, with the organization tag retained. Its exact range is the domain law. It is not yet a general encoding theorem for arbitrary heterogeneous `Pres.Val`, nor does it supply the physical interpretation of organizations or their correspondence.

As in A08, nested tags preserve a distinction that flattening can lose. If `V` itself has a no-reading value, outer `none` can still mean absent coordinate while `some none` means present coordinate with no reading. A theorem excluding an outer-null value at a present coordinate does not prohibit null-like ordinary values in the coordinate's own type.

`IQ.eval` totalizes a partially interpreted question into `Status A`, distinguishing `uninterpreted`, `inapplicable` and an ordinary value. This yields a **diagnostic** field and partition. It does not make `uninterpreted` an ordinary answer to the original unsupplied question, and it does not prove a blanket impossibility of representing missing meaning as a tagged value. `uninterpreted_survives_evidence` requires an uninterpreted organization still to have an admitted case after the restriction. Evidence that eliminates that organization can eliminate the diagnostic status.

These are substantial partial answers to PA-A03 and PA-B01. Procedure refusal and the adequacy of an interpreted question remain separate matters; a diagnostic encoding does not discharge the execution contract.

## 6. Existence and free logic: keep the atomic comparison and qualify the classification

The proposed `innerRef` retains designation only when its designated candidate exists. It therefore forgets which absent candidate was designated. This is a useful general loss result. A positive outer-domain reading can still evaluate an attribute of a designated absent candidate, while an inner-reference reading cannot. The construction also permits designation to fail altogether; it is a hybrid rather than exactly the standard dual-domain setup in which every constant receives an outer-domain denotation. Compare Graham Priest, [Free Logics, §§13.2.2–13.2.3](https://www.cambridge.org/core/books/abs/an-introduction-to-nonclassical-logic/free-logics/2D012F54D01C853E52144260BD240A8E); the publisher's accessible excerpt states the latter assignment rule.

The repaired native bridge is real but scoped. `Response.native_ref_is_inner` concerns one input with one description and candidates 0, 1 or nothing, and preserves that description's reference and those two existence values. `toWorld` sets ordinary attributes to false and discards other proposed content. This is a projected representation theorem, not an equivalence of all worlds, inputs, formulas or updates.

The claim that Cascade's polar questions *are* neutral free logic remains too broad. Exact N-r2 `Reference.fsemA` uses classical `Prop` connectives, evaluates failed-reference attribute atoms as false, and quantifies over declared descriptions. `answerOfA` adds an independently supplied presupposition gate. If `W.ref d = none`, then:

| Native question | Answer in that world |
| --- | --- |
| Presupposition `tt`, body `not (attrIs a d true)` | Yes |
| Presupposition `denotes d`, same body | Inapplicable |
| Presupposition `tt`, body `exists_ b`, with `W.ex b=false` | No |

The neutral-style behavior is supplied by the gate. `negative_eq_collapse_neutral` compares atomic readings; it is not a connective- or quantifier-preserving translation of a full logical calculus. For example, preserving a neutral gap under negation and then collapsing it differs from collapsing first and Boolean-negating. These consequences follow analytically from the definitions; no additional Lean theorem is claimed here.

The four possible fields of a total Boolean question are likewise precise: empty, true only, false only, or both. They are four inquiry possibilities, not four physical existence values or a derivation of the four intended/actual combinations. The model's Boolean existence is supplied. The planned-absence discrepancy is coherent under the supplied common-subject identification; the critic correctly shows that open designation can reopen conformance while a particular candidate's absence remains determined.

The return's written source record gives one external encyclopedia link and names earlier authors without precise primary reading anchors. It supports a useful conceptual comparison and substantial internal Lean work, but does not demonstrate completed study of a body of free-logic theory. That larger learning question remains available.

## 7. Accepted truth, warrant and preservation of claims as made

The general plan-observation theorem is useful: if observation factors through plan and every admitted plan fibre retains installation variation, every nonempty restriction by observation outcomes leaves the installation open. Its positive companion gives a sufficient route through a conformance law and plan-separating observations; those conditions are not necessary for every installation question.

Accepted reports in `Readings` restrict to cases where their propositions are true. The occurrence of a possibly mistaken report and justification for trusting it are not modelled. The investigator accepts this limitation; retain **accepted** rather than **warranted** as the interpretation of these constructions. Nor must an accurate report about another candidate be uninformative: a supplied coupling law can connect it to the target. The formal open-target result correctly assumes residual variation.

`criterion_as_admission` captures the defective-instance concern. Nonempty evidence of failure yields a determined negative answer when performance is asked as a question; imposing performance as admission makes that evidence inconsistent. Its other conclusion is only that every surviving conforming case answers true. There may be no such cases, so the phrase *vacuously determined* conflicts with `Field.Determined`'s nonemptiness requirement.

The as-made principle also needs precise scope. `asMade_preserved_iff` fixes one Boolean attribute interpretation and assumes that the admitted worlds separate candidates. Under those premises, preserving all its assertions about a handle is equivalent to leaving that handle's designatum unchanged. This does not prove that literal retention of both original designation and meaning is universally necessary. Nonseparating candidates or meanings agreeing on the admitted family can preserve the same content.

A coordinated change gives a stronger analytical illustration. For a permutation `π` of candidates, set `d₁ = π ∘ d₀` and `val₁(w,c) = val₀(w,π⁻¹(c))`. Then `val₁(w,d₁(h)) = val₀(w,d₀(h))`: content is preserved although both representations changed. Retaining the original binding is a useful sufficient policy; an explicit meaning-preserving translation can do the same work. The needed retained information depends on later operations, such as source withdrawal or recovery of an earlier construal, and need not be the complete history.

`correct_preserves_worlds` changes only the designation coordinate by definition. The socket example compares different hypothesis families with the same answer, not two fully developed updates on one original inquiry. Recomputing affected claims, reopening the old subject, narrowing the new one and recovering an earlier warranted answer remain live PA-E04 questions.

## 8. Bring A07 and A08 together at their actual hypotheses

A07's `Formed Adm Resp u` contains pairs `(c,c′)` with `c ∈ Adm` and `Resp c u c′`. It has no separate requirement that `c′ ∈ Adm`. A08's `formedAt` explicitly requires the successor to be admitted. To identify their condition projections, supply A07's relation as `step c u c′ ∧ c′ ∈ Adm`, or establish an appropriate closure law. Otherwise an inadmissible successor distinguishes them.

With the relation stated correctly, A07 adds a useful question-relative refinement. `field_formed_eq_iff` says that preserving one current-condition field requires a nondeadlocked representative for **each realized answer**, not a successor for every condition. Taking the identity question recovers case coverage. For example, losing a deadlocked condition need not change the yes/no field if another continuing condition has the same answer. It still loses that condition and may lose other questions.

`Critic.formed_eq_expand` identifies the generic construction as existing Book I expansion. This explains an available mathematical construction; it does not erase the semantic difference between an admitted condition, an available response and a realized edge. A08's viability questions additionally concern repeated continuation and its choice quantifiers.

## 9. What the return earns about Books I–II

Direct inspection of exact N-r2 contradicts the README's claim that supply and designation appear only after the family algebra. Chapter 1 already introduces descriptions, candidate bearers and source policies. Chapter 3 treats bearers, reference, attributions and supplied structure. Chapter 4 then gives the family algebra, including expansion and acts with traces. Chapters 8 and 9 develop meanings and supports.

The critic's `supply_as_restriction` and `supply_accept_commute_expanded` construct a successful use of that existing algebra. The apparent noncommutation concerns freezing a report under its old reading versus re-reading it under a new one. Failure of a bare current family to retain source history is not failure of an expanded, provenance-carrying family to represent it.

There remains a serious reconstruction question: which kinds, designation relations, partial meanings, correspondences and provenance operations deserve explicit treatment and greater prominence, and which earlier results survive a proposed replacement? The current return gives candidate components and a proposed chapter arrangement. `dependent_trichotomy` reuses the generic field theorem on the dependent carrier; it does not establish that every reference-specific or executable result in Book I §§2–15 transfers unchanged. The one-input reference bridge also does not establish that blanket reconstruction.

Both a more explicit upstream attribution account and a stronger Book II treatment of attributed organization remain useful alternatives. The source and proofs support investigating them; they do not choose the complete architecture.

## Live research memory

The existing bearer, intended/observed, kinds-of-change and state-formation records carry the reviewed parent findings. PA-B02 receives the exact correspondence result; PA-B01 and PA-A03 receive the dependent-carrier and diagnostic-status distinctions; PA-E04 and SUPPLY retain the qualified revision/provenance and earlier-book questions. Their earlier source identities and unmet scope are preserved. No parent record is closed and no mathematical adoption follows.

The shared question sharpened by A07 and A08 is: **which meanings, admissibility conditions and operations must a representation preserve to count as a reduction of an attribution kind?** The identity lattice gives an operation-preserving obstruction; graph connectivity gives a useful representation that loses some later operations; the supply reconstruction gives a successful use of existing primitives; revision shows why a present answer family can be an insufficient retained account. These outcomes should remain in conversation rather than be forced into one predetermined answer or separate permanent tracks.
