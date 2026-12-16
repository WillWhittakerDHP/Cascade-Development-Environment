# Support, exclusion and withdrawal

A conclusion is drawn from a stock of premises. Later some of the premises are withdrawn. Does the conclusion still stand?

The question comes in two forms. In the first the conclusion is a particular answer: these answers are excluded, or this answer is determined. In the second it is the ability to answer at all: some acceptable response is still warranted, though perhaps not the one first given. Both forms are one statement about an upward-closed family of premise sets, applied to two different families. The statement needs one hypothesis, that every sufficient set contains a minimal one, and needs exactly that. The two forms part where the minimal sufficient sets of the second stop recording which response they serve. On a finite stock the hypothesis always holds. On an infinite stock it can fail, and it can fail for either form while holding for the other.

## The objects {#objects}

### Premises, situations and exclusion {#objects-adopted}

The setting is the adopted one of `Cascade.Support`. There is a type M of situations with a background set base ⊆ M, a type P of premises with `prem p m` saying that premise p holds in situation m, and a question q : M → A assigning each situation its answer. A set S of premises admits the situations of the background in which every premise of S holds. More premises admit fewer situations.

{{lean Cascade.Support.fam Cascade.Support.fam_anti}}

S excludes a set X of answers when no situation it admits answers in X. An exclusion is kept when premises are added.

{{lean Cascade.Support.Excludes Cascade.Support.Excludes.mono}}

A catalogue C is the stock of premises on record. A support of the exclusion within C is a subset of C that excludes X and has no proper subset that does. A premise p of C is essential when C excludes X and C ∖ {p} does not.

{{lean Cascade.Support.IsSupport Cascade.Support.Essential}}

Minimality of a support is among all premise sets; the catalogue enters only through S ⊆ C. This is what lets supports be compared across a catalogue and the part of it left after a withdrawal.

### Sufficient sets and their grounds {#objects-family}

Nothing below uses more of an exclusion than that it is kept when premises are added. So the general development takes any family U of subsets of a type α, read as the sets that suffice for something, and asks only that U be upward closed. A ground of U is a minimal member. The grounds inside a stock C are written `Grounds U C`. Withdrawing Y from C leaves C ∖ Y; Y need not lie inside C.

{{lean IsGround Grounds}}

Two conditions on U are named because the results turn on them. A stock C is minimal-ground complete for U when every member of U inside C contains a ground. U is compact when every member contains a finite member. Neither is assumed anywhere unless stated.

{{lean MinComplete Compact}}

### The family of an exclusion {#objects-excluding}

The premise sets that exclude X form an upward-closed family, and its grounds inside a catalogue are exactly the adopted supports. The second statement holds by unfolding the two definitions, so every result about grounds is a result about supports.

{{lean Excluding isUpperSet_excluding grounds_excluding_iff}}

## What survives with no hypothesis {#what-survives}

Two facts about a withdrawal are free.

The first holds for any family, upward closed or not: the grounds inside what is left are the grounds of the original stock that avoid the withdrawal. A withdrawal destroys the grounds it meets and creates none, because being a ground of U does not refer to the stock. More generally, the grounds inside a smaller stock are the grounds that lie inside it.

{{lean grounds_sdiff grounds_sub}}

The second uses upward closure only: a ground that avoids the withdrawal still suffices.

{{lean survives_of_ground}}

So which grounds remain, and that a remaining ground keeps membership, need no hypothesis. What is not free is the converse: if membership survives, must some ground have survived? That is the subject of the next section.

## The survival criterion {#criterion}

Let U be upward closed and C minimal-ground complete for U. Then a subset of C suffices exactly when it contains a ground of C.

{{lean mem_iff_ground_sub}}

Applied to T = C ∖ Y this is the criterion, in two forms: membership survives the withdrawal of Y exactly when some ground avoids Y, and is destroyed exactly when Y meets every ground.

{{lean survives_iff dies_iff}}

For a single premise p the hitting form says that removing p alone destroys membership exactly when p lies in every ground.

{{lean single_dies_iff}}

No hypothesis that C itself is a member is needed in `single_dies_iff`: if C is not a member then, by upward closure, neither is C ∖ {p} and C contains no ground, so both sides hold.

Completeness is used in one direction only. That a surviving ground gives membership is `survives_of_ground`. That surviving membership gives a surviving ground is where a member of U inside C must contain a ground.

### Completeness is exactly the hypothesis {#criterion-exact}

{{lean minComplete_iff_survives}}

For an upward-closed U and a fixed stock C, the criterion holds for every withdrawal if and only if C is complete. The proof of the new direction withdraws a complement: given a member T ⊆ C, withdraw C ∖ T; what is left is T, and a ground of C that avoids C ∖ T lies inside T. So no weaker condition on the pair (U, C) gives the criterion for all withdrawals, and the remaining question is when completeness holds.

The statement quantifies over all withdrawals from one stock. It does not say that the criterion fails for each withdrawal from an incomplete stock.

### Where completeness comes from {#criterion-sources}

A finite member of any family contains a ground: descend through proper subsets that are still members; in a finite set the descent stops. Hence every finite stock is complete for every family.

{{lean exists_ground_of_finite minComplete_of_finite}}

If U is compact, every member contains a finite member and so a ground; then every stock is complete, finite or not. Completeness also passes to smaller stocks, so the criterion can be applied again to what a withdrawal leaves.

{{lean minComplete_of_compact MinComplete.mono}}

Compactness is sufficient and not necessary; the section on the infinite case gives a family that is complete and not compact.

## Keeping a particular answer {#particular-answer}

### An exclusion {#exclusion}

Take U to be the family `Excluding` of an exclusion. Its grounds inside C are the supports, and the criterion reads: withdrawing Y keeps the exclusion exactly when some support of the catalogue avoids Y, and loses it exactly when Y meets every support.

{{lean exclusion_survives_iff exclusion_dies_iff}}

The hypothesis is completeness of the catalogue for this exclusion: every excluding subset of C contains a support. It is exactly what the criterion needs.

{{lean excluding_minComplete_iff}}

Two companions. With no hypothesis, the supports of what is left are the supports of the catalogue that avoid the withdrawal. On a complete catalogue, a subset still excludes exactly when a support of the catalogue lies inside it; read with T as the premises that were on record before others were added, this says that T alone excludes exactly when some support of the enlarged catalogue lies inside T.

{{lean isSupport_sdiff_iff excludes_sub_iff}}

For finite catalogues the criterion holds outright, and it is already in the adopted release in another shape. `Cascade.Support.exists_support` says that a finite excluding subset of a catalogue contains a support, which gives completeness of a finite catalogue. `Cascade.Support.recorded_iff_support`, taken with R = C ∖ Y, is the criterion; `excludes_sub_iff` is the same statement with finiteness of C replaced by completeness.

{{lean exclusion_survives_iff_finite}}

{{lean Cascade.Support.exists_support Cascade.Support.recorded_iff_support}}

The corpus proves the adopted finite statements, and the inherited restatements of them, again from the general development, and Lean checks that each recovered statement is the same type as the original. The evidence view lists them.

> [!open] recovery-server-check
> The statement-identity checks of the recovered results have been elaborated on a session copy of the foundation, not on the research server at a pinned commit.
> from: s8eg9qwr

> [!open] instance-ties-unbuilt
> Two inherited withdrawal criteria are instances of `exclusion_survives_iff` by reading only, with no Lean tie: the form in which the withdrawn set is everything depending on a withdrawn entry, and the hitting form for readings that extend after windows are withdrawn.
> In the first, the withdrawn set Y is the set of tokens that depend on the withdrawn grounds (`CascadeResearch.Revision.exclusion_survives_iff`). The translation of the second is argued where it is recorded. Neither statement has been proved from the criterion here.
> from: n56gptr9 jnpnxd45 s8eg9qwr

### An essential premise {#essential}

An essential premise lies in every support, with no hypothesis: a support that avoided p would still be inside C ∖ {p} and would keep the exclusion.

{{lean Cascade.Support.Essential.mem_support}}

The converse is the single-withdrawal case of the criterion. It needs completeness, and it needs the catalogue to exclude, which is part of the definition of essential.

{{lean essential_iff_forall_support'}}

So on a complete excluding catalogue the essential premises are the premises common to all supports. When two supports are disjoint no premise is essential, and the exclusion can still be lost by withdrawing several premises together: essentiality tests single withdrawals, and `exclusion_dies_iff` is the test for sets. The worked inquiry below has such a case.

> [!limit] essential-needs-completeness
> Without completeness "lies in every support" does not imply "essential".
> In the adopted infinite catalogue no set is a support, so every premise lies in every support vacuously, while removing one premise from the catalogue leaves an unbounded set, which still excludes. The adopted release states this as `Cascade.Support.Infinite.none_essential`. The catalogue is described in the section on the infinite case.
> grounds: Cascade.Support.Infinite.no_support Cascade.Support.Infinite.excludes_iff excluding_infinite_not_minComplete
> from: h46a43va

### A determined answer {#determined}

A set Γ of situations determines the answer a when Γ is not empty and every situation in it answers a. A premise set determines a when the situations it admits do; equivalently, when it admits a situation and excludes every answer other than a.

{{lean Cascade.Answer.Field.Determined Cascade.Support.determined_iff_excludes}}

Withdrawal enlarges the admitted family (`Cascade.Support.fam_anti`), so a consistent stock stays consistent and only the exclusion is at stake. Two consequences follow. First, withdrawal can lose a determined answer and cannot replace it: any answer determined by part of a catalogue that determines a is a itself.

{{lean determined_sub_eq}}

Second, the criterion applies with X the set of answers other than a. If C determines a and is complete for that exclusion, a subset of C still determines a exactly when it contains one of its supports, and what is left after withdrawing Y still determines a exactly when one of those supports avoids Y.

{{lean determined_sub_iff determined_survives_iff}}

The supports here are supports of the exclusion of every other answer, within C. The hypothesis that C determines a supplies the admitted situation; completeness is asked of that one exclusion.

## Keeping the ability to answer {#any-answer}

### Warranting a response, resolving a demand {#demand}

A demand is given by a relation R, with `R m a` saying that the response a is acceptable in situation m. Several responses may be acceptable in one situation, as when one is asked to name some item with a property and not a specific one. A premise set warrants a when a is acceptable in every situation the set admits. It resolves the demand when it warrants some response.

{{lean Warrants Warranting Resolving}}

Resolving asks for one response that is acceptable throughout the admitted situations. It is stronger than asking that each admitted situation have an acceptable response.

Warranting a fixed response is an exclusion: of the answer "no" to the question "is a acceptable here?". So the grounds of `Warranting` for a inside a catalogue are the supports of that exclusion, and everything in the previous section applies to a single response.

{{lean warrants_iff_excludes warranting_eq_excluding}}

The resolving sets are the union over the responses of the warranting families. A union of upward-closed families is upward closed, so the general development applies to the resolving sets as well. It applies to a different family, with different grounds.

{{lean resolving_eq_iUnion isUpperSet_warranting isUpperSet_resolving}}

### Two criteria from one theorem {#two-criteria}

The response a survives a withdrawal exactly when a ground of a avoids it. The demand stays resolved exactly when a minimal resolving set avoids it. Both are `survives_iff`. The hypotheses differ: the first asks the catalogue to be complete for the sets warranting a, the second for the resolving sets. A finite catalogue is complete for both.

{{lean response_survives_iff resolution_survives_iff}}

{{lean resolution_survives_iff_finite}}

### How the two levels are related {#levels}

A warranted response resolves the demand, and resolution survives a withdrawal exactly when some response does. Both are immediate from the definitions.

{{lean resolving_of_warrants resolution_survives_iff_exists_response}}

Every minimal resolving set is a ground of some response. The converse fails: a ground of one response can properly contain a ground of another, and then it is not a minimal resolving set. The example of label loss below has one.

{{lean ground_resolving_ground_response}}

> [!argued] min-resolving-from-response-grounds
> On a catalogue complete for the resolving sets, or complete for every response, the minimal resolving sets are exactly the inclusion-minimal members of the union of the responses' grounds.
> One inclusion needs no hypothesis: a minimal resolving set is a ground of some response (`ground_resolving_ground_response`), and no ground of any response lies properly inside it, since that ground would resolve. For the other, let S be inclusion-minimal among the grounds of all responses and suppose a proper subset T resolves. Under completeness for the resolving sets, T contains a minimal resolving set, which is a ground of some response properly inside S. Under completeness for every response, T warrants some b and so contains a ground of b properly inside S. Either contradicts the choice of S. The inherited Lean for the equality is not part of this corpus.
> grounds: ground_resolving_ground_response
> from: v5fwewt6 mvt27zp8 ts5h2q63

### Label loss {#label-loss}

The smallest example has two premises p and q. A situation records whether p holds and whether q holds, and all four situations are in the background. Response a is acceptable where p holds; response b is acceptable where both hold. A second demand, R′, exchanges the two labels.

{{lean LabelLoss.prem LabelLoss.R LabelLoss.R'}}

A premise set warrants a exactly when it contains p, warrants b exactly when it contains both premises, and resolves the demand exactly when it contains p.

{{lean LabelLoss.warrants_a LabelLoss.warrants_b LabelLoss.resolving_iff}}

So the only minimal resolving set is {p}. The set {p, q} is a ground of b and is not a minimal resolving set.

{{lean LabelLoss.ground_b}}

Now start from the catalogue {p, q}, which warrants b, and withdraw q. The demand stays resolved, b is lost, and a survives. Under the exchanged demand the resolving sets are the same, on every catalogue, and it is a that is lost.

{{lean LabelLoss.label_loss LabelLoss.resolving_eq}}

> [!limit] resolving-grounds-forget-response
> The resolving sets of a demand, and therefore its minimal resolving sets on every catalogue, do not determine which response survives a withdrawal.
> The two demands of the example have the same resolving family; after the same withdrawal one keeps a and loses b, the other loses a. A criterion stated in minimal resolving sets answers "is the demand still resolved?" and cannot answer "is the response that was given still warranted?". That needs the grounds of the response.
> grounds: LabelLoss.label_loss LabelLoss.ground_b
> from: szj6ew66 mvt27zp8

> [!open] label-loss-non-relabelling
> The pair of demands here differs by exchanging two labels. An inherited witness separates two demands with the same resolving sets that are not relabellings of one another; it has not been rebuilt in this corpus.
> In the inherited pair, after withdrawing q one demand keeps both responses and the other loses b (`B006.CriticGrounds.flat_keeps_both`), and no injective relabelling relates them. The example above was rebuilt with the grounds of the inherited `B006.Grounds.LabelLoss` and is not tied to it in Lean.
> from: szj6ew66 mvt27zp8 s8eg9qwr

> [!open] resolution-bridge-unbuilt
> The inherited finite bridge between resolution under withdrawal and per-response supports (`B006.CriticGrounds.withdraw_bridge_finite`) is related to `resolution_survives_iff_finite` by reading only.
> from: s8eg9qwr v5fwewt6

### When the two levels coincide {#exact}

An exact question, "what is q?", is the demand in which the response b is acceptable in a situation exactly when q answers b there. Each situation has one acceptable response. If the catalogue determines a, then what is left after a withdrawal resolves the question exactly when it still determines a.

{{lean exact_resolution_iff}}

The reason is `determined_sub_eq`: the only response the remainder can warrant is a. The hypothesis that C determines a includes that C admits a situation, and this matters: a premise set that admits nothing warrants every response. For an exact question over a consistent catalogue, then, keeping some answer and keeping this answer are the same. The gap between the two levels belongs to demands with more than one acceptable response.

## The infinite case {#infinite}

On a finite catalogue every criterion above holds as stated. The infinite case matters for two reasons. The criterion can fail outright, in such a way that grounds say nothing at all. And completeness for the responses and completeness for the demand are independent, so the two forms of the question separate in a second way that no finite example shows.

### A family with no ground {#infinite-no-ground}

The infinite sets of naturals form an upward-closed family. An infinite set stays infinite after losing a point, so the family has no ground, inside any stock.

{{lean infSets not_isGround_infSets grounds_infSets}}

Withdraw nothing from the stock of all naturals. Membership holds, and no ground avoids the empty withdrawal, because there is no ground. So the stock is not complete.

{{lean survives_fails_infinite not_minComplete_infSets}}

> [!limit] criterion-needs-completeness
> Without minimal-ground completeness the survival criterion fails, and in the strongest way: for an upward-closed family, with nothing withdrawn.
> When a family has no grounds every statement read from grounds is vacuous. Every point lies in every ground; every withdrawal, the empty one included, meets every ground. The hitting form would report every membership destroyed.
> grounds: survives_fails_infinite not_minComplete_infSets
> from: sdk4kk7t w7z4evk3

### The same failure in the adopted catalogue {#infinite-adopted}

The adopted release carries an infinite catalogue of this kind. Its premises and situations are the naturals; premise n holds in the situations m ≥ n; the question has a single answer and X is everything, so to exclude is to admit no situation. A premise set excludes exactly when it is unbounded. The whole catalogue excludes, and no set is a support.

{{lean Cascade.Support.Infinite.excludes_iff Cascade.Support.Infinite.catalogue_excludes Cascade.Support.Infinite.no_support}}

Hence this catalogue is not complete for its exclusion, and `exclusion_survives_iff` does not apply to it.

{{lean excluding_infinite_not_minComplete}}

### Every upward-closed family is a demand {#infinite-realization}

Examples of families of sets of naturals become examples of demands by a uniform construction. Given a family U a for each response a, take as situations the pairs (a, T) of a response and a premise set with T not in U a. Premise p holds at (a, T) when p ∈ T. Response a is acceptable at every situation not tagged a.

{{lean rBase rPrem rR}}

If each U a is upward closed, the premise sets warranting a in this demand are exactly U a, and the resolving sets are the union.

{{lean realize_warranting realize_resolving}}

Together with `warranting_eq_excluding` this shows that every upward-closed family is the family of an exclusion, and every indexed collection of them the warranting families of one demand. The general development is therefore no more general than the two theories it serves, and a counterexample among families of sets is a counterexample among demands.

### The two levels are independent {#infinite-independent}

Let `tails n` be the sets of naturals that contain every natural from n on. Each has the ground [n, ∞), which lies inside every member, so the stock of all naturals is complete for each. Their union, the sets containing all sufficiently large naturals, has no ground: remove n from a member containing [n, ∞) and it still contains [n + 1, ∞).

{{lean tails isGround_tails parts_complete_union_not}}

In the other direction take two families, the nonempty sets and the infinite sets. Their union is the nonempty sets, whose grounds are the singletons; one part is the family with no ground.

{{lean nonemptyOrInf union_complete_part_not}}

Realized as demands over the catalogue of all naturals, these give the two separations.

{{lean responses_complete_resolution_not resolution_complete_response_not}}

> [!limit] levels-independent
> On an infinite catalogue, completeness for every response neither implies nor is implied by completeness for the resolving sets.
> In the first demand each response obeys its criterion, and whether the demand is still resolved cannot be read from minimal resolving sets, since there are none. In the second the demand obeys its criterion while one of its responses does not.
> grounds: responses_complete_resolution_not resolution_complete_response_not
> from: v5fwewt6 w7z4evk3

### Completeness without finite witnesses {#infinite-recognizing}

Completeness does not require finite witnesses. The stock of all naturals is complete for `tails n`, by the first part of `parts_complete_union_not`, and every member of `tails n` contains [n, ∞) and so is infinite. A family can therefore be complete on a stock without being compact. What does characterize completeness on an infinite catalogue is not known.

> [!argued] complete-not-compact
> Completeness is strictly weaker than compactness: the family `tails n` is complete on the stock of all naturals and is not compact.
> Completeness is formal. That no member of `tails n` is finite, and hence that the family is not compact, is the elementary argument given in the text and is not formalized.
> grounds: isGround_tails parts_complete_union_not
> from: s8eg9qwr

> [!open] recognizing-completeness
> Which condition on an infinite catalogue, short of finite witnesses, ensures that every excluding subset contains a support?
> Finite witnesses suffice (`minComplete_of_compact`) and are not necessary (`complete-not-compact`). For premise exclusions, finite witnesses are obtained from compactness of the forbidden locus in the topology generated by the premises; which record systems have that property is itself open. No intrinsic condition for completeness is recorded.
> from: cpa2hbm8 ckd32fjw s8eg9qwr

## A worked inquiry: the shower and the stain {#stain}

A buyer asks whether a shower can be ruled out as the source of a ceiling stain. The shower was run briefly with no one standing in it, and the observer reported no fresh moisture below. The model is small enough to list, so every statement can be checked by hand and the adopted executables compute the supports.

### The model {#stain-model}

A situation records how the shower leaks, if it does, and three conditions the observations depend on. The leak is one of: none; immediate; only under load (it needs weight on the base); slow. The conditions are whether the area below was watched throughout, whether moisture there would be visible, and whether the meter is sensitive. All 32 situations are in the background.

{{lean Stain.Leak Stain.Sit Stain.all}}

Four derived quantities carry the detection laws. Fresh moisture appears during the test exactly for an immediate leak. It is seen exactly when it appears, the area was watched and moisture there is visible. The meter reads wet exactly when moisture appears and the meter is sensitive. The area is wet the next day exactly for an immediate or a slow leak.

{{lean Stain.Sit.moist Stain.Sit.seen}}

{{lean Stain.Sit.meterWet Stain.Sit.wetNextDay}}

The catalogue has six premises.

| Premise | Holds in a situation when |
| --- | --- |
| report | no fresh moisture was seen |
| watched | the area was watched throughout |
| visible | moisture in the area would be visible |
| meterDry | the meter did not read wet |
| meterSensitive | the meter responds to any fresh moisture |
| dryNextDay | the area was not wet the next day |

{{lean Stain.Prem Stain.prem Stain.catalogue}}

The question is the leak. `Stain.Ex` l S says that the premises S exclude the explanation l, and `Stain.Sup` l S that S is a support of that exclusion within the catalogue.

{{lean Stain.isLeak Stain.Ex Stain.Sup}}

> [!premise] stain-detection-guaranteed
> The model guarantees detection: the four detection laws are stipulations, not findings about any house.
> A strict exclusion needs them as stated. If a watched, visible area only probably shows fresh moisture, or the meter only probably responds, the premises no longer exclude an immediate leak and nothing here applies as it stands. Whether the laws hold of a given test is a matter for field judgment.
> from: zbfs7jg6

> [!premise] stain-report-kept-apart
> The report "no fresh moisture was seen" is one premise; that the area was watched and that moisture there would be visible are two others.
> The report alone excludes nothing. Keeping the three apart is what allows the observation to stay on record when a condition it depended on is withdrawn.

> [!premise] stain-time-not-modelled
> Time is not modelled. The test, the meter reading and the next-day check are separate premises, not dated events, and the old stain has no date.
> from: zbfs7jg6

> [!premise] stain-explanations-listed
> The four leak behaviours are taken as an exhaustive and exclusive list for this shower; other sources, and several sources at once, are not in the model.
> The model can exclude a way this shower might leak. It cannot attribute the old stain to a source. Excluding one listed behaviour does not depend on the list being exhaustive; any inference from the exclusions to a cause elsewhere, or to the one behaviour left, would.

### The exclusion and its three supports {#stain-supports}

The whole record excludes an immediate leak.

{{lean Stain.immediate_excluded}}

It does so three times over. Nothing was seen, by someone watching a place where moisture would show. The meter read dry, and it responds to any fresh moisture. The area was still dry the next day.

{{lean Stain.support_seen Stain.support_meter Stain.support_nextDay}}

The three supports are pairwise disjoint. Each is obtained from the adopted deletion filter `Cascade.Support.shrink` run on one listing of the catalogue; `Cascade.Support.shrink_isSupport` certifies its output, and `Cascade.Support.excludesB_iff` ties the listed computation to `Cascade.Support.Excludes`. Which support the filter returns depends on the order of the listing, and one run does not show that others exist.

{{lean Cascade.Support.excludesB_iff Cascade.Support.shrink_isSupport}}

> [!argued] stain-exactly-three-supports
> The three sets are all the supports of the exclusion of an immediate leak; the Lean proves that each is a support, not that there are no others.
> An immediate leak violates dryNextDay outright. Among the other five premises, with the leak immediate and the three conditions free, report fails exactly when watched and visible both hold, and meterDry fails exactly when the meter is sensitive. So a set of those five is jointly unsatisfiable exactly when it contains {report, watched, visible} or {meterDry, meterSensitive}. The excluding sets are therefore those containing one of the three sets, and the three are the minimal ones.
> grounds: Stain.support_seen Stain.support_meter Stain.support_nextDay
> from: zbfs7jg6

### Withdrawing a premise {#stain-withdrawals}

**Withdraw visibility.** Suppose it turns out that moisture in the watched area would not have been visible. The exclusion stands, because the meter support avoids the withdrawal.

{{lean Stain.withdraw_visible_survives}}

By `isSupport_sdiff_iff` the supports left are those that avoid the withdrawn premise: the meter and the next-day check remain supports, and seeing nothing does not. That first ground depended on visibility and is gone as a ground, though the report itself is still on record. The conclusion did not depend on it alone: the meter reading suffices, and so does the next-day check. No premise of the record is essential to this exclusion, since by `Cascade.Support.Essential.mem_support` an essential premise would lie in all three disjoint supports.

**Withdraw one premise from each support.** Withdraw visibility, the meter's sensitivity and the next-day check together. Each alone is inessential. Together they leave no support standing, and the exclusion is lost: an immediate leak, watched, not visible, with an insensitive meter, satisfies what remains. The report of seeing nothing is still on record; what was lost is the conclusion, not the observation.

{{lean Stain.withdraw_transversal_dies}}

The withdrawn set meets each of the three supports, as the hitting form `exclusion_dies_iff` requires of any withdrawal that loses the exclusion; the Lean proves the loss directly, from the situation just described. This is the sense in which an inessential premise need not be dispensable: single withdrawals test membership in every support, and a set of premises can meet every support without any one of them doing so.

**What the record never excluded.** A leak that needs weight on the base is compatible with all six premises.

{{lean Stain.loadOnly_not_excluded}}

> [!limit] stain-load-only-open
> The whole record does not exclude a leak that appears only under load, so no withdrawal bears on it; only a further observation could.
> Withdrawal only enlarges what is admitted. Discriminating between no leak and a leak under load needs a new premise, such as a comparable test with weight on the base, and adding premises is outside this treatment.
> grounds: Stain.loadOnly_not_excluded

**Some answer, and this answer.** Let the buyer ask for one explanation that can be crossed off. Crossing off l is acceptable in a situation whose leak is not l, so a premise set warrants "cross off l" exactly when it excludes l.

{{lean Stain.crossOff Stain.crossOff_iff}}

The whole record warrants crossing off an immediate leak and crossing off a slow one. Withdraw the next-day check. The slow leak is no longer excluded; the immediate leak still is, through the meter; the demand stays resolved.

{{lean Stain.withdraw_nextDay}}

The first two parts of `Stain.withdraw_nextDay` say that the next-day check is essential to the exclusion of a slow leak. A buyer who had been told "a slow leak is ruled out" has lost that answer; a buyer who wanted only something ruled out has not.

> [!argued] stain-other-explanations
> By hand: the only support of the exclusion of a slow leak is {dryNextDay}; "no leak" is never excluded; so the minimal resolving sets of the cross-off demand are the three supports of the immediate exclusion, and they do not show that {dryNextDay} alone carried the second response.
> With a slow leak no moisture appears during the test, so report and meterDry hold whatever the conditions; the three conditions can all be taken to hold; and dryNextDay fails. So a premise set excludes a slow leak exactly when it contains dryNextDay. The situation with no leak, watched, visible, with a sensitive meter satisfies all six premises; this also shows the catalogue consistent. After the three-premise withdrawal above no explanation is excluded and the demand is no longer resolved.
> grounds: Stain.withdraw_nextDay Stain.loadOnly_not_excluded
> from: zbfs7jg6

> [!open] stain-variations-not-modelled
> Three variations of the inquiry are not modelled: adding an observation, reinterpreting a reading, and admitting another source.
> Fresh moisture in a comparable loaded test would add premises. A meter that responds only above a threshold would change what meterSensitive means and permit smaller quantities under a dry reading, with the raw reading preserved. Another possible source, or simultaneous sources, would enlarge the answers. Each changes the model and not only the catalogue, so none is a withdrawal in the sense of this account.
> from: zd22mvpb vy4264r4

## Beyond this treatment {#beyond}

This account stops at the survival criterion. The following are deliberately not carried; each names where the mathematics lives.

> [!note] beyond-future-equivalence
> When two catalogues agree after every withdrawal. Finite catalogues are withdrawal-future equivalent exactly when they have the same supports, and the supports are the coarsest description stable under withdrawal.
> Inherited, unchanged: `B005.WithdrawalSurvival.FutureEquiv`, `B005.WithdrawalSurvival.futureEquiv_iff_supports`, `B005.WithdrawalSurvival.supports_coarsest`. Equal futures give equal supports with no finiteness (`B005.WithdrawalSurvival.FutureEquiv.supports`); the converse fails on the adopted infinite catalogue (`B005.WithdrawalSurvival.future_needs_finite`). The general form under minimal-ground completeness is with the meet futures.
> from: yvt587dt sdk4kk7t

> [!note] beyond-antichain-realization
> Every antichain is exactly the support family of some exclusion, and the essential and relevant premises together do not determine the supports.
> Inherited, unchanged: `B005.WithdrawalSurvival.Realize.isSupport_iff`, `B005.WithdrawalSurvival.Realize.hull_forgets`. This account realizes upward-closed families (`realize_warranting`) and does not restate the antichain form.
> from: yvt587dt a27vemxb

> [!note] beyond-meet-futures
> Meet futures of a family of sets, and the dual description by maximal non-members.
> Equal futures give equal minimal members with no hypothesis; the converse holds for upper sets on complete stocks; evidence restriction and premise withdrawal are both instances. The dual form by maximal non-members needs finiteness.
> from: sdk4kk7t z29bmxvs

> [!note] beyond-transversal-duality
> Supports are the minimal hitting sets of the violation family, and the minimal withdrawals that lose an exclusion are the minimal transversals of its supports.
> `dies_iff` gives half of the second statement: the losing withdrawals are the sets meeting every ground. The minimal ones, and the description of supports from the premises each unwanted situation violates, are not carried.
> from: s742ze3c w8fn3cey gm4bc2e2

> [!note] beyond-dependent-records
> Records whose entries depend on one another, or keep multiplicity.
> Here a withdrawal removes a set of premises from a set. In a justification graph, withdrawing an entry removes what depends on it, and the supports of a reading are the minimal members of its labels and nogoods together, provided every consistent excluder contains a minimal one. Entries with equal content raise the question of copies against independent grounds; one withdrawal does not withdraw a premise accepted twice (`RR13.withdraw_duplicate`).
> from: h8p6tkmv n56gptr9 yjwn47ft fa63nbjq vy4264r4

> [!open] referent-support-forms
> Do the support forms of the referent results fail on infinite catalogues, and does completeness of the follow-up's Yes and No ground families restore them?
> For a single exclusion the answer is known: the support form holds on a complete catalogue (`exclusion_survives_iff`) and fails on the adopted infinite one (`excluding_infinite_not_minComplete`). The referent statements themselves, proved for finite catalogues, have not been derived from the criterion, and no infinite witness for them is recorded.
> partial: exclusion_survives_iff excluding_infinite_not_minComplete
> from: kyr78rwj pmhb26r4

> [!note] beyond-referents
> Replies as referents: a follow-up fixed by a reply reads the status of a rigid referent, and withdrawal reaches it only through the follow-up's own supports.
> from: pmhb26r4

> [!note] beyond-obstruction-catalogue
> The obstruction catalogue of a demand: resolution as hitting every obstruction, exactly under completeness, with supports that are minimal grounds that some response is warranted.
> from: e6587cgm mvt27zp8

> [!open] beyond-survival-untested
> Whether future equivalence, the duality and transversal forms, the obstruction catalogue and the dependence forms are recovered from the survival criterion, as the finite withdrawal statements were, is untested.
> from: s8eg9qwr
