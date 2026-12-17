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

> [!note] verdicts-as-exclusions
> Excluding X is the answer field of the admitted family being disjoint from X, and admitting no situation is the exclusion of every answer.
> Adopted: `Cascade.Support.excludes_iff_field`, `Cascade.Support.excludes_univ_iff`. With `Cascade.Support.determined_iff_excludes` these make "no admissible situation" an exclusion and determination an exclusion together with an admitted situation. The underdetermined verdict is adopted as `Cascade.Answer.Field.Underdetermined`; it has no rendering as exclusions in Lean, since a possible answer is witnessed by a situation and never by premises.
> from: mapg3xf8 y8hqzw3e

> [!note] withdrawal-needs-a-premise-record
> Withdrawal is not an operation on admitted families: two premise records with the same admitted family can differ after the same premise is withdrawn.
> So the catalogue of premise identities, assumed here from the first line, is a datum and not a presentation of the family. Adopted: `Cascade.Supply.no_withdraw_on_families`, with `Cascade.Supply.famOf_perm` (the order of a record does not matter) and `Cascade.Supply.withdraw_field_sup` (withdrawal only enlarges the answer field).
> from: qw4f6j94 zd22mvpb vy4264r4

### Sufficient sets and their grounds {#objects-family}

The survival criterion uses no more of an exclusion than that it is kept when premises are added. So the general development takes any family U of subsets of a type α, read as the sets that suffice for something, and asks only that U be upward closed. A ground of U is a minimal member. The grounds inside a stock C are written `Grounds U C`. Withdrawing Y from C leaves C ∖ Y; Y need not lie inside C.

{{lean IsGround Grounds}}

Two conditions on U are named because the results turn on them. A stock C is minimal-ground complete for U when every member of U inside C contains a ground. U is compact when every member contains a finite member. Neither is assumed anywhere unless stated.

{{lean MinComplete Compact}}

> [!argued] support-by-single-deletions
> For an upward-closed family, a member S is a ground exactly when S ∖ {p} is not a member for each p in S; no finiteness is needed.
> A proper subset T of S misses some p of S, so T ⊆ S ∖ {p}, and upward closure would make S ∖ {p} a member. For supports this is the adopted `Cascade.Support.isSupport_iff_single` with `Cascade.Support.IsSupport.remove_member`, and it is the form in which `Cascade.Support.shrink_isSupport` certifies the output of the deletion filter `Cascade.Support.shrink`. The general form is not stated in this corpus.
> from: bb9ba6qb a27vemxb

### The family of an exclusion {#objects-excluding}

The premise sets that exclude X form an upward-closed family, and its grounds inside a catalogue are exactly the adopted supports. The second statement holds by unfolding the two definitions, so every result about grounds is a result about supports.

{{lean Excluding isUpperSet_excluding grounds_excluding_iff}}

## What survives with no hypothesis {#what-survives}

Two facts about a withdrawal are free.

The first holds for any family, upward closed or not: the grounds inside what is left are the grounds of the original stock that avoid the withdrawal. A withdrawal destroys the grounds it meets and creates none, because being a ground of U does not refer to the stock. More generally, the grounds inside a smaller stock are the grounds that lie inside it.

{{lean grounds_sdiff grounds_sub}}

The second uses upward closure only: a ground that avoids the withdrawal still suffices.

{{lean survives_of_ground}}

So which grounds remain needs no hypothesis, and that a remaining ground keeps membership needs no hypothesis on the stock, only upward closure. What is not free is the converse: if membership survives, must some ground have survived? That is the subject of the next section.

> [!argued] irrelevant-withdrawal
> Withdrawing premises that lie in no support changes no support, with no hypothesis; on a complete catalogue it therefore keeps the exclusion.
> Call a premise of C relevant when it lies in some support within C (`Cascade.Support.Relevant`). If no premise of Y is relevant, every support avoids Y, and by `isSupport_sdiff_iff` C ∖ Y has the supports of C; the inherited `B005.WithdrawalSurvival.withdraw_irrelevant_supports` is this statement. On a complete catalogue that excludes, a support exists, it avoids Y, and `survives_of_ground` keeps the exclusion. The inherited `B005.WithdrawalSurvival.withdraw_irrelevant_excludes` and `B005.WithdrawalSurvival.withdraw_irrelevant_essential` state that the exclusion and every premise's essentiality are kept for finite catalogues only; the complete case is not stated in Lean.
> from: yvt587dt
> grounds: B005.WithdrawalSurvival.withdraw_irrelevant_supports isSupport_sdiff_iff survives_of_ground

## The survival criterion {#criterion}

Let U be upward closed and C minimal-ground complete for U. Then a subset of C suffices exactly when it contains a ground of C.

{{lean mem_iff_ground_sub}}

Applied to T = C ∖ Y this is the criterion, in two forms: membership survives the withdrawal of Y exactly when some ground avoids Y, and is destroyed exactly when Y meets every ground.

{{lean survives_iff dies_iff}}

For a single premise p the hitting form says that removing p alone destroys membership exactly when p lies in every ground.

{{lean single_dies_iff}}

No hypothesis that C itself is a member is needed in `single_dies_iff`: if C is not a member then, by upward closure, neither is C ∖ {p} and C contains no ground, so both sides hold.

Completeness is used in one direction only. That a surviving ground gives membership is `survives_of_ground`. That surviving membership gives a surviving ground is where a member of U inside C must contain a ground.

> [!argued] criterion-needs-upward-closure
> Without upward closure a ground that avoids the withdrawal need not keep membership, so `survives_of_ground` and the criterion both fail.
> On two points let U have the single member {true}. The stock of both points is complete, {true} is a ground and avoids the empty withdrawal, and the stock itself is not a member. The inherited `B005.MeetFutures.upper_needed` uses the same family, for meet futures; the witness is described here and not stated in Lean in this corpus.
> from: sdk4kk7t

> [!note] tests-on-retained-sets
> When upward closure is all that is known of a family, consistent results of passed tests P and failed tests N on retained sets fix the verdict on a set K exactly when K contains a member of P or lies inside a member of N.
> This uses no grounds and no completeness. Inherited `B010.Comparisons.determined_iff`; it belongs with comparison menus, which this account does not carry.
> from: z29bmxvs

### Completeness is exactly the hypothesis {#criterion-exact}

{{lean minComplete_iff_survives}}

For an upward-closed U and a fixed stock C, the criterion holds for every withdrawal if and only if C is complete. The statement below carries only the forward half of the criterion (what survives contains a ground that the withdrawal avoids); the other half is free by `survives_of_ground`. The proof of the new direction withdraws a complement: given a member T ⊆ C, withdraw C ∖ T; what is left is T, and a ground of C that avoids C ∖ T lies inside T. So no weaker condition on the pair (U, C) gives the criterion for all withdrawals, and the remaining question is when completeness holds.

The statement quantifies over all withdrawals from one stock. It does not say that the criterion fails for each withdrawal from an incomplete stock.

### Where completeness comes from {#criterion-sources}

A finite member of any family contains a ground: descend through proper subsets that are still members; in a finite set the descent stops. Hence every finite stock is complete for every family.

{{lean exists_ground_of_finite minComplete_of_finite}}

If U is compact, every member contains a finite member and so a ground; then every stock is complete, finite or not. Completeness also passes to smaller stocks, so the criterion can be applied again to what a withdrawal leaves.

{{lean minComplete_of_compact MinComplete.mono}}

Compactness is sufficient and not necessary; the section on the infinite case gives a family that is complete and not compact.

A third source needs nothing finite. Often the sufficient sets are given by witnesses: a set suffices when it contains everything some witness needs. When no witness's needs properly contain another's, those needs are the grounds, every stock is complete, and the family survives a withdrawal exactly when some witness inside the stock is untouched by it.

{{lean Generated isUpperSet_generated isGround_generated_iff minComplete_generated generated_survives_iff}}

This is completeness itself, written as a presentation of the family, and not a further condition to look for. The grounds of any family are pairwise incomparable, and an upward-closed family is complete on the whole stock exactly when it is generated by them.

{{lean isAntichain_grounds minComplete_univ_iff_generated}}

What the presentation gives is a way to read completeness off how a family is handed over, and the needs do not have to be incomparable for that. A family generated by witnesses is complete on the whole stock exactly when every need contains a minimal need, and then it is complete on every stock. Pairwise incomparable needs are one case; finite needs are another, however many witnesses there are.

{{lean isGround_generated_of_minimal minComplete_generated_of_minimal minComplete_generated_univ_iff minComplete_generated_of_finite}}

`tails n` is handed over this way, by the one set [n, ∞).

{{lean tails_eq_generated}}

So are the sets of pairs that carry a matching, in the subject *Lifts of a relation to selections, and matching*: they are generated by the graphs of the admitted matchings. That subject takes the completeness it needs from here, and its criterion for a necessary pair from the criterion above.

> [!argued] finite-forbidden-locus-compact
> If only finitely many situations of the background answer in X, the family excluding X is compact, so every catalogue, finite or not, is complete for that exclusion.
> An excluding set contains, for each of the finitely many unwanted situations, a premise that fails there, and those premises already exclude; completeness follows by `minComplete_of_compact`. This source of completeness is a condition on the situations and not on the catalogue. Inherited Lean, not in this corpus: `compactIn_of_finite_bad` in `ce22/SupportArchitecture.lean` at `exp:8ad4a06e` (card `a27vemxb`), with the characterizations of essential and relevant premises under the same hypothesis.
> from: a27vemxb
> grounds: minComplete_of_compact

## Keeping a particular answer {#particular-answer}

### An exclusion {#exclusion}

Take U to be the family `Excluding` of an exclusion. Its grounds inside C are the supports, and the criterion reads: withdrawing Y keeps the exclusion exactly when some support of the catalogue avoids Y, and loses it exactly when Y meets every support.

{{lean exclusion_survives_iff exclusion_dies_iff}}

The hypothesis is completeness of the catalogue for this exclusion: every excluding subset of C contains a support. It is exactly what the criterion needs.

{{lean excluding_minComplete_iff}}

Two companions. With no hypothesis, the supports of what is left are the supports of the catalogue that avoid the withdrawal. On a complete catalogue, a subset still excludes exactly when a support of the catalogue lies inside it; read with T as the premises that were on record before others were added, this says that T alone excludes exactly when some support of the enlarged catalogue lies inside T.

{{lean isSupport_sdiff_iff excludes_sub_iff}}

For finite catalogues the criterion holds outright, and it is already in the adopted release in another shape. `Cascade.Support.exists_support` says that a finite excluding subset of a catalogue contains a support, which gives completeness of a finite catalogue. `Cascade.Support.recorded_iff_support`, taken with R = C ∖ Y, gives the criterion once S ⊆ C ∖ Y is rewritten as S ⊆ C with S disjoint from Y; `excludes_sub_iff` is the same statement with finiteness of C replaced by completeness.

{{lean exclusion_survives_iff_finite}}

{{lean Cascade.Support.exists_support Cascade.Support.recorded_iff_support}}

The corpus proves two of the adopted finite statements again from the general development (`Cascade.Support.recorded_iff_support` and `Cascade.Support.essential_iff_forall_support`), and eight inherited restatements. The two adopted statements keep their adopted names and are proved again as unnamed examples stated at the adopted theorems' own types; for each inherited restatement Lean checks that the recovered statement has the same type as the original, up to unfolding definitions. `Cascade.Support.exists_support` and `Cascade.Support.excludes_relevant` are cited and not proved again. The evidence view lists the eight inherited restatements.

> [!open] instance-ties-unbuilt
> Two inherited withdrawal criteria are instances of `exclusion_survives_iff` by reading only, with no Lean tie: the form in which the withdrawn set is everything depending on a withdrawn entry, and the hitting form for readings that extend after windows are withdrawn.
> In the first, the withdrawn set Y is the set of tokens that depend on the withdrawn grounds (`CascadeResearch.Revision.exclusion_survives_iff`). The translation of the second is argued where it is recorded. Neither statement has been proved from the criterion here.
> from: n56gptr9 jnpnxd45 s8eg9qwr

> [!argued] violation-set-form
> With no hypothesis on the catalogue, C ∖ Y fails to exclude X exactly when some situation of the background answering in X violates no premise of C outside Y.
> Write V(m) for the premises of C that fail at m. A subset of C excludes exactly when it meets V(m) for every such situation m, so the supports within C are the minimal subsets of C that do, and C ∖ Y fails to exclude exactly when some V(m) lies inside Y. This form holds on the adopted infinite catalogue, where the support form fails. Inherited Lean, not in this corpus: `B1B90.excludes_iff_hits`, `B1B90.isSupport_iff_minimal_hits`, `B1B90.not_excludes_diff_iff`, and for readings over windows `Research.A007.extends_iff_viol`.
> from: s742ze3c w8fn3cey jnpnxd45 z29bmxvs

> [!argued] minimal-losing-withdrawals
> On a complete catalogue the inclusion-minimal withdrawals that lose an exclusion are the minimal sets meeting every support.
> By `exclusion_dies_iff` the losing withdrawals are the sets that meet every support. If the catalogue does not exclude there is no support and the empty withdrawal is the only minimal one; if the background alone excludes, ∅ is a support and no withdrawal loses the exclusion. On a finite catalogue the supports and the minimal losing withdrawals are each the minimal transversals of the other. None of the minimal-transversal statements is in Lean in this corpus.
> from: gm4bc2e2 yvt587dt z29bmxvs w8fn3cey s742ze3c
> grounds: exclusion_dies_iff

> [!argued] relevant-premises-suffice
> On a complete catalogue that excludes, the premises that lie in some support already exclude; without completeness they need not.
> Completeness gives a support inside the catalogue, each of its premises is relevant (`Cascade.Support.Relevant`), and an exclusion is kept when premises are added. The adopted release has the finite case (`Cascade.Support.excludes_relevant`) and the inherited `relevant_suffice_of_compact` the compact one; the complete case is not stated in Lean. On the adopted infinite catalogue no premise is relevant and the relevant premises do not exclude (`Cascade.Support.Infinite.relevant_fails`).
> from: bb9ba6qb a27vemxb h46a43va
> grounds: Cascade.Support.Infinite.relevant_fails

### An essential premise {#essential}

An essential premise lies in every support, with no hypothesis: a support that avoided p would still be inside C ∖ {p} and would keep the exclusion.

{{lean Cascade.Support.Essential.mem_support}}

The converse is the single-withdrawal case of the criterion. It is proved from completeness, and it cannot hold with no hypothesis on the catalogue (the limit below); it also needs the catalogue to exclude, which is part of the definition of essential.

{{lean essential_iff_forall_support'}}

So on a complete excluding catalogue the essential premises are the premises common to all supports. When two supports are disjoint no premise is essential, and the exclusion can still be lost by withdrawing several premises together: essentiality tests single withdrawals, and `exclusion_dies_iff` is the test for sets. The worked inquiry below has such a case.

> [!limit] essential-needs-completeness
> Without completeness "lies in every support" does not imply "essential".
> In the adopted infinite catalogue no set is a support, so every premise lies in every support vacuously, while removing one premise from the catalogue leaves an unbounded set, which still excludes. The adopted release states this as `Cascade.Support.Infinite.none_essential`. The catalogue is described in the section on the infinite case. This failure is vacuous, since no support exists; `criterion-fails-with-a-ground` describes a stock with a ground whose one point can be withdrawn and membership kept.
> grounds: Cascade.Support.Infinite.none_essential Cascade.Support.Infinite.no_support excluding_infinite_not_minComplete
> from: h46a43va

> [!argued] essential-form-without-completeness
> Completeness is sufficient for "essential exactly when in every ground" and is not necessary for it.
> By hand, not in Lean: on the naturals let U hold the sets containing 0 or 1 together with the infinite sets. The stock of all naturals is not complete, since {2, 3, …} is a member containing no ground; yet removing one point never loses membership, and no point lies in both grounds {0} and {1}, so the single-premise equivalence holds. The criterion section makes the same caveat for the general form. Found by the independent reading of this section.

> [!note] alternatives-and-synergy
> The adopted two-premise witnesses for the two extremes: two singleton supports, so that no premise is essential and either can go, and one two-premise support, so that each premise is essential and neither excludes alone.
> Adopted: `Cascade.Support.Alternatives.alternatives`, `Cascade.Support.Alternatives.member_removal_keeps`, `Cascade.Support.Synergy.synergy`. The worked inquiry shows the first with three disjoint supports and does not use these.
> from: drc2nte8

### A determined answer {#determined}

A set Γ of situations determines the answer a when Γ is not empty and every situation in it answers a. A premise set determines a when the situations it admits do; equivalently, when it admits a situation and excludes every answer other than a.

{{lean Cascade.Answer.Field.Determined Cascade.Support.determined_iff_excludes}}

Withdrawal enlarges the admitted family (`Cascade.Support.fam_anti`), so a consistent stock stays consistent and only the exclusion is at stake. Two consequences follow. First, withdrawal can lose a determined answer and cannot replace it: any answer determined by part of a catalogue that determines a is a itself.

{{lean determined_sub_eq}}

Second, the criterion applies with X the set of answers other than a. If C determines a and is complete for that exclusion, a subset of C still determines a exactly when it contains one of its supports, and what is left after withdrawing Y still determines a exactly when one of those supports avoids Y.

{{lean determined_sub_iff determined_survives_iff}}

The supports here are supports of the exclusion of every other answer, within C. The hypothesis that C determines a supplies the admitted situation; completeness is asked of that one exclusion.

> [!argued] stands-or-reopens
> After any withdrawal from a catalogue that determines a, either a is still determined or some other answer is admitted again; no other answer becomes determined.
> What is left admits a situation, by `Cascade.Support.fam_anti`. If all its situations answer a it determines a; otherwise one of them answers differently, and `determined_sub_eq` rules out a new determined answer. For a single premise, a rival is admitted again exactly when the premise is essential to the exclusion of the other answers. The dichotomy is not stated in this corpus; inherited Lean: `Gen9Coverage.Withdrawal.stands_or_reopens`, with `reopened_iff_essential`, `reopened_set_iff` and `no_reversal_of_withdraw`.
> from: zd22mvpb
> grounds: determined_sub_eq

> [!note] no-situation-excludes-everything
> A premise set that admits no situation excludes every answer and warrants every response, so a support fixes an answer only together with an admitted situation.
> The supports of the exclusion of every answer are the minimal premise sets admitting no situation. This is why `determined_sub_iff` and `exact_resolution_iff` ask that the catalogue determine a, which supplies the situation. Adopted: `Cascade.Support.conflict_excludes_everything`, `Cascade.Support.determined_of_support`, `Cascade.Support.excludes_univ_iff`.
> from: drc2nte8 mapg3xf8 y8hqzw3e

> [!note] added-supply-and-bounds
> A determination reached with added premises need not hold on the record alone, and fewer premises give a larger answer field.
> Adopted: `Cascade.Approximation.added_supply_determines_not_record`, `Cascade.Support.field_anti`, and `Cascade.Approximation.famOf_bounds`, by which fewer premises bound the admitted family from outside and more premises from inside.
> from: s6y8rsht

## Keeping the ability to answer {#any-answer}

### Warranting a response, resolving a demand {#demand}

A demand is given by a relation R, with `R m a` saying that the response a is acceptable in situation m. Several responses may be acceptable in one situation, as when one is asked to name some item with a property and not a specific one. A premise set warrants a when a is acceptable in every situation the set admits. It resolves the demand when it warrants some response.

{{lean Warrants Warranting Resolving}}

Resolving asks for one response that is acceptable throughout the admitted situations. It is stronger than asking that each admitted situation have an acceptable response.

Warranting a fixed response is an exclusion: of the answer "no" to the question "is a acceptable here?". So the grounds of `Warranting` for a inside a catalogue are the supports of that exclusion, and everything in the previous section applies to a single response.

{{lean warrants_iff_excludes warranting_eq_excluding}}

The resolving sets are the union over the responses of the warranting families. A union of upward-closed families is upward closed, so the general development applies to the resolving sets as well. It applies to a different family, with different grounds.

{{lean resolving_eq_iUnion isUpperSet_warranting isUpperSet_resolving}}

> [!note] common-warranted-response
> A family of premise sets has a response warranted by all of them exactly when the union of their admitted families has a uniformly acceptable response.
> Inherited `B006.Critic.common_warrant_iff`; it belongs with the obstruction catalogue, which this account does not carry.
> from: e6587cgm mvt27zp8 ts5h2q63

### Two criteria from one theorem {#two-criteria}

The response a survives a withdrawal exactly when a ground of a avoids it. The demand stays resolved exactly when a minimal resolving set avoids it. Both are `survives_iff`. The hypotheses differ: the first asks the catalogue to be complete for the sets warranting a, the second for the resolving sets. A finite catalogue is complete for both.

{{lean response_survives_iff resolution_survives_iff}}

{{lean resolution_survives_iff_finite}}

> [!open] finite-bridges-unbuilt
> Two inherited finite criteria are tied to their corpus counterparts by reading only: the per-response criterion `B006.CriticGrounds.withdraw_bridge_finite` to `response_survives_iff` with `minComplete_of_finite`, and the resolution criterion `B007.CriticGroundsReview.withdraw_resolves_iff_finite` to `resolution_survives_iff_finite`.
> The first says that, on a finite catalogue, C ∖ Y warrants a exactly when a ground of a avoids Y; it is not a statement about resolution. Neither has a statement check in the corpus build.
> from: s8eg9qwr v5fwewt6 w7z4evk3

> [!argued] labelled-grounds-determine-warranting
> On a catalogue complete for every response, the grounds of each response determine which subsets warrant which responses, and so the answer to every survival question about a response.
> This is `mem_iff_ground_sub` applied to each warranting family: a subset warrants a exactly when it contains a ground of a. Two demands with the same grounds for each response, on a catalogue complete for every response of both, therefore warrant the same responses on every subset. It is the positive counterpart of the limit `resolving-grounds-forget-response`. Inherited Lean, not in this corpus: `B006.Grounds.up_eq_of_minDset`, `B006.Grounds.up_eq_of_minDset_eq`.
> from: szj6ew66 mvt27zp8 w7z4evk3
> grounds: mem_iff_ground_sub

### How the two levels are related {#levels}

A warranted response resolves the demand, and resolution survives a withdrawal exactly when some response does. Both are immediate from the definitions.

{{lean resolving_of_warrants resolution_survives_iff_exists_response}}

Every minimal resolving set is a ground of some response. The converse fails: a ground of one response can properly contain a ground of another, and then it is not a minimal resolving set. The example of label loss below has one.

{{lean ground_resolving_ground_response}}

The statement gives some response of which the set is a ground. It does not say that the set is a ground of every response it warrants; that form is inherited and is recorded below as not yet rebuilt here.

> [!open] ground-of-every-warranted-response
> A minimal resolving set is a ground of every response it warrants; the corpus states this for some response only.
> The inherited `B006.Critic.support_warrant_support` has the form for every warranted response, and the proof of `ground_resolving_ground_response` gives it unchanged, since a proper subset warranting any response would resolve. The stronger statement has not been rebuilt in this corpus.
> from: e6587cgm mvt27zp8
> partial: ground_resolving_ground_response

> [!argued] labelled-recovery
> A catalogue C has labelled recovery when every resolving subset of C contains a ground of some response; then a subset of C resolves exactly when it contains such a ground, and C ∖ Y resolves exactly when a ground of some response avoids Y.
> Completeness for the resolving sets gives it, through `ground_resolving_ground_response`, and so does completeness for every response. It is strictly weaker than their disjunction: add to the responses `tails` n one response warranted by every set that contains some tail; then every resolving set contains a ground [n, ∞), while neither completeness holds (`parts_complete_union_not`). Inherited Lean, not in this corpus: `B006.CriticGrounds.Hstar_of_minComplete`, `B006.CriticGrounds.Hstar_of_each`, `B006.CriticGrounds.Hstar_iff_labelled_recovery`, `B006.CriticGrounds.Uh_Hstar_neither`.
> from: v5fwewt6 mvt27zp8
> grounds: ground_resolving_ground_response parts_complete_union_not isGround_tails

> [!argued] min-resolving-from-response-grounds
> On a catalogue with labelled recovery, in particular one complete for the resolving sets or complete for every response, the minimal resolving sets are exactly the inclusion-minimal members of the union of the responses' grounds.
> One inclusion needs no hypothesis: a minimal resolving set is a ground of some response (`ground_resolving_ground_response`), and no ground of any response lies properly inside it, since that ground would resolve. For the other, let S be inclusion-minimal among the grounds of all responses and suppose a proper subset T resolves; by labelled recovery (`labelled-recovery`) T contains a ground of some response, which lies properly inside S, against the choice of S. Inherited Lean, not in this corpus: `B006.Grounds.Min_D_eq_of_minComplete`, `B006.Grounds.Min_D_eq_of_minComplete_each`, `B006.CriticGrounds.Min_D_eq_of_Hstar`.
> grounds: ground_resolving_ground_response
> from: v5fwewt6 mvt27zp8 ts5h2q63

> [!open] min-resolving-equality-exact-condition
> Which catalogues have their minimal resolving sets equal to the inclusion-minimal grounds of the responses?
> Labelled recovery suffices and is not necessary: for the demand with one response warranted by the infinite sets of naturals both sides are empty (`grounds_infSets`) and labelled recovery fails (inherited `B006.CriticGrounds.Uinf_neither_but_eq`). With no hypothesis the equality can fail (inherited `B006.Grounds.Min_D_eq_needs_hyp`). No condition between has been characterized.
> from: v5fwewt6 mvt27zp8

> [!open] two-levels-in-cases
> Do recorded cases show the two levels apart: a response lost while the demand stays resolved, with the minimal resolving sets the inclusion-minimal grounds of the responses?
> One independent draw found no family in scope (0 agree, 0 disagree, 12 not applicable). The worked inquiry below is constructed and is not a case.
> from: ts5h2q63 mvt27zp8

### Label loss {#label-loss}

A small example has two premises p and q. A situation records whether p holds and whether q holds, and all four situations are in the background. Response a is acceptable where p holds; response b is acceptable where both hold. A second demand, R′, exchanges the two labels.

{{lean LabelLoss.prem LabelLoss.R LabelLoss.R'}}

A premise set warrants a exactly when it contains p, warrants b exactly when it contains both premises, and resolves the demand exactly when it contains p.

{{lean LabelLoss.warrants_a LabelLoss.warrants_b LabelLoss.resolving_iff}}

So the only minimal resolving set is {p}. The set {p, q} is a ground of b and is not a minimal resolving set.

{{lean LabelLoss.ground_b}}

Now start from the catalogue {p, q}, which warrants b, and withdraw q. The demand stays resolved, b is lost, and a survives. Under the exchanged demand the resolving sets are the same, on every catalogue, and it is a, warranted before the withdrawal (`LabelLoss.warrants'_a`), that is not warranted after it.

{{lean LabelLoss.label_loss LabelLoss.resolving_eq}}

The withdrawal does not even move the minimal resolving sets: they are the same before and after, while the response b is lost.

{{lean LabelLoss.grounds_resolving_withdraw_q}}

> [!limit] resolving-grounds-forget-response
> The resolving sets of a demand, and therefore its minimal resolving sets on every catalogue, do not determine which response survives a withdrawal.
> The two demands of the example have the same resolving family; after the same withdrawal one keeps a and loses b, and under the other a is no longer warranted. A criterion stated in minimal resolving sets answers "is the demand still resolved?" and cannot answer "is the response that was given still warranted?". That needs the grounds of the response.
> grounds: LabelLoss.label_loss LabelLoss.ground_b
> from: szj6ew66 mvt27zp8

> [!open] label-loss-non-relabelling
> The pair of demands here differs by exchanging two labels. An inherited witness separates two demands with the same resolving sets that are not relabellings of one another; it has not been rebuilt in this corpus.
> In the inherited pair, after withdrawing q one demand keeps both responses and the other loses b (`B006.CriticGrounds.flat_keeps_both`), and no injective relabelling relates them (`B007.CriticGroundsReview.flat_not_relabelling`). The example above was rebuilt with the grounds of the inherited `B006.Grounds.LabelLoss` and is not tied to it in Lean.
> from: szj6ew66 mvt27zp8 s8eg9qwr

> [!argued] same-issue-same-resolving-sets
> Two demands that agree on which sets of situations have a uniformly acceptable response have the same resolving sets on every catalogue.
> A premise set resolves exactly when the situations it admits have a response acceptable in all of them, so agreement on the admitted families is all that is used, and that much is equivalent to the conclusion. The corpus proves the equality for the label-loss pair only (`LabelLoss.resolving_eq`); the general statement is inherited as `B006.Grounds.D_eq_of_sameIssue`.
> The cited statement is the one instance in this corpus, not a ground of the general claim, which follows from the definition of `Resolving`.
> from: szj6ew66 mvt27zp8
> grounds: LabelLoss.resolving_eq

> [!argued] label-loss-minimal-resolving-value
> The only minimal resolving set of the label-loss demand is {p}, on the catalogue {p, q} and on what is left after withdrawing q.
> By `LabelLoss.resolving_iff` a set resolves exactly when it contains p. The corpus proves that the two families of minimal resolving sets are equal (`LabelLoss.grounds_resolving_withdraw_q`) and does not state their value; the inherited `B006.Grounds.LabelLoss.min_D` and `B006.Grounds.LabelLoss.label_loss` do.
> from: szj6ew66
> grounds: LabelLoss.resolving_iff LabelLoss.grounds_resolving_withdraw_q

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
> When a family has no grounds every statement read from grounds is vacuous. Every point lies in every ground; every withdrawal, the empty one included, meets every ground. The hitting form would report every membership destroyed. A failure that is not vacuous is described in `criterion-fails-with-a-ground`. The inherited sources show the failure on a stock with no ground four more times, with witnesses this account does not need: windows over the naturals (`Research.A007.Critic.minimal_form_needs_finite`), the proper subsets of the naturals (`Research.A008.Obstruct.NatWitness`, whose Lean has not passed a check), and the realized demands of the infinite sets (`B006.Grounds.recovery_fails_infinite`, `B007.CriticGroundsReview.withdraw_resolves_fails_infinite`).
> grounds: survives_fails_infinite not_minComplete_infSets
> from: sdk4kk7t w7z4evk3 jnpnxd45 yjwn47ft v5fwewt6

> [!argued] criterion-fails-with-a-ground
> The criterion can fail on a stock that has a ground: a point can lie in every ground and its withdrawal still keep membership.
> Let U be the sets of naturals that contain 0 or are infinite. The stock of all naturals has exactly one ground, {0}; withdrawing 0 leaves an infinite set, which is a member, though the withdrawal meets every ground. The failure is not vacuous here, as it is for a family with no ground. Inherited Lean, in `Research/B005/CriticHullInfinite.lean` at `exp:1b87ece9`: `B005.CriticHull.supportFam_eq` and `B005.CriticHull.hullDecides_needs_finite`; the witness is described here and not stated in Lean in this corpus.
> from: sdk4kk7t z29bmxvs

### The same failure in the adopted catalogue {#infinite-adopted}

The adopted release carries an infinite catalogue of this kind. Its premises and situations are the naturals; premise n holds in the situations m ≥ n; the question has a single answer and X is everything, so to exclude is to admit no situation. A premise set excludes exactly when it is unbounded. The whole catalogue excludes, and no set is a support.

{{lean Cascade.Support.Infinite.excludes_iff Cascade.Support.Infinite.catalogue_excludes Cascade.Support.Infinite.no_support}}

Hence this catalogue is not complete for its exclusion, and `exclusion_survives_iff` does not apply to it.

{{lean excluding_infinite_not_minComplete}}

> [!argued] irrelevant-withdrawal-needs-completeness
> Without completeness, withdrawing premises that lie in no support can lose the exclusion: in the adopted infinite catalogue no premise lies in a support, and withdrawing all of them leaves the empty set, which does not exclude.
> Both facts are immediate from `Cascade.Support.Infinite.no_support` and `Cascade.Support.Infinite.excludes_iff`. Inherited Lean: `B005.Critic2Withdrawal.irrelevant_withdraw_needs_finite`; the witness is described here and not stated in Lean in this corpus.
> from: yvt587dt
> grounds: Cascade.Support.Infinite.no_support Cascade.Support.Infinite.excludes_iff

### Every upward-closed family is a demand {#infinite-realization}

Examples of families of sets of naturals become examples of demands by a uniform construction. Given a family U a for each response a, take as situations the pairs (a, T) of a response and a premise set with T not in U a. Premise p holds at (a, T) when p ∈ T. Response a is acceptable at every situation not tagged a.

{{lean rBase rPrem rR}}

If each U a is upward closed, the premise sets warranting a in this demand are exactly U a, and the resolving sets are the union.

{{lean realize_warranting realize_resolving}}

Composed with `warranting_eq_excluding`, taking a single response, this gives that every upward-closed family is the family of an exclusion, and every indexed collection of upward-closed families the warranting families of one demand. The composition is immediate and is not stated as a theorem of its own. For upward-closed families the general development is therefore no more general than the two theories it serves, and a counterexample among upward-closed families of sets is a counterexample among demands. Families that are not upward closed, which the general development also covers, are not realized this way.

> [!argued] labelled-grounds-need-response-completeness
> Without completeness for every response, the grounds of the responses do not determine what is warranted: two demands can have the same grounds for each response and warrant different responses on the same catalogue.
> Take one response over the catalogue of all naturals, warranted in the first demand by the infinite sets (`realize_warranting` with `infSets`) and in the second by no set. Neither has a ground (`grounds_infSets`), the second is complete, and the whole catalogue warrants the response only in the first. Inherited Lean: `B007.CriticGroundsReview.minDset_eq_needs_minComplete`; the witness is described here and not stated in Lean in this corpus.
> from: szj6ew66 mvt27zp8 w7z4evk3
> grounds: grounds_infSets realize_warranting

### The two levels are independent {#infinite-independent}

Let `tails n` be the sets of naturals that contain every natural from n on. Each has the ground [n, ∞), which lies inside every member, so the stock of all naturals is complete for each. Their union, the sets containing all sufficiently large naturals, has no ground: remove n from a member containing [n, ∞) and it still contains [n + 1, ∞). The statements below assert only that the stock is complete for each part and not for the union; that the union has no ground at all is the argument just given, which sits in the proof and is not a statement of the corpus.

{{lean tails isGround_tails parts_complete_union_not}}

In the other direction take two families, the nonempty sets and the infinite sets. Their union is the nonempty sets, whose grounds are the singletons (used in the proof, not stated separately); one part is the family with no ground.

{{lean nonemptyOrInf union_complete_part_not}}

Realized as demands over the catalogue of all naturals, these give the two separations.

{{lean responses_complete_resolution_not resolution_complete_response_not}}

> [!limit] levels-independent
> On an infinite catalogue, completeness for every response neither implies nor is implied by completeness for the resolving sets.
> In the first demand each response obeys its criterion, and whether the demand is still resolved cannot be read from minimal resolving sets: the witness shows the resolving sets are not complete, and by the argument above there are in fact none. In the second the demand obeys its criterion while one of its responses does not.
> grounds: responses_complete_resolution_not resolution_complete_response_not
> from: v5fwewt6 w7z4evk3

### Completeness without finite witnesses {#infinite-recognizing}

Completeness does not require finite witnesses. The stock of all naturals is complete for `tails n`, by the first part of `parts_complete_union_not`, and every member of `tails n` contains [n, ∞) and so is infinite (`infinite_of_mem_tails`). A family can therefore be complete on a stock without being compact.

{{lean not_compact_tails}}
 Completeness is characterized by the criterion itself (`minComplete_iff_survives`); no intrinsic condition on the situations and premises that characterizes it on an infinite catalogue is known.

> [!open] recognizing-completeness
> Which condition on the situations and premises, short of finite witnesses, ensures that every excluding subset of an infinite catalogue contains a support?
> Finite witnesses are a condition on the family, whatever the catalogue; they suffice (`minComplete_of_compact`) and are not necessary (`not_compact_tails`, which is about a family of sets and bears on exclusions through `realize_warranting`). A family handed over as the upward closure of pairwise incomparable sets is complete on every stock (`minComplete_generated`), but that is completeness restated (`minComplete_univ_iff_generated`). A family handed over by witnesses is complete exactly when every need contains a minimal need (`minComplete_generated_univ_iff`); that reads completeness off a presentation, as for the matching subject's family, and is still a condition on the family of sufficient sets. When an exclusion by premises has finite witnesses is argued, not proved, in `finite-witnesses-are-compactness`; which record systems have a compact forbidden locus is itself open. No intrinsic condition on situations and premises is recorded.
> from: cpa2hbm8 ckd32fjw s8eg9qwr

> [!argued] finite-witnesses-are-compactness
> For exclusions by premises, every excluding set has a finite excluding subset exactly when the unwanted situations are compact in the topology generated by the sets where a premise fails.
> A premise set excludes exactly when the sets where its premises fail cover the unwanted situations, so the statement is Alexander's subbasis theorem, which uses choice. A sufficient form: the unwanted situations are compact in some topology in which every premise's truth set is relatively closed. Neither is in Lean anywhere; the equivalence is the Lean target named for this question, and the written proof of the sufficient form is held outside the research server.
> from: cpa2hbm8 ckd32fjw a27vemxb

> [!open] scott-information-systems
> Do premises with their consistency and entailment form a Scott information system, and do finite-witness results transfer through that presentation?
> from: cpa2hbm8 ckd32fjw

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
> A strict exclusion needs them as stated. If a watched, visible area only probably shows fresh moisture, or the meter only probably responds, the support that used that law no longer excludes an immediate leak; the record loses the exclusion only if every one of its three supports is weakened in this way. This is read off the disjunctive form `Stain.excludes_immediate_iff`; no weakened model is in Lean. Whether the laws hold of a given test is a matter for field judgment.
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

There are no others. A set of premises excludes an immediate leak exactly when it contains one of the three, so a support, being minimal, is one of the three.

{{lean Stain.excludes_immediate_iff Stain.supports_immediate_iff}}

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

The first two parts of `Stain.withdraw_nextDay` say that the next-day check is essential to the exclusion of a slow leak. It is in fact the whole of that exclusion: a set of premises excludes a slow leak exactly when it contains the next-day check, which is therefore its only support.

{{lean Stain.excludes_slow_iff Stain.supports_slow_iff}}
 A buyer who had been told "a slow leak is ruled out" has lost that answer; a buyer who wanted only something ruled out has not.

> [!argued] stain-other-explanations
> By hand: "no leak" is never excluded, nor is a load-only leak, and the slow leak's only support is {dryNextDay}, itself one of the three supports of the immediate exclusion. So the minimal resolving sets of the cross-off demand are those three supports, and they do not show that {dryNextDay} alone carried the second response. After the three-premise withdrawal above no explanation is excluded and the demand is no longer resolved.
> The situation with no leak, watched, visible, with a sensitive meter satisfies all six premises, which also shows the catalogue consistent. Neither statement is in Lean.
> grounds: Stain.excludes_immediate_iff Stain.excludes_slow_iff Stain.crossOff_iff Stain.withdraw_transversal_dies Stain.loadOnly_not_excluded
> from: zbfs7jg6
> partial: Stain.supports_slow_iff

> [!open] stain-variations-not-modelled
> Three variations of the inquiry are not modelled: adding an observation, reinterpreting a reading, and admitting another source.
> Fresh moisture in a comparable loaded test would add premises. A meter that responds only above a threshold would change what meterSensitive means and permit smaller quantities under a dry reading, with the raw reading preserved. Another possible source, or simultaneous sources, would enlarge the answers. Each changes the model and not only the catalogue, so none is a withdrawal in the sense of this account.
> from: zd22mvpb vy4264r4

## Beyond this treatment {#beyond}

This account stops at the survival criterion. What follows is not carried, or is carried only as an argument or a question; each item names where the mathematics lives.

> [!note] beyond-future-equivalence
> When two catalogues agree after every withdrawal. Finite catalogues are withdrawal-future equivalent exactly when they have the same supports. Any description of the subcatalogues of a finite catalogue that is stable under withdrawal and decides the exclusion determines the supports; that is the sense in which the supports are the coarsest such description, and the inherited theorem proves this half only.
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
> Supports as the minimal hitting sets of the violation family, and the minimal losing withdrawals as the minimal transversals of the supports, are argued in this account; their Lean stays in the inherited sources.
> The statements are `violation-set-form` and `minimal-losing-withdrawals`, and `dies_iff` proves the half of the second that does not mention minimality. Not carried: the inherited Lean for the violation family with its edge cases (`B1B90.isSupport_iff_minimal_hits`, `B1B90.no_support_of_empty_viol`), the corollaries for the constraint set of a listed explanation, and the finite blocker duality as a theorem.
> from: s742ze3c w8fn3cey gm4bc2e2

> [!note] beyond-dependent-records
> Records whose entries depend on one another, or keep multiplicity.
> Here a withdrawal removes a set of premises from a set. In a justification graph, withdrawing an entry removes what depends on it, and no function of the background, the contents, the active set, the admitted family and the target computes the family after the withdrawal: the dependence relation must be retained, and the exact retained record is the withdrawal profile, whereas admission is computed from the family (inherited `CascadeResearch.Revision.Copy.dependence_is_retained`, `CascadeResearch.Revision.Copy.discriminator`, `CascadeResearch.Revision.Inquiry.fam_admit`). Entries with equal content raise the question of copies against independent grounds; one withdrawal does not withdraw a premise accepted twice (`RR13.withdraw_duplicate`). What a withdrawal is aimed at is the open item `target-of-a-withdrawal`.
> from: h8p6tkmv n56gptr9 vy4264r4

> [!open] referent-support-forms
> Do the support forms of the referent results fail on infinite catalogues, and does completeness of the follow-up's Yes and No ground families restore them?
> For a single exclusion the answer is known: the support form holds on a complete catalogue (`exclusion_survives_iff`) and fails on the adopted infinite one, which excludes and has no support (`Cascade.Support.Infinite.catalogue_excludes`, `Cascade.Support.Infinite.no_support`; the catalogue is not complete, `excluding_infinite_not_minComplete`). The referent statements themselves, proved for finite catalogues, have not been derived from the criterion, and no infinite witness for them is recorded.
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

> [!argued] labels-and-nogoods
> When every consistent excluding set contains a minimal one, and so on a complete catalogue, the supports of an exclusion are the inclusion-minimal members of its labels (minimal consistent excluding sets) and its nogoods (minimal sets admitting no situation) taken together.
> With no hypothesis a support is a label or a nogood, and every label is a support. A nogood with no label inside it is a support under the hypothesis: a proper subset of it is consistent, so if it excluded it would contain a label. Completeness for the exclusion implies the hypothesis, a support inside a consistent set being a label. Over the naturals the inherited witness has an excluded reading with no support, no label and one nogood, so the equality fails without the hypothesis. The inherited Lean (`Research.A008.Obstruct.supports_eq_minimal`, `Research.A008.Obstruct.NatWitness.supports_ne_minimal`) has not passed a check, and nothing of it is stated in this corpus.
> from: fa63nbjq yjwn47ft

> [!open] target-of-a-withdrawal
> What does a withdrawal withdraw: an entry, a source or a premise; and how do copies and dependent entries follow it?
> Also open: what reinstating a withdrawn item restores, and what stays justified through a withdrawal and a return. A summary from contents to their supporting sources suffices for withdrawing a whole source; nothing is shown for arbitrary revision. In this account a withdrawal is a set of premises removed from a catalogue, which settles the question by assumption.
> from: vy4264r4 h8p6tkmv n56gptr9

> [!open] reach-of-an-invalidation
> Which earlier communications expressed a conclusion that a later withdrawal has undone, and at what grain: the premise or the report?
> Also open: what a reopened rival answer asks next, and what standing "was warranted while it stood" has. A proposed first step takes a communication to be a view of the account at a moment, so that "depends on g" reads "g lies in every support of what the view asserted", which on a complete catalogue that excludes is essentiality (`essential_iff_forall_support'`).
> from: zd22mvpb
