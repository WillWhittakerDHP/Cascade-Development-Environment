# Degrees of freedom of a bearer, and the operations of state

**Phase A, B3-A01, downstream of locked N-r2.** This continues [supplied meaning and attribution](../meaning/README.md#continuation-for-claude). Nothing here is adopted. Books I–II are unchanged.

Will's hypothesis ([register](../../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md)): *what a bearer bears is attributed irreducible degrees of freedom.* Existence, identity, organization and state would be kinds of attribution, each with its own structure, and candidacy would let an attribution be in play before its value or referent is settled.

The experiment compares two accounts on N-r2's own reference semantics:

- **Token account (N-r2 as adopted).** A bearer is a token. A `World` supplies existence `ex b`, Boolean attribute values `val a b` and a referent for each description. Organization is a separate supplier `Atoms`, fixed across one admissible family (or varied across a declared family of suppliers in `Reference.Varying`).
- **Profile account.** A bearer is understood through the attributions it carries. Two tokens with the same attribution profile are the same subject.

It then asks the same kind of question of state. Which operations form, qualify and continue a state description? Which laws hold among them? Where does an operation need a kind of attribution that the inherited input does not record?

## Results in brief

1. **Co-reference is exactly what a profile does not determine.** Merge tokens with equal existence, attributes and structural atoms. Every formula of N's reference language keeps its truth value, except those using `refIs` or `coref` (laws excluded from the induction). Co-reference then separates the accounts: two bearers with one profile leave "do descriptions 0 and 1 co-refer?" open under the token account and determined *yes* under the profile quotient. The quotient is therefore not a meaning-preserving reduction. In N-r2, what binds two attributions to one subject beyond their profile is equality of referents.
2. **A re-identification across occasions forces a merge.** Collapse each position with whichever unit occupies it at each occasion. If the occupant changes, the two units are identified. By result 1, any question distinguishing them is then lost. A requirement attached to the position and an observation history attached to the unit cannot both be keyed to one occasion-free token.
3. **The same family can carry three kinds of attribution that later operations separate.** A requirement read normatively restricts nothing. A law of the whole and evidence at one occasion both restrict the present family in the same way. They agree at the next occasion for *every* starting family exactly when the restricting set is invariant under the transitions. Mirroring with independent local transitions gives a witness. With mirroring as a law, "does C equal A next?" is determined *yes*. With the same restriction as present evidence, it is open.
4. **Summarizing the parts commutes with forming the whole at the family level but not per case.** Book II's `order_exact_iff` already gives the exact family-level condition. On the three-channel mirroring case it holds, yet whether a given pair composes with a given value of C does not factor through the count. Factoring through summaries suffices for the family-level law.
5. **Qualification by a whole-level observation creates a joint constraint.** Qualification by local observations commutes with formation. A whole-level count is not rectangular. Every such qualification is formation under an added compatibility, so at one occasion it is indistinguishable from an organizational law (result 3 separates them at the next).

The overall reading, at its scope: N-r2 already makes the bearer token a primitive degree of freedom distinct from its profile, and its reference language can see that degree only through referent equality. What N-r2 lacks for state is not an extra value type. It lacks a record of **which kind** of attribution a constraint or report is, and **what that kind does under succession and re-identification**.

## 1. Profiles, tokens and co-reference

[`Attribution.lean`](Attribution.lean) defines `merge f W`. It maps every referent through `f` and keeps `ex` and `val`. `ProfilePreserving A W f` requires `f` to preserve existence, every attribute value and the four structural atom families.

- `merge_invariant`: for every formula with `RefEqFree φ` (no `refIs`, `coref` or `law`), `fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ`. The proof is an induction over N's actual `fsemA` clauses. `exists_ b` is invariant because merging does not change the existence assignment. `denotes`, `attrIs` and the four structural atoms are invariant because they read only the referent's profile.
- `merge_answer`: hence `answerOfA` is unchanged for questions whose presupposition and body are `RefEqFree`, when the input has no definitional laws.
- `coref_separates` and `count_separates`: in `twin`, both bearers exist and have all attributes false, with no organization. Description 0 is anchored to bearer 0. Description 1 may denote bearer 0 or 1. Before merging, the co-reference holds in one world and fails in the other. After the profile quotient it holds in both. The two descriptions also cease to denote distinct bearers.

**What the invariance does and does not show.** It shows that within N-r2's language, *only* referent equality can tell profile-identical tokens apart. N-r2 also contains bearer constants (`exists_ b`, `refIs t b`). The first is profile-invariant here because merging keeps the existence assignment; `refIs` names a token directly. Thus N-r2 treats token identity as primitive, not as a consequence of attributes. This agrees with the register's caution that the hypothesis "does not identify two bearers merely because their recorded attributes agree." The theorem makes it exact. Excluding laws is a scope limit of this proof, not a claim that laws break invariance. A law whose body is `RefEqFree` should be invariant by the same argument; this has not been proved.

**Inventory of where each kind of attribution lives in N-r2** (read from `Cascade/Reference.lean` and `Cascade/Syntax/Core.lean` on r2):

| Attribution | Carrier | Varies within one admissible family? | Index by source/role/occasion? |
|---|---|---|---|
| existence | `World.ex : Nat → Bool` | yes | no |
| identity | token; `World.ref : Nat → Option Nat` | yes, through reference | no |
| attribute | `World.val : Nat → Nat → Bool` | yes | only by coding into the attribute number |
| organization | `Atoms` (bearer–whole relations) | no; across a supplier family only | no; `reaches b Y ℓ` has no layout or role index |
| report | `Report` (source, desc, attr, claim) + `Policy` | constrains `val` only | source and policy; no occasion; no reports of structural atoms |

Three consequences follow. First, within one situation `(A, W)` a single bearer–whole pair has one reachability value. A drawing and an installation that disagree about the same route cannot both be organization attributions of that pair; the [crossed-layout test](../meaning/README.md#a-structural-disagreement-on-one-bearer) used two suppliers. Recovering both in one situation needs a coding (e.g. distinct target names for drawn and installed ports) whose identification of the two targets is supplied by naming, not by mathematics. Second, an observation of organization (a trace that found the right outlet) cannot be a source-attributed report. It can enter only as a constraint, losing the source attribution that would govern withdrawal or revision. Third, wholes are names in the atom vocabulary, not referents of descriptions. A whole-level attribute would have to be the attribute of some bearer token whose identification with the whole is again supplied by convention.

These are statements about the declarations, checked by reading them. They are not impossibility theorems about all encodings.

## 2. Re-identification

`collapse_forces_merge` takes an occupancy `occ : T → P → U` and any encoding of positions and units into one token sort that collapses each position with its occupant at every occasion. If a position has different occupants at two occasions, the encoding identifies them. With result 1, a question distinguishing the units, such as whether the unit observed open earlier is the unit installed now, is no longer answerable.

N-r2's own remedy is available. Keep position and unit tokens apart and make "the occupant of position p at occasion t" a description whose candidates are units. Reference is the only binary link between subjects that varies within one admissible family, so occupancy uncertainty must be carried by reference. I have not built and checked that encoding on N-r2. It is the natural next test of whether reference suffices for the identity component of state.

## 3. Formation, qualification and succession

[`StateOperations.lean`](StateOperations.lean) works with families of local states of one assembly. Formation is N's `Assembly.join`. Qualification is restriction by an observation outcome. Succession is `post step Γ`, the successors under a transition relation.

| Law | Status | Declaration |
|---|---|---|
| reassociating formation (constraints transferred) | inherited | Book II `Assembly.join_assoc` |
| qualification by local observations commutes with formation | proved | `qualify_join_local` |
| qualification by a whole observation is formation under an added compatibility | proved | `qualify_is_join` |
| … and is not rectangular for a count | witness | `oneActive_not_rect` (N's `Rect`) |
| succession commutes with free formation under product transitions | proved | `post_prod` |
| … but a compatibility need not survive independent transitions | witness | `compatibility_not_preserved` |
| law and present evidence agree next for every start ⇔ invariance | proved | `readings_agree_iff` |
| mirroring is not invariant under free transitions; is under "C follows A" | witness / proved | `mirror_not_invariant`, `mirror_invariant_when_coupled` |
| law ≠ evidence on "C = A next?" | witness | `law_vs_evidence` |
| normative requirement restricts nothing | witness | `requirement_restricts_nothing` |
| summarize-then-form = form-then-summarize (family) | inherited criterion; holds here | Book II `order_exact_iff`; `mirror_family_order_exact`, `order_exact_of_factor` |
| per-case composition factors through the summary | fails here | `mirror_case_not_factor` |

**Which primitives are inherited.** Formation, rectangularity, reassociation and the family-level summarization law are Book II mathematics. Factorization of per-case composition is Book I's `resolves_iff_factor`, as in the [three-channel probe](../meaning/StateComposition.lean). The new structure is succession and its interaction with the others. The decisive point is that the inherited operations act on families at one occasion, where a law, present evidence and (after policy) a requirement can coincide or be indistinguishable. Succession separates them.

**Relation to N-r2's report policies.** At one occasion, Book I already has the three kinds: a requirement document as a source with `record` policy constrains nothing, an observer with `strict` policy constrains, and a law can be a constraint. None carries an occasion or a rule for extending the horizon. If a law and an observation are both coded as the constraint "C = A" at occasion 0, the two inputs are identical. Their correct extensions to occasion 1 differ. Extending the horizon is therefore not a well-defined operation on Book I inputs without supplied kinds. This is the most specific candidate for a misplaced or missing primitive found here: constraints and reports would need a *kind* that determines their behaviour under succession (and under re-identification, by result 2).

## 4. A notion of reduction, and what it decides

Say that an encoding `e` of a richer account into N-r2 **reduces** it at a scope when it

1. preserves and reflects admissibility;
2. gives each question in scope a translation with the same answer case by case (by the [earlier criterion](../meaning/README.md#what-belongs-in-book-i), this is the same as the same field after every restriction);
3. makes each operation in scope commute with `e`;
4. translates a question about one kind of attribution into one that reads only that kind.

On this notion:

- The profile quotient fails (2) on co-reference (result 1).
- An occasion-free single-token encoding of positions and units fails (2) after re-identification (result 2).
- Coding law, evidence and requirement as constraint/report/record satisfies (1)–(2) at one occasion. It fails (3) for succession unless the kind is supplied separately (result 3). Boolean coding of the values is not the obstacle; the missing datum is the kind.
- Reference-based occupancy is untested.

Neither account reconstructs a genuinely further whole-level condition without supply. The [first state return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/12) showed this per fixed family by supervenience. Here, qualification by a whole-level observation can always be re-expressed as formation under a compatibility (`qualify_is_join`), but that compatibility *states the observation's content*. As evidence for an organizational law it is circular in the sense of [STATE.md](../STATE.md). Only a later occasion or an independent law separates the readings.

## Evidence and recheck

- **Foundation.** Fresh session. The r2 archive and native manifest were checked against the lock (372 files). The reviewed runtime was patched as in [R2_SETUP](../R2_SETUP.md), provisioned from the 1.0.0 minimal bundle, built and verified. The build key matches `0100a243…9dea`. `B3Smoke` imports cleanly. The two earlier probes in `meaning/` re-elaborate on this build.
- **Lean.** From the r2 project directory, `lake env lean /absolute/path/to/Attribution.lean` and `…/StateOperations.lean` elaborate with no errors, warnings or `sorry`. All 19 new theorems use only `propext`, `Classical.choice` and `Quot.sound`, a subset, or none.
- **Adverse controls** (scratch copies, not committed): claiming that the merge preserves `coref (.d 0) (.d 1)` on `twin 1` fails with unsolved goals; claiming a nonconforming pair at the next occasion under the law reading fails at its final `rfl`; claiming that the second count-one pair composes with C on fails at `rfl`. A sanity line that both pairs share a count passes.
- **Independent enumeration.** `python3 -I -B COMMISSIONS/B3-A01/degrees/check.py` uses neither Lean nor the Lab. It checks `readings_agree_iff` on every transition relation, law set and starting family over three states (4,096 relation–law pairs), `post_prod` on every pair of transition relations and factor families over two states (4,096 cases), and the family/per-case split for mirroring.
- **Not performed.** No original-record comparison or case-bank draw: no ledger state is restored in this session, and every claim here is about the formal languages, not about what records warrant. The occupancy-by-reference encoding, laws inside `RefEqFree`, Lab relational routes and a Harel fragment are untested.

## Independent challenge

See [CRITIC.md](CRITIC.md).

## The next question

Give constraints and reports a **kind** whose behaviour under succession and re-identification is part of its meaning, and test whether this suffices: on the same organized bearer, does a typed input (requirement / law / present evidence / identification) with occupancy carried by reference reproduce every N-r2 answer at one occasion, separate the readings that `law_vs_evidence` separates, and survive a replacement of the occupant? If it does, the amendment to Book I is a typed constraint and report, not a new account of the bearer. If it does not, the failure should show which degree of freedom needs its own primitive.
