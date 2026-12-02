# Degrees of freedom of a bearer, and the operations of state

**Phase A, B3-A01, downstream of locked N-r2.** This continues [supplied meaning and attribution](../meaning/README.md#continuation-for-claude). Nothing here is adopted. Books I–II are unchanged. Revised after an [independent critique](CRITIC.md).

Will's hypothesis ([register](../../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md)): *what a bearer bears is attributed irreducible degrees of freedom.* Existence, identity, organization and state would be kinds of attribution, each with its own structure, and candidacy would let an attribution be in play before its value or referent is settled.

The experiment compares two accounts on N-r2's own reference semantics:

- **Token account (N-r2 as adopted).** A bearer is a token. A `World` supplies existence `ex b`, Boolean attribute values `val a b` and a referent for each description. Organization is a supplier `Atoms`: fixed for an `AdmissibleA` family, or varying with the world in the pairs `(A, W)` of `Reference.Varying`.
- **Profile account.** A bearer is understood through the attributions it carries. Two tokens with the same attribution profile are the same subject.

It then asks the same of state. Which operations form, qualify and continue a state description? Which laws hold among them? What must be supplied for an operation to be defined?

## Results in brief

1. **Co-reference is exactly what a profile does not determine.** Merge tokens with equal existence, attributes and structural atoms. Every formula of N's reference language without `refIs`, `coref` or a law keeps its truth value. On an actual input, two admitted bearers with one profile leave "do descriptions 0 and 1 co-refer?" underdetermined. Under the profile quotient it is *yes* in every case. The quotient is therefore not a meaning-preserving reduction. In N-r2, what binds two attributions to one subject beyond their profile is equality of referents.
2. **A re-identification across occasions forces a merge.** Collapse each position with whichever unit occupies it at each occasion. If the occupant changes, the two units are identified, and by result 1 a question distinguishing them is lost. The step is one line; its weight comes from result 1.
3. **N-r2 has no succession structure, and a present constraint underdetermines its own continuation.** A law of the whole and evidence at one occasion restrict the present family identically. They agree at the next occasion for every starting family exactly when the restriction is invariant under the transitions. A law is precisely present evidence under transitions restricted to the law. What separates the readings is therefore supplied dynamics. A *kind* attached to the constraint is one way to supply it, not the only one.
4. **Qualification by a whole-level observation creates a joint constraint.** Qualification by local observations commutes with formation. A whole-level count is not rectangular. Every qualification is formation under an added compatibility that states the observation's content.
5. **Per-case composition can fail to factor through a summary where the family-level law holds.** On the three-channel mirroring case, Book II's family-level order condition holds (automatically, since the local families are full). Whether a given pair composes with a given value of C does not factor through the count.
6. **Organization reports are missing.** A `Report` constrains only `val`. Organization can be open and constrained jointly with attributes inside a supplier-family inquiry (the critic's probe). But an observation of organization cannot carry a source and policy, so it cannot be withdrawn or revised by source as an attribute report can.

The reading at this scope: N-r2 already treats the bearer token as a primitive degree of freedom, visible in its language only through referent equality. That is evidence *for* Will's irreducibility claim at the identity component and against the profile account. For state, what N-r2 lacks is not a further value type. It lacks **succession** (transitions and occasions) and **source-attributed reports of organization**.

## 1. Profiles, tokens and co-reference

[`Attribution.lean`](Attribution.lean) defines `merge f W`. It maps every referent through `f` and keeps `ex` and `val`. `ProfilePreserving A W f` requires `f` to preserve existence, every attribute value and the four structural atom families.

- `merge_invariant`: for every formula with `RefEqFree φ` (no `refIs`, `coref` or `law`), `fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ`. The proof is an induction over N's actual `fsemA` clauses.
- `merge_answer`: hence `answerOfA` is unchanged for such questions when the input has no definitional laws.
- `twin_admitted`, `coref_open`: in `twin`, both bearers exist, all attributes are false and there is no organization. Description 0 is anchored to bearer 0 and description 1 has candidates 0 and 1. Both worlds are admitted, and the co-reference question has both answers.
- `coref_separates`, `count_separates`: after the profile quotient the co-reference holds in both worlds and the descriptions no longer denote distinct bearers.

**Scope.** `RefEqFree` is a sufficient boundary, not a characterization. `exists_ b` is invariant only because `merge` keeps the existence assignment and `ProfilePreserving.ex` forces the merged tokens to agree on it; it is not a quotient of existence. `refIs` names a token directly, so N-r2 has bearer constants. The co-reference separation is close to definitional once tokens are identified. The substantive part is that nothing else in the language detects the identification. Laws are outside the induction. A law whose body is `RefEqFree` should be invariant by the same argument, but this is unproved.

**Where each kind of attribution lives in N-r2** (read from `Cascade/Reference.lean`, `Cascade/Reference/Varying.lean` and `Cascade/Syntax/Core.lean` on r2):

| Attribution | Carrier | Varies across admitted cases? | Source-attributed report? |
|---|---|---|---|
| existence | `World.ex : Nat → Bool` | yes | no |
| identity | token; `World.ref : Nat → Option Nat` | yes, through reference | no |
| attribute | `World.val : Nat → Nat → Bool` | yes | yes (`Report` + `Policy`) |
| organization | `Atoms` (bearer–whole relations) | fixed in `AdmissibleA`; varies with `W` over pairs `(A, W)` in `Reference.Varying`, where constraints can couple it to attributes | no |

Neither attributes nor atoms carry a source, role or occasion index except by coding into the attribute number or the whole's name. Coding is equally available, and equally conventional, for both. Wholes are names in the atom vocabulary, not referents of descriptions (in Book II, blobs are `Fin n` with bearers attached through `μ`). A whole-level attribute would have to be the attribute of a bearer token whose identification with the whole is supplied by convention. These are statements about the declarations, checked by reading them and, for the varying row, by the critic's compiled probe. They are not impossibility theorems about encodings.

## 2. Re-identification

`collapse_forces_merge` takes an occupancy `occ : T → P → U` and any encoding of positions and units into one token sort that collapses each position with its occupant at every occasion. If a position has different occupants at two occasions, the encoding identifies them.

N-r2's own remedy is available. Keep position and unit tokens apart and make "the occupant of position p at occasion t" a description whose candidates are units. Reference is the only binary link between subjects that varies with the world, so occupancy uncertainty can be carried by reference. I have not built and checked that encoding.

## 3. Formation, qualification and succession

[`StateOperations.lean`](StateOperations.lean) works with families of local states of one assembly. Formation is N's `Assembly.join`. Qualification is restriction by an observation outcome. Succession is `post step Γ`, the successors under a transition relation. Succession is new; Books I–II supply no transitions.

| Law | Status | Declaration |
|---|---|---|
| reassociating formation (constraints transferred) | inherited | Book II `Assembly.join_assoc` |
| qualification by local observations commutes with formation | proved | `qualify_join_local` |
| qualification by a whole observation is formation under an added compatibility | proved (one-line) | `qualify_is_join` |
| … and is not rectangular for a count | witness | `oneActive_not_rect` (N's `Rect`) |
| succession commutes with free formation under product transitions | proved | `post_prod` |
| … but a compatibility need not survive independent transitions | witness | `compatibility_not_preserved` |
| law and present evidence agree next for every start ⇔ invariance | proved (by unfolding) | `readings_agree_iff` |
| a law is present evidence under transitions restricted to it | proved | `law_is_evidence_under_restricted_step` |
| on "C = A next?", free transitions: law *yes* (nonempty), evidence open | witness | `law_vs_evidence`, `law_nonempty` |
| mirroring is not invariant under free transitions; is under "C follows A" | witness / proved | `mirror_not_invariant`, `mirror_invariant_when_coupled` |
| a requirement read normatively excludes nothing (stipulation) | definitional | `requirement_restricts_nothing` |
| summarize-then-form = form-then-summarize (family) | inherited criterion; automatic here | Book II `order_exact_iff`; `mirror_family_order_exact`, `order_exact_of_factor` |
| per-case composition factors through the summary | fails here | `mirror_case_not_factor` |

**What is earned.** The witnesses `oneActive_not_rect`, `compatibility_not_preserved`, `mirror_case_not_factor` and the product interchange `post_prod` are non-vacuous. `readings_agree_iff` is true by unfolding its definitions. With `law_is_evidence_under_restricted_step`, it says one thing exactly. A constraint known at one occasion does not determine the next family. The transitions do, and a law is a constraint on the transitions. Comparing a law with evidence is comparing two dynamics, `free` with `free ∩ mirrors`.

**Relation to N-r2's report policies.** At one occasion Book I distinguishes a requirement source with `record` policy (constrains nothing), an observer with `strict` policy (constrains) and a constraint. None has an occasion, and Book I has no transitions. "Extending the horizon" is undefined on Book I inputs with or without kinds. Once transitions are supplied, a law can be folded into them. A typed constraint is thus a convenience for supplying dynamics, not a demonstrated missing primitive.

## 4. Reduction, and what it decides

For an encoding `e` from one account to another, say that `e` **preserves** a scope when it:

1. preserves and reflects admissibility; and
2. gives each question in scope a translation with the same answer case by case.

By the [earlier criterion](../meaning/README.md#what-belongs-in-book-i), condition 2 is the same as having the same field after every restriction. When an operation is in scope, `e` must also commute with it.

- **N-r2 → profile quotient.** This fails condition 2 on co-reference, on an admitted input (result 1). This is a proved verdict.
- **An occasion-free single token for position and unit.** Given result 1, this fails condition 2 once the occupant changes (result 2).
- **Present-family codings of law and evidence.** These agree on every question at one occasion: they are the same family. Neither commutes with succession until transitions are supplied (result 3).
- **Still open.** I have proved no positive reduction. Two candidates are reference-based occupancy, and a typed input with transitions into N-r2 plus a succession operator.

The earlier draft had a further clause asking that a question about one kind read only that kind. It was never made precise, so it is withdrawn.

Neither account reconstructs a genuinely further whole-level condition without supply. The [first state return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/12) showed this per fixed family through supervenience. Here, `qualify_is_join` re-expresses a whole-level qualification as formation under a compatibility. That compatibility states the observation's content, so as evidence for an organizational law it is circular in the sense of [STATE.md](../STATE.md).

## Evidence and recheck

- **Foundation.** This was a fresh session. The r2 archive and its native manifest were checked against the lock (372 files). The reviewed runtime was patched as in [R2_SETUP](../R2_SETUP.md), provisioned from the 1.0.0 minimal bundle, built and verified. The build key matches `0100a243…9dea`, and `B3Smoke` imports cleanly. The earlier `meaning/` probes re-elaborate on this build.
- **Lean.** From the r2 project directory, `lake env lean /absolute/path/to/F.lean` was run for `Attribution.lean`, `StateOperations.lean` and the critic's `CriticProbe.lean`. All three elaborate with no errors or `sorry`. The candidate files also produce no warnings; the probe produces one linter warning. All 23 theorems in the two candidate files use only `propext`, `Classical.choice` and `Quot.sound`, a subset of them, or none.
- **Adverse controls.** These ran in scratch copies and are not committed. Each was rechecked after the repair.
  - Claiming that the merge preserves `coref (.d 0) (.d 1)` on `twin 1` fails with unsolved goals.
  - Claiming a nonconforming pair at the next occasion under the law reading fails at its final `rfl`.
  - Claiming that the second count-one pair composes with C on fails at `rfl`.
  - A sanity line, that both pairs share a count, passes.
- **Independent enumeration.** `python3 -I -B COMMISSIONS/B3-A01/degrees/check.py` uses neither Lean nor the Lab. It checks:
  - `readings_agree_iff` on every transition relation, law set and starting family over three states (4,096 relation–law pairs);
  - `post_prod` on every pair of transition relations and factor families over two states (4,096 cases);
  - the family/per-case split for mirroring.

  The critic reproduced these counts.
- **Not performed.**
  - There was no original-record comparison or case-bank draw. No ledger state is restored in this session, and every claim is about the formal languages, not about what records warrant.
  - The occupancy-by-reference encoding is untested.
  - Laws inside `RefEqFree` are untested.
  - Lab relational routes and a Harel fragment are not used or tested.

## The next question

Book III needs succession, and the decision is where it lives. On the same organized bearer, take N-r2 with an explicit transition relation over admitted cases and occupancy carried by reference. Two rivals are worth comparing.

- **Dynamics account.** State is the present family plus supplied transitions.
- **Typed-attribution account.** Each requirement, law, evidence or identification carries a kind that fixes its behaviour under succession and re-identification.

Test whether the dynamics account answers every question the typed account answers, across a replacement of the occupant. Also test whether either account can source-attribute an organization observation so that it can be withdrawn.

- If dynamics suffice, kinds are convenient notation, and Will's degrees of freedom belong to the transition structure.
- If they do not, the failing question shows which attribution needs its own primitive.
