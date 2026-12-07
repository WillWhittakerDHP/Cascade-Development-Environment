# RR-93 critic-1 — Fidelity review of the RR-92 recovery (Book I Ch. 8)

Foundation: Cascade 1.0.1, build `1.0.1+lean4.36.0` (server build `1.0.1+lean4.36.0-1657eb89fad5eb75`).
Reviewed: workspace `rr92-recovery`, `RECOVERIES/RR-92/` (K0/01–25, K1.md). Status: **complete**.

Standard applied (from `research_schema`): *formal* means the claim **as stated** (title + claim
paragraphs) is established by the referenced Lean declarations. Descriptions of a cited example
that follow by unfolding its cited definition were accepted, and checked in Lean where they went
beyond the cited theorem's statement. Content that needs an **uncited** lemma or hypothesis, or that
is false as worded, was counted as an error. A relation passes when its cited source states the
link it asserts.

Lean checks: `RECOVERIES/RR-93/critic-1/FidelityChecks.lean` (17 declarations, elaborated with
`lean_check`, ok, no `sorryAx`; axioms `propext`, `Classical.choice`, `Quot.sound`).

## K₀ verdicts

| # | Item | Verdict | Reason / correction |
|---|---|---|---|
| 01 | missing-meaning-not-union | **pass** | `Supply.missing_not_union`: Γ = univ : Set Unit, `read σ _ = σ`, each σ `Determined`, the pooled family over `Bool × Unit` `Underdetermined`. `Field.Determined` includes `Γ.Nonempty`, so the record's nonvacuity remark is right. Anchor §8.1 is verbatim. Relation `motivates` K0-03: §8.1 "therefore" supports it. |
| 02 | meaning-supply-not-restriction | **pass** | `meaning_change_not_restriction : ∃ Γ q₁ q₂, ¬ Field Γ q₂ ⊆ Field Γ q₁`. The witness is the declaration's own witness. The grade note correctly marks the "not a filter" step as background, not part of the declaration. |
| 03 | reading-space (note, argued) | **pass** | The definitions match `Space`, `family`, `field`, `field_mem_iff`, `Relative`, `Fixed`, and `Factors` (∀x, M x = g (π x), which is M = g ∘ π). `family` does not consult `within`. Graded `argued` correctly. *Note:* the `depends_on` K0-01/02 relations encode a §8.1 "therefore" (motivation), which duplicates their `motivates` relations in reverse. Not counted. |
| 04 | relative-field-sandwich | **pass** | `possible_of_mem`, `mem_of_forced` give `Forced ⊆ field M ⊆ Possible` for relative M. The definitions are paraphrased exactly. `supports` K0-06: the ← direction of `invariant_iff` uses both. |
| 05 | contested-answer | **pass** | `contested` is stated as claimed, and the construction description matches the proof (`M'` by choice, `M` patched at x₀). `trace_dependencies` confirms it is used by `invariant_iff`, `slotAdequacy_unresolved` and `listedAdequacy_unresolved`. *Note (wording):* the procedure reports the contested **answers** (`contestedAns` = possible ∧ ¬forced). It does not report the pair of readings, which `slotAdequacy_unresolved` only certifies to exist. |
| 06 | invariance-criterion | **pass** | `invariant_iff : S.Invariant ↔ ∀ a, Possible a → Forced a`, with no typeclass or finiteness hypotheses, as claimed. `motivates` K0-25: §14.3 "(the criterion of §8.2)". |
| 07 | common-field-is-possible | **pass** | `field_eq_possible` as stated. `supports` K0-19: `verdict_of_invariant` rewrites with it. |
| 08 | pointwise-contract-suffices | **pass** | `Pointwise`, `pointwise_forced`, `pointwise_invariant` match. The phrase "at the very member where it is possible" goes beyond the type of `pointwise_forced` but is immediate from the definition of `Pointwise`. Checked: `pointwise_forced_same_member`. |
| 09 | invariant-not-pointwise | **pass** | The `exThree` description is correct (0 ↦ yes, 1 ↦ no, 2 admitted iff σ = true ↦ yes). "Every relative reading has field {yes, no}" is not in the statement of `invariant_not_pointwise`. It is checked here: `exThree_field`, which holds for every reading. |
| 10 | vacuous-invariance (argued) | **pass** | Correct, including vacuous `Forced` (module doc). Checked: `vacuous`. `SuppliedRelative` is on both sides of `exists_adequate_iff` (inspected). |
| 11 | fixed-weaker-than-relative | **pass** | `invariant_fixedInvariant`, `fixedInvariant_not_invariant`, and the `exDiffer` description are faithful. "Admits nothing, gives ∅" is checked: `exDiffer_other_field`. |
| 12 | fixed-reading-may-not-exist | **pass** | `fixed_may_not_exist` as stated. Vacuous FF is checked: `exFixed_fixedInvariant`. |
| 13 | uniform-weaker-than-relative | **pass** | `invariant_uniformInvariant` (every π) and `uniformInvariant_not_invariant` (π = fst). "The negated hidden bit empties the family" is checked: `exHidden_negHidden_empty`. Conservativity is taken from the module doc. |
| 14 | uniform-not-fixed | **pass** | `fixed_factors` and `uniform_not_fixed` exactly as stated. |
| 15 | uniform-implies-fixed (argued) | **corrected** | Title and body say that, for **any** observation, uniform invariance implies FF invariance "strictly". The implication holds for every π (checked: `uniform_fixed`). Strictness does **not** hold for every π: for a constant observation the two notions coincide (checked: `uniform_const_iff`). Also, the Book's "each inclusion is strict" is said of the three *kinds of reading*, and the Book gives no "not conversely" for uniform ⇒ FF invariance. **Correction (verified):** "for every π, uniform invariance through π implies FF invariance. For some π the implication is strict: π = id with `exDiffer` (`exDiffer_strict_id`, from `fixedInvariant_not_invariant`). For constant π it is an equivalence." Grade `argued` stays. |
| 16 | circular-faithfulness-unsound | **pass** | `SelfFaithful`, `selfFaithful_unsound`, and the `exSelf` description are correct. "Every relative reading answers {true, false}" is checked: `exSelf_relative_field`. `motivates` K0-25: §14.3 "the circular test of §8.2". |
| 17 | faithful-readings-differ-on-emptiness | **corrected** | The claim is faithful (`exEmpty`, `exShift_differ`; both `exShift` readings are relative because `within` is True). The relation `motivates: rr92-k0-06` cites the module doc's "Inclusions and separations" last bullet, which only lists these examples and states no link to the criterion. **Correction:** move that relation to K₁, or retype it to `relates` and cite Book §8.2 *Example* ("*a* is possible but forced nowhere, as the criterion predicts"), which links `exDiffer`'s empty reading to the criterion. The `relates` K0-11 relation (same space `exDiffer`) is fine. |
| 18 | shared-verdict-is-invariance | **corrected** | `field_eq_of_verdict_eq` and `invariant_of_verdicts` establish only: a shared verdict ⇒ invariance. The claim's last sentence, "'Adequacy of a verdict' and 'invariance of the field' therefore coincide", also needs the converse. The cited Lean does not give it. **Correction (verified):** cite `Space.verdict_congr` and state the claim as `(∃ v, ∀ M, Relative M → verdict M = v) ↔ Invariant`. Checked: `exists_shared_verdict_iff`; the case with no relative reading is handled. Alternatively, drop the sentence. "Adequacy" is the Chapter 14 notion `CRAdequate`, not a `Readings` notion. |
| 19 | invariant-verdict | **pass** | `verdict_of_invariant` as stated. *Note:* the anchor is the module doc, and no Book I passage states this (Ch. 8 does not discuss verdicts). The anchor is accurate as given. |
| 20 | agreement-on-stratum | **pass** | `AgreeOn` and its four lemmas are as stated. Anchor §14.4 is verbatim. `supports` K0-22: confirmed, since `suppliedRelative_repackage` uses `relative_iff`, `crInvariant_repackage` uses `invariant_iff`, `crAdequate_repackage` uses `relative_iff` + `verdict_eq`, and `jVerdict_repackage` uses `verdict_eq`. `supports` K0-24: `supply_congr`'s first conjunct is an `AgreeOn`. |
| 21 | agreement-preserves-possible-forced | **corrected** | The first sentence is exact (`AgreeOn.possible_iff`/`forced_iff`, in `Form.JointPotential`). The second sentence says the procedure's inputs to the criterion are invariant under agreement. The procedure computes the Booleans `possibleB`/`forcedB`, and those equal `Possible`/`Forced` only via `possibleB_iff`/`forcedB_iff` under `J.pres.struct = true`. Neither lemma nor the hypothesis is cited. **Correction:** add `Form.Joint.JInput.possibleB_iff` and `forcedB_iff`, and qualify the sentence "for presentations with `pres.struct = true` (implied by `wf`)". Alternatively, move the sentence to discussion. The `contestedAns` description (possible ∧ ¬forced) is correct. Relations `supports` K0-23/24 are confirmed in the proofs. |
| 22 | equivalent-constraint-lists | **pass** | `ConsEquiv` is as paraphrased. `crSpace_agreeOn` and the four `*_repackage` theorems are as stated, with the inputs differing only in `constraints`. Anchor §14.4 is verbatim. |
| 23 | response-invariance | **pass** | `slotAdequacy_repackage` hypotheses (`wf` equal; `nonSlotNeeds q = []` agree) and `RepackageAgree` fields are as described. Contested answers are equal outright, and the latitude/culprit lists are equal as sets. *Note:* the `relates` 2026-12-01-n-oq-non-slot-needs relation is supported, because the record cites `nonSlotNeeds` and `malformed_written_form`, which `slotAdequacy_repackage`'s docstring also cites. But its source note says `malformed_written_form` shows the *second* (non-slot-needs) hypothesis is needed, and the demo actually concludes `wf = false`, which bears on the *first*. Fix the note; not counted. |
| 24 | off-needed-supply-immaterial | **pass** | `supply_congr`, `slotAdequacy_supply_congr` (extra hypotheses: `wf` equal; `contractOf … isSome` agree at needed instances) and `Needed` match the body. *Note:* the title's "nor any response" compresses the procedural hypotheses that the body states. The record's `relates` links to `n-obl-supply` (cites `needed_supply`) and `n-oq-contract-relative-essentiality` (the limit of `Needed`, also stated in §14.5) rest on the shared concept `Needed`. Accepted as `relates`. |
| 25 | adequacy-theorem | **pass** | `jVerdict_eq`, `exists_adequate_iff` (`CRInvariant` is defined as `(crSpace q).Invariant`), `jVerdict_of_adequate` and `stratum_insensitive` give exactly the stated claim. The §14.3 box is verbatim. `depends_on` K0-18/19 is confirmed in the proof. `relates` `n-oq-joint-adequacy-cost`: §14.5 "The adequacy procedure decides the analysis; it expands … exponential". *Note:* `depends_on` K0-10 and K0-16 are motivational links per the cited Book text, and they duplicate those records' `motivates` relations. Not counted. |

## K₁ boundary rulings

All nine K₁ items **stay in K₁**. None is stated by the Book, the Lean at 1.0.1, or an existing record.

| K₁ | Ruling | Basis |
|---|---|---|
| K1-01 (order of uniform standards in π) | stays K₁ | The module doc says only that `Factors id` "would say nothing". No source states monotonicity in π or the endpoint identifications. (The constant-π endpoint is the same fact checked here for K0-15, and is still not stated in any source.) |
| K1-02 (non-injective strictness witness) | stays K₁ | No library example has FF invariance without uniform invariance for a non-injective π. `exObs` and `exHidden` satisfy both, and `exDiffer` with a non-injective π (constant) cannot separate. |
| K1-03 (multi-readings) | stays K₁ | Not considered in any source. |
| K1-04 (non-monotonicity in the stratum) | stays K₁ | `stratum_insensitive` covers only the Potential–Frame band. No source states failure of heredity or upward closure. |
| K1-05 (bridge to RR-06) | stays K₁ | Neither the Book, the module, nor `2026-12-04-b2a-supply-field-forcing` mentions the other. |
| K1-06 (forced bound unattained) | stays K₁ | No library example. `exDiffer` has an empty-field relative reading, so it is not a witness. |
| K1-07 (A07 expanded supply) | stays K₁ | The A07 record's claim cites no §8.1 declaration, and the Book cites no expansion. |
| K1-08 (extE/extA instance) | stays K₁ | `2026-12-06-exists-forall-extensions-and-absence` asks for exactly such an instance and supplies none. |
| K1-09 (structural-relation fidelity) | stays K₁ | Conjecture. No source relates Ch. 8 to supplied structural relations. |

## Totals

- K₀ items: **25**
- pass: **21**
- corrected: **4** (K0-15, K0-17, K0-18, K0-21)
- reclassify-K₁: **0**
- fail: **0**
- **Error rate: 4 / 25 = 16 %**

Observations that are not counted as errors (wording or relation-type notes) are on K0-03, 05, 19, 23, 24 and 25 above.
