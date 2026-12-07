# RR-92 — N: new arguments, proofs, constructions and counterexamples

All Lean is in `RECOVERIES/RR-92/N/ReadingsRecovery.lean` (namespace `RR92`), checked with
`lean_check` against foundation `1.0.1+lean4.36.0-1657eb89fad5eb75`: exit 0, no warnings, 35
declarations, axioms `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). Last checked file
sha256 `1b0b45d094bf830cac7470ab909e1ebc442432a438df8a5e05bb5b649bdcf82e`.

`RECOVERIES/RR-92/N/ReadingsBridge.lean` is an empty stub (research files in this workspace cannot
import one another, so the bridge was merged into `ReadingsRecovery.lean`); it also checks.

## N1 — Uniform invariance implies family-fixed invariance

`RR92.uniformInvariant_fixedInvariant (π) : S.UniformInvariant π → S.FixedInvariant`.
Proof: a family-fixed reading is relative (`fixed_relative`) and factors through `π`
(`fixed_factors`). Supports K0-15 (which stays `argued`, as no 1.0.1 declaration states it).

## N2 — Monotonicity in the observation

`RR92.uniformInvariant_mono (π') (f) : S.UniformInvariant π' → S.UniformInvariant (f ∘ π')`.
A reading uniform through `f ∘ π'` is uniform through `π'` (compose the factor with `f`). Supports
K1-01.

## N3 — The endpoints

`RR92.uniformInvariant_id_iff : S.UniformInvariant id ↔ S.Invariant` and
`RR92.uniformInvariant_const_iff : S.UniformInvariant (fun _ => ()) ↔ S.FixedInvariant`.
For the constant observation, `Factors` forces `M = fun _ => g ()`, and relativity of a constant
reading is `Fixed`. Supports K1-01.

## N4 — Lower strictness, degenerate witness

`RR92.fixedInvariant_not_uniformInvariant : ∃ π, exDiffer.FixedInvariant ∧ ¬ exDiffer.UniformInvariant π`,
with `π = id`, from `fixedInvariant_not_invariant` and N3. Supports K0-15.

## N5 — Multi-readings

Definitions `MultiRelative`, `multiField`, `MultiInvariant`; theorems `multiField_singleton`,
`multiRelative_singleton`, `multiField_eq_possible` (under invariance every multi-reading has the
possible answers as field: ⊆ by possibility of each chosen meaning, ⊇ because a forced answer is
realized by any chosen meaning at the forcing member, which exists by nonemptiness) and
`invariant_iff_multi`. Supports K1-03.

## N6 — Invariance is not monotone in the stratum

- `RR92.invariant_not_hereditary`: `exThree` is invariant (library), but `exThreeNo0`, the same
  space on stratum `{1, 2}`, is not — `yes` is possible at 2 (slot true) and forced nowhere (1
  answers `no`; 2 is not admitted when the slot is false).
- `RR92.invariant_not_upward`: `exUp0` (stratum `{0}`, member 0 always admitted answering `yes`) is
  invariant; `exUp` (stratum `{0, 1}`, member 1 admitted only when the slot holds, answering `no`)
  is not — `no` is possible and forced nowhere.
Supports K1-04.

## N7 — Bridge to the fixed-image criterion

Definitions `outputs` (local restatement of RR-06's outcome union), `pairs S`, `pairOut S`.
`RR92.invariant_iff_fixedImage S : S.Invariant ↔ ∀ G ⊆ pairs S, ∀ H ⊆ pairs S, fst '' G = stratum → fst '' H = stratum → outputs G = outputs H`,
via N5 (a subfamily with full image is exactly a multi-reading's graph restricted to the stratum).
`RR92.forced_iff_fibre` identifies `Forced a` with "some stratum fibre of `pairs` outputs `a`
throughout". Supports K1-05 and K1-08. The RR-06 declaration itself was not imported (its source is
an experimental commit not present in this workspace); the identification of shapes is argued.

## N8 — Lower strictness through a non-injective observation

`RR92.fixedInvariant_not_uniformInvariant_fst`: `exPair` (members `Bool × Bool`, open contract, the
slot holds exactly when the reading equals the first coordinate, constant answer). Every fixed
reading `τ` admits `(τ, τ)` and gives `{()}`; the reading `x ↦ !x.1`, uniform through `Prod.fst`,
admits nothing. `Prod.fst` is not injective. Supports K1-02 and K0-15.

## N9 — The forced answers need not be attained

`RR92.forced_not_attained`: `exOne` (one member, readings `Bool`, open contract, always admitted,
answer = reading). No answer is forced, yet every relative reading has a nonempty field. Supports
K1-06.

## N10 (argued, no Lean) — Why `stratum_insensitive` is consistent with N6

Let `B` lie between the potential stratum `P` and `Frame`. A member `s ∈ B \ P` satisfies the
constraints under no reading, so it contributes no possible answer; it is also irrelevant to
forcing, since forcing at `s` would require admission under every within-reading, and there is at
least one reading — but in `crSpace` `within` at `s` quantifies over essential instances, of which
there are none at `s` (no reading admits it), so every reading is within and none admits: `s`
forces nothing. Hence possible and forced pools are unchanged, and by the criterion so is
invariance, matching `Form.Joint.JInput.stratum_insensitive`. N6 shows that without this inertness
the stratum would matter. Supports K1-04 (explanatory part).
