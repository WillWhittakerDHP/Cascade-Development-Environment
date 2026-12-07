# RR-92 — D: declarations and passages not given their own record

One line per item, with the reason.

## `Cascade.Answer.Readings`

- `Space.base`, `Space.within`, `Space.cons`, `Space.ans`, `Space.mk`, `Space.mk.inj`, `Space.mk.injEq`, `Space.mk.noConfusion`, `Space.mk.sizeOf_spec`, `Space.noConfusion`, `Space.noConfusionType`, `Space.rec`, `Space.recOn`, `Space.casesOn`, `Space.ctorIdx` — generated structure projections and constants; content in K0-03.
- `Space.AgreeOn.base`, `.within`, `.cons`, `.ans` (fields), `AgreeOn.mk`, `AgreeOn.rec`, `AgreeOn.recOn`, `AgreeOn.casesOn` — generated; content in K0-20.
- `Space.family`, `Space.field`, `Space.field_mem_iff` — definitions and unfolding lemma; grouped into K0-03 (listed in its `lean`), no separate record.
- `Space.Relative`, `Space.Fixed`, `Space.Factors` — definitions; grouped into K0-03.
- `Space.Invariant`, `Space.FixedInvariant`, `Space.UniformInvariant`, `Space.Possible`, `Space.Forced`, `Space.Pointwise`, `Space.SelfFaithful`, `Space.possibleVerdict` — definitions; each carried in the `lean` list of the record that uses it (K0-04, 06, 08, 11, 13, 16, 19).
- `Space.fixed_relative` — one-line plumbing (a fixed reading is relative); used in K0-11.
- `Space.verdict` — definition of the polar verdict of a field; carried by K0-18.
- `Space.verdict_congr` — routine congruence (equal fields, equal verdicts).
- `Space.verdict_noAdmissible_iff`, `Space.verdict_determined_iff` — characterizations of two verdict cases by the field; plumbing for the "three cases same under every reading" remark, whose content is K0-19. Also closer to "polar verdicts in general", which is excluded.
- `exDiffer`, `exFixed`, `exObs`, `exHidden`, `exThree`, `exShift`, `exSelf` — example spaces; each is cited inside the record of the separation it witnesses (K0-11, 12, 14, 13, 09, 17, 16), not recorded alone.

## `Cascade.Supply`

- Nothing else from `Cascade.Supply` is in the territory; the two cited theorems are K0-01 and K0-02.

## `Form.JointPotential` (only as far as the territory reaches)

- `Form.Joint.JInput.crSpace` field-by-field unfolding, `ConsUnder`, `Potential`, `Frame`, `Essential`, `WithinEss`, `SameOut`, `AgreeOff` — Chapter 14 vocabulary; cited in K0-22/24/25 only as needed, not recovered (outside the territory).
- `Form.Joint.JInput.CRInvariant` — one-line abbreviation of `(crSpace q).Invariant`; carried by K0-22.
- `essential_repackage`, `needed_repackage`, `RepackageAgree.of_early` — Chapter 14 plumbing used by K0-23; the theorems about essential/needed instances themselves belong to the rest of Chapter 14.
- `possibleB_iff`, `forcedB_iff`, `unfaithfulB_iff`, `contested_nil_iff`, `slotAdequacy_unresolved` — the executable side of the criterion in Chapter 14; noted in K0-05/K0-06/K0-21 as where the criterion is applied, not recovered (procedure, outside the territory).
- `empty_adequate` — Chapter 14 consequence (empty stratum gives adequate `noAdmissible`); related to K0-10 but a Chapter 14 result, not recovered.
- `Form.JointPotentialDemo.malformed_written_form`, `membership_written_form`, `role_written_form`, `restricted_projection_misses`, `needed_not_contract_relative`, `conservative_unfaithful` — Chapter 14 demonstrations; mentioned in K0-23 / K0-24 only as Book-cited context.

## Book passages

- Book I §8 opening paragraph ("Some supply is not a premise but a **meaning**…") — motivation; its content is in K0-01..03.
- Book I §8.2 *Example* (two members `true`/`false`) — the worked example is the separating instance of K0-11 and is cited there.
- Book I §8 **Map** — index of declarations; mechanical.
- Book I §14.3 *Example (two slots)* and §14.5 *Example (an idle unsupplied slot)* — Chapter 14 examples checked in the case atlas; outside the territory.
- Book I §14.1–14.2 (joint questions, global vs question-relative fidelity), §14.5 needed supplies and diagnostics — rest of Chapter 14, outside the territory except where the `AgreeOn` results are applied (K0-22..24) and the criterion is applied (K0-25).
