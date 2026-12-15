# Form-layer joint branch: TRACE (CE-22, architect-1)

Provenance, declarations, extracted (E*) and interpreted (R*) edges: `form_joint_trace.json` (same directory).
Release 1.0.1, build 1.0.1+lean4.36.0-1657eb89fad5eb75.

## Interpretation

**I1 (computation and warrant; proved).** Computation: `slotAdequacy` (JointPotential.lean 1644-1666) is a 9-stage if-chain: `wf && qOK` → `nonSlotNeeds` → `neededMeanings` → `neededUncontracted` → `neededUnusable` → `neededTypeContent` → `unfaithfulB` → `contestedAns` → `adequate (ofPoss possibleP)`. Warrant: `slotAdequacy_supplied` (outcomes past stage 6 imply `NeededSupplied`), `slotAdequacy_sound` (adequate v ⇒ `SuppliedRelative ∧ CRInvariant ∧ CRAdequate v ∧ v = jVerdict`), `slotAdequacy_complete`, `slotAdequacy_answers_iff`, `slotAdequacy_decides`. They meet at the Bool→Prop bridges `unfaithfulB_iff`, `contested_nil_iff`, `possibleP_eq`, all of which take `pres.struct = true`, discharged from `wf` by `wf_struct`.

**I2 (NeededSupplied; proved where stated).** `NeededSupplied J q` is a structure with seven fields: `wf : J.wf = true`, `qok : J.qOK q = true`, `nonSlot : J.nonSlotNeeds q = []`, `meanings : J.neededMeanings q = []`, `contracts : J.neededUncontracted q = []`, `usable : J.neededUnusable q = []`, `types : J.neededTypeContent q = []`.
- Depend on the list **as written**: `wf` (`declChecks` contains `J.constraints.all J.fmlOK`, Joint.lean ~1670) and `nonSlot` (`nonSlotNeeds` = `needs` of `{J with meanings := [], contracts := []}` filtered by `!isSlotMeaning`; `needs` reads the constraint atoms syntactically). The demos witness that both change under `ConsEquiv` (I3).
- Independent of the constraints: `qok` (`qOK = fmlOK q.pre && fmlOK q.body`; the step `hq : J'.qOK q = J.qOK q := rfl` in `slotAdequacy_repackage` proves it).
- Depend only on the **meaning** of the list: `meanings, contracts, usable, types`. Each is a filter over `neededInsts`, whose membership is `Needed` (`mem_neededInsts`, given `pres.struct`), and `Needed` is invariant under `ConsEquiv` (`needed_repackage`). The supplies consulted (`slotLf`, `contractOf`, `contractLf`, `hasEntry`) do not read constraints. That emptiness is invariant is proved (the e2–e5 steps of `repackageAgree_of`, instantiated in `slotAdequacy_repackage`). That the list contents are equal only up to order is argued, since `neededInsts` is computed by `essWhere`.

**I3 (slotAdequacy_repackage; proved).** Assumes `h : J.ConsEquiv cs`, `hwf : {J with constraints := cs}.wf = J.wf`, and `hns : ({J with constraints := cs}.nonSlotNeeds q = []) ↔ (J.nonSlotNeeds q = [])`. Concludes `RepackageAgree (J'.slotAdequacy q) (J.slotAdequacy q)`, which has four fields: equal `.kind`; `∀ v, o' = adequate v ↔ o = adequate v`; equal culprit sets; equal contested lists and equal latitude sets. It does **not** compare `blocked`/`noContract`/`unusableContract` payloads or malformed messages. How each hypothesis is used: `hwf` decides the malformed split (`by_cases hw`) and feeds `repackageAgree_of`'s `hw`. `hns` goes straight to `repackageAgree_of`'s `hns` and is consumed only after the `wf && qOK` branch (argued from that proof). `h` drives everything semantic: `crSpace_agreeOn` (possible, forced, base), `needed_repackage`, `essential_repackage` and `suppliedRelative_repackage`.
Necessity:
- `hwf` is needed. `malformed_written_form` proves `(Jpack cJoined).ConsEquiv cMal`, `(Jpack cJoined)` gives `adequate (determined yes)`, `(Jpack cMal)` has `.kind = malformed`, and `(Jpack cMal).wf = false`. Its statement does not say that `hns` holds there. My snippet S1 proves `(Jpack cMal).nonSlotNeeds qAttr = (Jpack cJoined).nonSlotNeeds qAttr` by `decide`, so in this demo only `hwf` fails.
- `hns` is needed. `membership_written_form` proves ConsEquiv, `(JPipeF cJoined)` adequate yes, `(JPipeF cMem) = blocked [typeContent 0 "Pipe"]`, nonSlotNeeds ≠ [] versus = []. It does not state `hwf`. S1 proves `(JPipeF cMem).wf = (JPipeF cJoined).wf` and both are `true`, so only `hns` fails. `role_written_form` is the analogous witness for bindings; S1 checks its side conditions too.
- `h` (ConsEquiv) is needed: argued only. No demo isolates it. Without it, `jVerdict` itself can change; for example, adding the constraint `ff` turns a determined verdict into noAdmissible. Not checked in Lean.
The necessity here is the mathematics *of this procedure*: both written-form gates are designed to be judged as written (docstrings). Under a semantic redesign of `nonSlotNeeds` (needs from essential atoms only) `hns` would vanish. That is a design alternative, not a defect.

**I4 (slotAdequacy_decides; proved).** It is quoted exactly:
`(∃ v, J.slotAdequacy q = .adequate v) ↔ J.NeededSupplied q ∧ ∃ v, J.SuppliedRelative q ∧ J.CRAdequate q v`.
It characterizes *answering*. It does not characterize a particular verdict, because the two `v` are independent binders. Its proof is `rw [slotAdequacy_answers_iff, exists_adequate_iff]`. The primary form is `slotAdequacy_answers_iff : (∃ v, …) ↔ NeededSupplied ∧ SuppliedRelative ∧ CRInvariant`. `SuppliedRelative` sits inside `∃ v` without depending on `v`, which is packaging only.

**I5 (progress vs slotAdequacy; proved).** `progress = ProgOut.ofAdq ∘ adequacy` (Book I route). `adequacy` refuses any constraint mentioning a slot (`constraintSlots`). `progress_verdict_iff : (∃ v, progress = verdict v) ↔ Entry q`, and `progress_reaches : Entry → progress = verdict jVerdict`. `slotAdequacy_of_progress` makes `slotAdequacy` a conservative extension on verdicts. `jbq_routes` makes it strict: progress gives `unresolvedMeaning ["vents"]` while slotAdequacy gives `adequate (underdetermined {yes,no})`. The bridge runs through `Entry → NeededSupplied` (`neededSupplied_of_supplied ∘ supplied_of_entry`), `progress_suppliedRelative` and `progress_crAdequate` (via the listed stratum, `crAdequate_iff_listed`).

**I6 (ConsEquiv; definition).** `def ConsEquiv (cs) : Prop := ∀ s, J.Frame s → ∀ σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c)`. Here σ : String → List Nat → Prop ranges over **all** valuations of slot instances, not only contract-respecting ones. `Frame s` collects the other admissibility conditions: `dom` (refs from candidate lists), `exist`, `comp` (Completes), `rep` (reportOK for all reports) and `typ` (typingOK). `Frame` does not read constraints, so the relation is symmetric in effect, though no `ConsEquiv.symm` is stated (argued).

**I7 (axioms; computed).** Every consumed theorem and definition reports {propext, Classical.choice, Quot.sound}. `SlotAdqOut.kind` and `RepackageAgree` report none.

## Findings (CRITIQUE-lite)

**F1 (missing intermediate; proved in scratch).** The per-verdict characterization holds:
`J.slotAdequacy q = .adequate v ↔ J.NeededSupplied q ∧ J.SuppliedRelative q ∧ J.CRAdequate q v`.
Snippet S1 elaborates it with the standard axioms. It is the statement a consumer wants. `decides` loses the link between the two `v`s, and recovering it takes `sound` plus `jVerdict_of_adequate`.
**F2 (duplication; proved).** `RepackageAgree.adequate` follows from `RepackageAgree.kind`, because `kind` keeps the adequate verdict (`adequate_of_kind`, S1). `Cascade.Answer.jointRoutes_repackage` uses both fields; `.kind` alone would do. This is harmless; the field could be a derived lemma.
**F3 (shared argument; computed).** `slotAdequacy_repackage` and `slotAdequacy_supply_congr` share `repackageAgree_of` and the same malformed split. That is the right factoring. A common lemma "agree on wf, hns, Needed, supplies at needed instances, and crSpace AgreeOn ⇒ RepackageAgree" would absorb the remaining duplicated culprit/open blocks (argued).
**F4 (missing corollary; proved in scratch).** `neededSupplied_repackage`: under the same three hypotheses, `NeededSupplied J' q ↔ NeededSupplied J q` (S2, via `NeededSupplied ↔ kind ∈ {unfaithful, unresolved, adequate}`). It makes explicit that the gate itself is presentation-invariant given the two written-form agreements.
**F5 (possible weakening; argued).** `hns` could be weakened to `J.wf = true → J.qOK q = true → (…↔…)`, since it is consumed only past the malformed branch. `hwf` might be sharpened to `cs.all J.fmlOK = J.constraints.all J.fmlOK`, if no other `declCheck` reads constraints. That is not verified (namesChecks/bindingChecks unread).
**F6 (demos' statements; proved gap, closed in scratch).** Neither demo states that the *other* hypothesis holds, so neither alone shows that dropping one hypothesis while keeping the other fails. S1 closes this by `decide`. The demos could carry these conjuncts.

## Coverage
Transitive `uses` closure timed out, so no closure counts are given. `declsOK`/`progress` inspection timed out, and their source was read instead. Lines marked `~` are inferred from read windows.

## Directions
- Formalizer: add `slotAdequacy_eq_adequate_iff` (F1), `neededSupplied_repackage` (F4) and `RepackageAgree.adequate_of_kind` (F2), using S1/S2 verbatim. Done means they elaborate in Form.JointPotential with the standard axioms. Optionally add the side conjuncts to the two demos (F6).
- Critic: attack the claim "ConsEquiv cannot be dropped from slotAdequacy_repackage even given hwf and hns". No Lean witness is recorded.
- Teacher: begin at the `slotAdequacy` chain (computation), then `NeededSupplied` as the Prop of stages 1–6, then `sound`/`complete` (warrant). Draw `crSpace_agreeOn` as the single semantic chokepoint of every `*_repackage`. Draw `wf` and `nonSlotNeeds` as the two syntactic side doors, with the malformed/membership demos as the pictures of each door.
