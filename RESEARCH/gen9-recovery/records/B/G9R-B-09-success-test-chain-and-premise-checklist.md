---
id: G9R-B-09
title: The Owner's success test — a record-to-premise chain on one worked population — and the nine-point chain checklist
kind: obligation
status: open
classification: genuine-obligation
books: [I, II]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["commissions/1March06/authority/OWNER_DIRECTION.md:1-56", "work/1March06/deliverables/POPULATED_HIGRAPH.md", "work/1March06/STEWARD_ACCOUNT.md:13-23,77-91", "work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:205-215", "work/1March06/review/stage2/REVIEW_STAGE2_RF.md:110-124", "work/1March07/closeout/RULING_VERIFICATION.md:153-215", "work/1March06/lean_candidate/Population.lean"]
recovery_records: [B-24, B-01]
n_evidence: [Cascade.Family.restrict_determined, Cascade.Supply.restricting_iff, Cascade.Observation.restates_iff_coarsest, Cascade.Answer.Setting.askScoped, Cascade.Answer.Scope, Cascade.Support.determined_of_support, Organization.Lift.ex_compVia_iff]
recovery_lean: []
depends_on: [G9R-B-01, G9R-B-07]
importance: medium
---
## Historical observation (Gen 9)
Owner's success test: "trace at least one complete chain from a record, through a change in compatible higraph accounts, to a warranted answer that can serve as the premise of the next inference", on "one running worked population". Steward's population: atoms e1, e2 in A, e3 in B, e4 unlisted; W ⊇ A ∪ B; Z overlapping A and B; eight accounts each fixing the bearer of two occurrences and the directed edges. Records r1 ("o has a bearer"), r2 ("no edge e4→e3"), r3 ("e3 is not the bearer of o") cut eight accounts to four; "the bearer of o is in A" becomes attributed with the constituent open; under a law hypothesis the whole-level conclusion "A feeds B" follows; the chain then *stops*: "the bearer itself reaches e3" is Mixed, because in one surviving account the bearer is e1 and the only edge is e2→e3 (`chain_stops_at_join`).
What made the exercise instructive is its failure history: the first version was vacuous twice — a record *was* the conclusion, and the "law" was proved by enumerating the target family and was equivalent to the conclusion there. The repair `chain_repaired` adds a record that implies the conclusion pointwise. The reviewer's nine criteria for a valid chain: account identity kept; no pooling; only Entailed becomes a premise; no ∀∃→∃∀; π-invariance of whole-indexed laws; declared scope of adequacy; warrant labels; hypotheses discharged on the populated family; dependency integrity. Most abstract theorems were "never called" by the population.

## Present assessment against Version N (2026-12-01)
N has every ingredient the chain needs, and names the stopping point as a theorem: the last step is the meeting question of `Organization.Lift.ex_compVia_iff` (whole-level facts compose only if their middle witnesses meet). Using a determined answer as the next premise is harmless in N (restricting by a condition that holds throughout the family is the identity; determinedness persists under further restriction, `Cascade.Family.restrict_determined`). Several of the nine criteria are N theorems or contracts: "no pooling" (Book I ch. 5), "only a determined answer, with a member" (`Cascade.Support.determined_of_support`), "no ∀∃→∃∀" (shared versus independent witnesses), "warrant labels" (`Cascade.Answer.Scope`, statuses), "a record that is the conclusion" (`Cascade.Observation.restates_iff_coarsest`).
I did not find in N's case atlas (`CASES.md` sections A–E read by heading; integrated cases of Book II ch. 8 read) a case constructed as this chain: one population, a record, a *change of organization* between compatible accounts, an answer, and that answer consumed by a second inference with its scope report. Book II's landing cases come closest but are built to show perspectives and assembly, not chaining. So the Owner's success test is, as far as I can verify, not yet demonstrated on Version N. I may have missed a case below the headings I read.

## Residual question and next discriminator
Build one N case module that (i) declares the Gen 9 population as a varying-supplier input (eight suppliers, two descriptions), (ii) accepts r1–r3 as strict reports/constraints, (iii) asks the whole-level question and obtains a determined answer with `askScoped`, (iv) asks the constituent-level question and obtains *underdetermined*, exhibiting the two witnesses, (v) shows by `ex_compVia_iff` that the missing premise is exactly the meeting of witnesses, and (vi) checks that none of r1–r3 restates either question on the unrestricted family. The second vacuity (a law equivalent to the conclusion on the target family) needs a premise-level analogue of "restates" — see G9R-B-06 item (3). Whether the nine criteria should become a stated checklist in `OPERATIONS.md` is an Owner choice.
