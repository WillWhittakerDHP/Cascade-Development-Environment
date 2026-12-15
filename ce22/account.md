# How `Form.JointSlots` and `Form.JointPotential` are organized relative to each other

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Workspace `ce22-32efa1`, files under `ce22/`.

## Answer in brief

**They are two specializations of one construction, not duplicates and not different theories.**
Both build a `Cascade.Answer.Readings.Space` over the same members (joint situations `JSit`), the same
readings (valuations of slot instances), the same answer (`jAnsS`) and, on their strata, the same
constraint condition. They differ in exactly **two parameters**:

| parameter | `Form.JointSlots` (listed standard) | `Form.JointPotential` (Book I standard) |
|---|---|---|
| **B**, the stratum on which faithfulness is judged | `Base`: the frame plus the slot-free constraints *as written* | `Potential`: the members some reading admits |
| **R**, the instances at which a reading must respect its contract | every instance *read* (`readInsts`) | the instances *essential* there (`Essential`) |

I wrote this construction down in Lean as `CE22.spaceOn J B R q` and proved:

1. `crSpace` **is** the construction at (`Potential`, `Essential`) — by `rfl`.
2. `listedSpace` **agrees on its stratum** with the construction at (`Base`, `readInsts`).
3. **Conservativity holds once for the whole family**: for any stratum `B` with `Potential ⊆ B ⊆ Frame`
   and any `R` containing the essential instances, if the supplied meaning is relative for (B, R), then
   (B, R) and Book I certify exactly the same verdicts (`CE22.crAdequate_iff_on`). The release theorem
   `crAdequate_iff_listed` is one instance of it (`CE22.crAdequate_iff_listed'`).
4. **Both parameters matter, independently** (a 2 × 2 grid, below). This corrects the premise of the
   research-memory opportunity `x8bjd7rp`, which proposed one theory “over a stratum parameter”. A
   stratum parameter alone cannot express the listed standard. The decisive difference is *R*, and the
   release already says this in prose (the `Form.JointPotential` module docstring: “the choice that
   separates this standard from the listed one … is where faithfulness is required”).

Book I's standard is the **minimal** instance: the smallest R that conservativity allows, on a stratum
that no longer matters once R is the essential set (`stratum_insensitive`).

All my Lean checks pass (details in §7).

---

## 0. Reading guide and schema of `structure.json`

- **Teacher**: §1 (the shared idea) and §3 (the grid) are the lesson. §4 explains why Book I is the
  right standard.
- **Formalizer**: §5 lists results that are proved here and results that are still missing.
- **Archivist**: §6 says what to change in the research memory. I wrote nothing to it.
- **Application investigator**: §2 and §4 say which standard to call (`slotAdequacy`) and what each
  outcome means.

`structure.json` (schema `ce22-structure/1`) has these top-level keys:
- `construction`: the generic `Space` and its joint specialization with parameters `B` and `R`.
- `instances`: per module, the space, B, R, cons, the standard's predicates and the procedure.
- `layers`: which module owns each layer, and whether it is shared or parallel.
- `links`: Lean-level connections. Each has a `kind` (`import`, `theorem`, `definitional`,
  `verbatim_duplicate`, `compiled_reference`) and a `status` (`release` = in 1.0.1; `workspace_checked`
  = proved in this workspace and not in the release).
- `separations`: examples that show a parameter matters.
- `verdict`, `consolidation` (`could` / `could_not`) and `open`.

## 1. The shared construction

`Cascade.Answer.Readings.Space X Sig A` has four fields:
- `base`: the stratum;
- `within x σ`: σ respects the contract at x;
- `cons x σ`: the constraints hold at x under σ;
- `ans x σ`: the answer at x under σ.

The general theory lives in `Cascade.Answer.Readings`:
- `Relative` readings: within the contract at every member of the stratum, possibly varying by member;
- `Invariant`, `Possible`, `Forced`;
- the exact criterion `invariant_iff` (invariance ⇔ every possible answer is forced somewhere);
- `verdict_of_invariant`;
- the congruence `AgreeOn`.

Both modules build such a space for a joint question:

```
spaceOn J B R q : Space JSit (String → List Nat → Prop) Ans
  base   := B
  within := fun s σ => ∀ p, R s p → contract bounds of p hold for σ at s     -- CE22.WithinOn
  cons   := fun s σ => J.ConsUnder s σ                                       -- every constraint under σ
  ans    := fun s σ => J.jAnsS s q σ
```

- `listedSpace` writes `cons` as “the slot-mentioning constraints” (`slotCons`). On `Base` this is the
  same condition (`consUnder_iff_slotCons`), which is why the two agree only *on the stratum*.
- The field a reading produces does not depend on R at all. It also does not depend on B anywhere
  between `Potential` and `Frame` (`CE22.field_spaceOn`; the release's `field_listed` is the special
  case).

So the two standards give **every reading the same answer field**. They differ only in **which readings
count as relative**, and therefore in which readings the supplied meaning must be judged against.

## 2. What each module supplies

**`Form.JointSlots`** (imported by `Form.JointPotential`; the dependency goes one way only).

Two-thirds of the module is infrastructure that every standard shares, and Book I reuses it:
- syntax facts: `jholdsS_local`, `jholdsS_slotFree`;
- the split of admissibility: `freeCons`, `slotCons`, `Base`, `AdmUnder`, `JAdm_iff_base`,
  `base_cons_iff`;
- `readInsts` and the repackaging lemmas for family and field;
- the finite expansion helpers `selLf`, `withinLf`, `slotConsLf`, `ansIs`, `assignOf`, `badLf`,
  `openLf`;
- the outcome type `SlotAdqOut`.

On top of that sits the listed standard itself:
- `listedSpace`, `ListedSuppliedRelative`, `ListedAdequate`;
- the procedure `listedAdequacy`, with its supply gate `Supplied` (a meaning and a contract for every
  slot *mentioned*);
- the links back to the slot-free route `progress` (`listedAdequacy_of_progress`,
  `progress_listedAdequate`).

**`Form.JointPotential`** supplies the parts specific to Book I:
- `Potential` and `Frame`;
- `SameOut`, `Essential`, `WithinEss`, `crSpace`, `SuppliedRelative`, `CRAdequate`;
- representation independence under `ConsEquiv`: `crSpace_agreeOn`, `crAdequate_repackage`,
  `slotAdequacy_repackage`;
- `stratum_insensitive`;
- the needed-supply theory: `Needed`, `neededInsts`, `NeededSupplied`, `supply_congr`;
- its own procedure `slotAdequacy`, with essentialness decided by the expansion (`essential_iff_sel`);
- `GloballyFaithful`.

**Only `slotAdequacy` is reachable from the answer layer.** `Cascade.Answer.jointSlotsExec` calls
`slotAdequacy`. The only users of `listedAdequacy` are its own lemmas and the demos (checked with
`trace_dependencies`, used_by). In the shipped system, the listed standard is a comparison object,
not a route.

## 3. What connects them in Lean, and the 2 × 2 grid

**Release connections** (all in `Form.JointPotential`, §“Conservativity over the listed stratum”):
- `relative_of_listed`: a listed-relative reading is Book-I-relative, because essential instances are
  read (`essential_mem`) and `Potential ⊆ Base`.
- `field_listed`: the two spaces give every reading the same field.
- `repairBy`, `listed_relative_of_repair`, `field_repair`: a Book I relative reading, repaired off its
  essential instances by the supplied meaning, becomes listed-relative with the same field.
- `crAdequate_iff_listed`, `listed_conservative`: conservativity.
- `suppliedRelative_of_listed`: faithfulness on the listed stratum implies faithfulness in Book I's
  sense.
- `neededSupplied_of_supplied`: the written supply gate implies the needed gate.
- `listed_field_congr_open`.

The proofs of these use only four facts: `Potential ⊆ B ⊆ Frame`, `Essential ⊆ R`,
`sameOut_of_agree_essential`, and the agreement of `cons` on the stratum. That is why they generalize to
`CE22.crAdequate_iff_on` without change.

**The grid.** Each cell gives the outcome of asking whether the supplied meaning is relative, and of
adequacy, on two release inputs.

| | R = instances read | R = essential instances |
|---|---|---|
| **B = `Base`** | the listed standard. Packaged `cJoined`: **refused** (`packaging_listed`). Idle `cIdle`: **refused** (`idle_routes`) | same as the cell below (`stratum_insensitive`; `Base` lies between `Potential` and `Frame`) |
| **B = `Potential`** | packaged `cJoined`: **accepted** (`CE22.packaged_potential_relative`, new). Idle `cIdle`: **refused** (`CE22.idle_read_refused`, new) | Book I. Both inputs **answered** *determined yes* (`idle_routes`) |

What the grid shows:
- **Changing B alone** (left column) cures the packaging difference but not the idle-instance
  difference.
- **Changing R alone** (top row to the right) cures both, because with R essential the stratum is
  immaterial.

So the listed standard is two independent restrictions stacked:
- a *written-form stratum*: `Base` keeps a slot-mentioning constraint out of the stratum whole, so a
  slot-free conjunct packaged with a slot atom does not narrow it;
- a *written-form instance set*: every instance read, even one that cannot change the answer, such as
  `T ∨ ¬T`.

The release's demo file computes the two procedures side by side on many inputs:
`packaging_classes`, `inconsistent_routes`, `occ_routes`, `two_slots`, `supply_needed_not_written`,
`pipe_routes`. My contribution there is to separate the two causes, not the examples themselves. The
idle input `cIdle` is the release's own (`Form.JointPotentialDemo`, §3); I reconstructed it
independently and then reused the release declaration.

## 4. Why Book I is the canonical instance (for teacher and investigator)

- **Conservative.** Book I certifies every verdict the listed standard certifies wherever the listed
  standard finds the supplied meaning faithful. The same holds against *any* (B, R) with R ⊇ Essential
  (`CE22.crAdequate_iff_on`).
- **Independent of how the constraints are written.** Equivalent constraint lists get the same adequacy
  (`crAdequate_repackage`) and the same kind of response, under two hypotheses about well-formedness and
  non-slot needs (`slotAdequacy_repackage`). The listed standard fails this (`packaging_listed`).
- **Minimal.** It requires fidelity only where a flip of the instance can change admission or the
  answer. Making R smaller than the essential set breaks the repair argument, since repair needs
  `Essential ⊆ R`. I have not proved that conservativity *fails* for every smaller R (see §5).

For an application:
- Call `slotAdequacy`, or `jointSlotsExec` from the answer layer.
- Read `.adequate v` as: every reading within the contracts wherever it matters gives `v`, and `v` is
  the supplied verdict (`slotAdequacy_sound`).
- Read `.unfaithful ps` as: these instances are essential somewhere and the supplied meaning leaves its
  contract there.
- Use `listedAdequacy` only if you specifically want a check that is sensitive to how the constraints
  are written. It refuses more often, never answers differently when it answers
  (`crAdequate_iff_listed`), and demands supplies for idle slots.
- Both procedures expand over 2^k assignments of the instances read, and neither has a bound on total
  work.

## 5. Consolidation: what it could and could not achieve (for the formalizer)

**Could, and proved here:**
- Define `spaceOn` once. Derive `crSpace` (by `rfl`) and `listedSpace` (via `AgreeOn`).
- Prove conservativity once (`crAdequate_iff_on`). It replaces `relative_of_listed`, `field_listed`,
  `listed_relative_of_repair`, `field_repair` and `crAdequate_iff_listed`.

**Could, but not yet stated:**
- The parallel space-level wrappers are one-liners over `Space` and could be stated once for (B, R):
  `jVerdict_eq_listed`/`jVerdict_eq`, `exists_listedAdequate_iff`/`exists_adequate_iff`,
  `jVerdict_of_listedAdequate`/`jVerdict_of_adequate`, `listed_rule_verdict`/`rule_verdict`.
  The general statement, for `Potential ⊆ B ⊆ Frame`, is:
  `J.jVerdict q = (spaceOn J B R q).verdict J.slotSem`.
- A verbatim duplicate can be deleted: `Form.Joint.JInput.jholdsS_local` (Form.JointSlots) and
  `Form.Joint.JInput.jholdsS_congr_insts` (Form.Adequacy) have identical statements (`compare_unfolded`:
  same structure, definitionally equal).
- The decision procedures (`listedPossibleLf`/`possibleLf`, `…B_iff`, outcome assembly,
  soundness/completeness) could be parameterized by a stratum formula (`baseLf` / `potLf`) and a
  required-instance formula (`withinLf` / `withinKLf`). This is the largest piece of parallel code. I
  did not attempt it. The risk is that the demos rely on `decide` reducing these definitions, so
  parameterizing must keep them reducible.

**Could not:**
- **A stratum parameter alone is not enough.** `listedSpace` and `crSpace` differ in `within` (R), not
  just `base`. With R fixed to the essential set, the stratum is immaterial (`stratum_insensitive`); with
  R fixed to the read instances, changing the stratum still refuses `cIdle` (`CE22.idle_read_refused`).
- **The two standards cannot be merged.** They answer different inputs: the grid, and the release demos
  listed in §3.
- **The supply gates cannot be unified.** `Supplied` implies `NeededSupplied` and not conversely
  (`supply_needed_not_written`).
- **Representation independence cannot be lifted to the family.** `crAdequate_repackage` and
  `slotAdequacy_repackage` hold for Book I and fail for the listed instance. A generic version would need
  an R defined from the meaning of the constraint list, as `Essential` is, rather than from its syntax.

**Missing results I specify but did not prove:**
- (a) **Minimality of R.** For every R with `R s p → Essential s q p` and some essential p outside R,
  there is an input where (Potential, R) certifies a verdict that is not the supplied verdict, or one
  that Book I does not certify. The conjecture is that Essential is the least R for which
  `crAdequate_iff_on` holds universally.
- (b) **Generic procedure.** A version of `possibleB_iff` / `forcedB_iff` for `spaceOn` given decidable
  formulas for B and R, with `listedAdequacy` and `slotAdequacy` as instances.
- (c) **Generic verdict lemma.** `jVerdict_eq_on`: `J.jVerdict q = (spaceOn J B R q).verdict J.slotSem`
  for `Potential ⊆ B ⊆ Frame`. This is routine from `field_spaceOn` and `jVerdict_eq`.

## 6. Research memory (for the archivist; nothing was written)

Cards I read:
- `x8bjd7rp` (opportunity: “one reading-space theory over a stratum parameter”);
- `af3k9nqr` (finding: the potential stratum and essential instances);
- `x4c6qv8y` (reading spaces) and `cn79gemc` (`AgreeOn`) were seen in the listing only.

Suggested changes:
- **`x8bjd7rp` answers its own open question.** It asked: “Do crSpace and listedSpace differ only in
  their stratum, or also in their contract and constraint conditions?” Answer:
  - they differ in the contract condition (R), decisively;
  - they differ in the stratum (B), independently;
  - their constraint condition agrees on the stratum.

  The opportunity should be **refined**: one theory over **two** parameters (B, R), with the evidence
  `CE22.crAdequate_iff_on`, `CE22.listedSpace_agreeOn`, `CE22.crSpace_eq_spaceOn`,
  `CE22.idle_read_refused` and `CE22.packaged_potential_relative`. Its estimate of “24–30 parallel
  groups” overstates the duplication: much of `Form.JointSlots` is infrastructure that Book I imports
  and reuses rather than duplicates.
- **R042 in that card is confirmed.** `jholdsS_local` and `jholdsS_congr_insts` are a verbatim
  duplicate across `Form.JointSlots` and `Form.Adequacy`.
- These are provisional workspace results. They have had no independent review and no case-bank draws,
  so under the project rule they are not conclusions.

## 7. Lean written, and check results

- `ce22/Ce22Construction.lean`: **lean_check ok**. 14 declarations, no errors or warnings; axioms
  `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). Declarations: `WithinOn`, `spaceOn`,
  `essR`, `readR`, `crSpace_eq_spaceOn`, `listedSpace_agreeOn`, `base_frame`, `field_spaceOn`,
  `relative_cr_of_spaceOn`, `spaceOn_relative_of_repair`, `field_repair_on`, `crAdequate_iff_on`,
  `crAdequate_iff_listed'`, `crAdequate_iff_self`.
- `ce22/Ce22Separation.lean`: **lean_check ok** (check `79a7d4c1…`). No errors or warnings; same three
  axioms. Theorems: `idle_read_refused`, `packaged_potential_relative`. It reuses the release's
  `cIdle`, `idle_routes`, `packaging_listed`, `JpackT` and `Jpack`.

## 8. What I could not establish

- Whether the procedure layer can be parameterized while the demos keep reducing by `decide`. Not
  attempted.
- Minimality of the essential set as R (§5 (a)). It is stated in the docstring only for the stratum,
  and I have not proved it for R.
- No independent review and no case-bank evidence. Everything above is provisional at its stated scope.
