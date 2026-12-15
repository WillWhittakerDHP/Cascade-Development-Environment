# The joint branch of `Cascade.ask`: how it is built and where it is weak

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Targets: `Cascade.ask_sound_joint`,
`Cascade.ask_joint_answers_iff`, `Cascade.ask_joint_repackage` (all in `Cascade/Ask.lean`, lines 382–461).

## 0. How to read this, and the schema of `structure.json`

§1 is the summary. §2 explains what the theorems are about. §3 shows how they are built. §4 goes
through the targets one by one, and §5 covers the hypotheses. §6 lists what depends on the targets.
§7 is the critique. §8 has notes for each of the four readers. §9 gives the Lean I wrote and its
check result. §10 says what I could not establish.

`ce22/structure.json` (schema `CE22-structure-1`) is one JSON object:

| key | content |
|---|---|
| `nodes[]` | one per Lean declaration: `id` (fully qualified name), `kind`, `module`, `layer` (L0–L6, W), `role`, optional `line`, `gist` (statement in words), `doc` (docstring verdict), `note` |
| `edges[]` | `from`, `to`, `type`, `load_bearing` (bool), optional `note`. Types: `proof_uses` (the proof term of *from* cites *to*), `statement_mentions` (only the statement does), `field_of_registered_route` (*to* is the `agree` field of a route that the dispatcher reaches), `witnesses_necessity_of_hypothesis` (an adopted counterexample), `not_used` (a link a reader would expect that does **not** exist) |
| `layers`, `spines` | the layer legend; the three proof chains of §3 |
| `hypotheses[]` | each hypothesis of a target, whether it is necessary, and the witness |
| `findings[]`, `missing_results[]` | the claims of §7 with their status, and the results specified in §8.2 |
| `cone_sizes_transitive_uses`, `compiled_dependents`, `textual_dependents` | the measurements of §6 |
| `probes` | the Lean of §9: file, sha256, `lean_check` result, one line per theorem |
| `research_memory[]` | records in CascadeResearch that bear on this branch |

The edges are the ones that carry the proofs. They are not the full compiled graph, which §6 explains is
dominated by noise. Every `proof_uses` edge was read from compiled `value_refs` (`inspect_definition`)
or from the source text of the adopted release.

## 1. Summary

The three public theorems are thin. Their proofs are 1, 5 and 3 lines long, and all the mathematics is
two layers down: in `Cascade/Answer/Joint.lean`, which defines the two joint routes and states the
route-level theorems, and in `Form/JointPotential.lean`, which holds the completion-relative adequacy
analysis `slotAdequacy` and its theory. Between them sits one hub theorem, `Cascade.Answer.jointRoutes_reply`.
Its public form is `Cascade.ask_joint_reply`, which the commission does not name. Most findings follow
from this layout:

1. **Two spines, not one.** Soundness (`ask_sound_joint`) comes from the generic dispatcher. Any answer
   comes from a registered route, and each route carries its own agreement proof (`jointInquiry_agree`,
   `jointCompletionRelative_agree`). Soundness never uses the exactness theory. Exactness
   (`ask_joint_answers_iff`) and representation independence (`ask_joint_repackage`) both run through
   `jointRoutes_reply`. That theorem depends on one easily overlooked lemma: **`slotAdequacy_of_progress`**,
   which says the first route never answers where the second one would not. If someone changed the
   slot-free route without keeping that lemma, soundness would survive but exactness and repackaging
   would break.
2. **`ask_joint_repackage` states less than its docstring says.** The docstring promises "a refusal of
   the same kind, with the same culprits, contested answers and latitude as sets". The statement gives
   only `.kind` equality, and it gives it for the internal analysis `slotAdequacy`, not for the reply.
   The lemma it rests on, `Form.Joint.JInput.slotAdequacy_repackage`, already proves the full
   `RepackageAgree`. I proved the stronger statement at the entry in one line
   (`CE22.ask_joint_repackage_agree`, checked).
3. **The "correct" relation has a redundant conjunct.** `JointAdequate a v := JointCorrect a v ∧
   SuppliedRelative ∧ CRAdequate v`, and the first conjunct follows from the other two by
   `jVerdict_of_adequate` (`CE22.jointAdequate_iff`, checked). So what `ask_sound_joint` really
   certifies is: *the supplied meaning lies within its contracts wherever it matters, and every
   contract-respecting reading of the domain slots gives `v`*. That the answer is also the joint verdict
   under the supplied meanings follows from those two facts.

There are also a tooling hazard and a scope gap. The compiled dependency cone of `ask_sound_joint` has
4813 Cascade declarations, and 4772 of them come from `Cascade.ask` itself, meaning from the other 12
settings. Second, no theorem lifts supply-congruence or any notion of equivalent *questions* to the
entry (§7).

## 2. What the theorems are about (for the teacher)

A **joint question** `a : JointAsk` is a pair `⟨J, q⟩`:

- `J : Form.Joint.JInput` is an open presentation. It has descriptions and candidate referents, attributed
  reports with policies, typed accounts, a list of **constraints**, and supplied **meanings** for
  *domain slots* (named predicates such as "vents outdoors"), each with a **contract** that bounds what
  the meaning may be.
- `q : Form.Joint.JQ` is the question.

The **joint verdict** `J.jVerdict q` is the question's answer over all admissible completions under the
*supplied* meanings. The question is whether that verdict deserves to be called an **answer**. The
supplied meaning is one choice among those the contracts allow. An answer must survive every allowed
choice, but only where the choice matters. "Where it matters" has a precise meaning:

- The **potential-admission stratum** is the set of situations that satisfy every admissibility
  condition except the constraints, and that *some* reading of the slots admits.
- A slot instance `p` is **essential** at a situation `s` if two readings that differ only at `p` give
  `s` different contributions.
- A reading is **relative** (within contracts) if it respects every contract at every instance that is
  essential somewhere on the stratum.
- `SuppliedRelative`: the supplied meaning is itself relative.
- `CRAdequate v`: every relative reading gives verdict `v`.
- `JointAdequate a v` is the conjunction of `v = jVerdict`, `SuppliedRelative` and `CRAdequate v`. The
  first conjunct is redundant (§1.3).

Read one way, this means an answer is earned when the supplied meaning is legitimate and no other
legitimate meaning would change the answer. `SuppliedRelative` is not idle. If no reading is relative
(for example, a contract is empty at a needed instance), `CRAdequate v` holds vacuously for every `v`
(research record `r5sfsvk3`).

**`NeededSupplied`** is the gate. The declarations and question must be well formed. Every need that
comes from no slot (type content, role bindings, typing entries, judged *as written*) must be met. Every
**needed** instance, meaning one essential somewhere on the stratum, must have a meaning and a contract
that instantiate, with type content for what they read. Instances that are only written down, such as
the `T` in `T ∨ ¬T`, are never needed.

The three theorems then say:

- **`ask_sound_joint`**: if `ask` answers `v`, then `v` is adequate.
- **`ask_joint_answers_iff`**: `ask` answers if and only if the needed supplies are in place and some
  adequate verdict exists. "Missing supply" and "no adequate verdict" are therefore the only two ways
  to be refused after validation.
- **`ask_joint_repackage`**: rewriting the constraint list into an equivalent one changes no answer,
  provided well-formedness and the needs that come from no slot are unchanged. Equivalent means "holds
  together under every reading of the slots, at every situation meeting the other conditions"
  (`ConsEquiv`). The route that answers may change; the verdict may not.

A teaching example, all checked: the constraint lists `[A]` and `[A, T ∨ ¬T]` are equivalent.
`ask` answers both *determined yes*. The first is answered by `joint/progress` and the second by
`joint/completion-relative`, because it mentions a slot (`CE22.route_may_differ`). The lists `cJoined`
and `cMal` are also equivalent, but `cMal` adds `d5 ∨ ¬d5` for an undeclared description. The first is
answered *yes*; the second is refused as malformed (`CE22.ask_joint_repackage_needs_wf`). That is why
the well-formedness hypothesis is there.

## 3. Architecture

```
L1  ask_sound_joint ─────────► askWith_sound_joint                 ask_joint_answers_iff     ask_joint_repackage
         │(statement mentions Cascade.ask: 13 settings, 4772 decls)        │                         │
L2       └──────────────► Setting.askWith_sound ► dispatch_sound           │                         │
                                     │  dispatch_inherits + Route.sound    │                         │
L3                 ┌─────────────────┴───────────────┐            jointRoutes_answers_iff   jointRoutes_repackage
            jointInquiry_agree          jointCompletionRelative_agree     │      │                │       │
                   │                                  │      jointCompletionRelative_exact        │       │
                   │                                  │                   │      └──► jointRoutes_reply ◄─┘   (HUB;
                   │                                  │                   │            │      │        public: ask_joint_reply)
                   │                                  │                   │   jointExec_slotAdequacy  │
L4  progress_suppliedRelative,              slotAdequacy_sound     slotAdequacy_decides     │      slotAdequacy_repackage
    progress_crAdequate (via listed std)         │                   │           slotAdequacy_of_progress   │
                   │                       jVerdict_of_adequate   slotAdequacy_answers_iff        crSpace_agreeOn,
L5  progress_verdict_iff, progress_reaches       │                 exists_adequate_iff            needed_repackage,
    (Form.Progress); crAdequate_iff_listed  jVerdict_eq                                          essential_repackage,
    (Form.JointSlots ↔ JointPotential)           │                                                repackageAgree_of
L6                                   Cascade.Answer.Readings.Space (Relative, verdict, AgreeOn, invariance)
```

**Spine S (soundness).** `ask_sound_joint` → `askWith_sound_joint` → `Setting.askWith_sound
(S := Setting.joint)` → `dispatch_sound` → `dispatch_inherits` + `Route.sound` → the `agree` field of
whichever registered route answered:

- `jointInquiry_agree` uses `progress_verdict_iff`, `progress_reaches`, `progress_suppliedRelative`
  and `progress_crAdequate`. The last two go through the *listed* standard of `Form.JointSlots` and the
  conservativity theorem `crAdequate_iff_listed`.
- `jointCompletionRelative_agree` uses `slotAdequacy_sound`.

Nothing joint-specific is proved at the `ask` level; the generic layer does all the work. Soundness
therefore holds for every policy (`askWith_sound_joint`) and any route order.

**Spine E (exactness).** `ask_joint_answers_iff` → `jointRoutes_answers_iff`, which combines:

- `jointCompletionRelative_exact` (from `slotAdequacy_decides` and `jVerdict_of_adequate`);
- `jointRoutes_reply` (from `dispatch_inherits`, `jointExec_slotAdequacy` → `slotAdequacy_of_progress`,
  and `slotAdequacy_supplied`).

**Spine R (representation independence).** `ask_joint_repackage` → `jointRoutes_repackage`, which
combines:

- `slotAdequacy_repackage` (from `crSpace_agreeOn`, `needed_repackage`, `essential_repackage`,
  `suppliedRelative_repackage` and `repackageAgree_of`);
- `jointRoutes_reply`.

Spines E and R share `jointRoutes_reply`. Spine S does not touch it. I checked that soundness *can*
also be derived through the hub: `CE22.ask_sound_joint_via_reply` combines `ask_joint_reply` with
`slotAdequacy_sound`. So soundness has two independent proofs, and exactness has one.

## 4. The targets

### `Cascade.ask_sound_joint` (Ask.lean:382)

```lean
theorem ask_sound_joint {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : ask (.joint a) = .joint (.answered v r)) : JointAdequate a v := askWith_sound_joint h
```

- **Rests on:** spine S.
- **Does not rest on:** `NeededSupplied`, `slotAdequacy_decides`, or `slotAdequacy_of_progress`.
- **No docstring.** Most of its siblings in the Book I group have one; `ask_sound_relational` and the
  ones below it do.
- **Says less than is available.** An answered reply also certifies `NeededSupplied`, `CRInvariant`,
  `v = jVerdict`, and that the analysis returned `adequate v`. I collected all of these in
  `CE22.ask_joint_answered` (checked).

### `Cascade.ask_joint_answers_iff` (Ask.lean:430)

```lean
(∃ v r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v
```

- **Proof:** rewrite with `jointRoutes_answers_iff`, then unfold `ask` and `askWith` to `dispatch
  validateJoint jointRoutes`.
- **Rests on:** spine E.
- **Note:** it is a corollary of the sibling `ask_joint_reply` together with `slotAdequacy_decides`
  (`CE22.ask_joint_answers_iff_via_reply`, checked), but the library proves it by a separate unfolding.
  This is harmless duplication.
- **Docstring:** accurate.
- **"Exact" needs care.** It is exact *relative to* `NeededSupplied`, and `NeededSupplied` lets the
  other instances range over all valuations, not only contract-respecting ones. Two consequences,
  witnessed by `needed_not_contract_relative` and `conservative_unfaithful` in `Form/JointLimits.lean`:
  - an instance can be needed even though no contract-respecting reading lets it matter;
  - a supplied meaning can be refused as unfaithful although its verdict is every relative reading's.

  The theorem is exact; the *standard* is conservative.

### `Cascade.ask_joint_repackage` (Ask.lean:453)

Hypotheses:

- `h : J.ConsEquiv cs`
- `hwf : ({J with constraints := cs}).wf = J.wf`
- `hns : (…).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []`

Conclusion:

- (i) for every `v`, `⟨J', q⟩` is answered with `v` iff `⟨J, q⟩` is;
- (ii) `(J'.slotAdequacy q).kind = (J.slotAdequacy q).kind`.

- **Proof:** unfold `ask` to `dispatch`, then apply `jointRoutes_repackage`.
- **Rests on:** spine R.
- **The gap between docstring and statement (§1.2).** Conjunct (ii) is about the analysis, not the
  reply. A reader has to combine it with `ask_joint_reply` to learn anything about refusals.
  `jointAdequate_repackage` (Answer/Joint.lean:79) is cited next to this theorem in the module
  documentation but is **not used** by it. It is a separate, hypothesis-free statement about adequacy
  that does not involve `ask`.

## 5. Hypotheses and why they are there

| hypothesis | needed? | witness |
|---|---|---|
| `ConsEquiv` | it is the subject of the theorem | — |
| `hwf` | yes | `Form.JointPotentialDemo.malformed_written_form` (analysis level); `CE22.ask_joint_repackage_needs_wf` (entry level, checked) |
| `hns` | yes | `membership_written_form`, `role_written_form` (analysis level). The entry-level lift is not written (§8.2) |

Why they are needed: validation and `nonSlotNeeds` read the constraints *as written*. An idle conjunct
that cannot change any answer can still name an undeclared description, an uninterpreted membership, or
an unbound role. By contrast, slot needs are semantic (`needed_repackage`), so they need no hypothesis.

**Where the witnesses live.** The witnesses are in the file `Form/JointLimits.lean` but in the
namespace `Form.JointPotentialDemo`. A reader who opens `Form/JointPotentialDemo.lean` will not find
them.

## 6. What rests on the targets

- **Compiled dependents: none.** `trace_dependencies used_by`, transitive, returned `complete: true` and
  0 results for each of the three. They are leaves of the library.
- **Textual dependents:**
  - `Cascade/Public.lean:23`: the module doc cites `ask_joint_answers_iff`.
  - `clients/PublicClient.lean:19–21`: `#check` of all three, which serves as a public-API stability
    check.
  - `BOOK/OPERATIONS.md:55`: cites `ask_sound_joint`.
  - `BOOK/BookII.md:848–849`: lists the other two as "further declarations of this chapter, not cited
    above".
  - `BOOK/BookI.md:1766`: maps the route-level forms.
  - The `#guard`/`#eval` cases in `tests/CaseBank.lean` (about 60 `ask (.joint …)` evaluations) and in
    `Cascade/Answer/Examples.lean`. These are computational checks of outcomes, not uses of the theorems.
- **Research memory:**
  - `ksn8c2we` states the two exactness and repackaging theorems at the entry.
  - `t72pqxzb` (refined by `gktm4c9c`) covers representation independence and needed supply.
  - `af3k9nqr` covers the adequacy theory, under objection `b27te9rw`. The objection is about how the
    Book explains *essential* by analogy with §9.4 premises; no theorem changes.
  - `cn79gemc`, `r5sfsvk3`, and the opportunity `m8mktjz8` (cost).

**Measurement hazard for anyone using the dependency tools.** The transitive `uses` cone of
`ask_sound_joint` has 4813 own-library declarations, and `Cascade.ask` alone accounts for 4772. The
cause is that the statement mentions `ask`, and `ask` pattern-matches on all 13 settings (polar,
relational, stand-ins, …). The joint-specific cones are about 1.1k (`jointRoutes_answers_iff` 1094,
`jointRoutes_repackage` 1148). Anyone measuring what these theorems "depend on" must cut at
`Cascade.ask` and `askWith`, or measure the route-level forms instead.

## 7. Critique

| # | finding | severity | evidence |
|---|---|---|---|
| C1 | `ask_joint_repackage` exports `.kind` only; its docstring describes the content of `RepackageAgree`. Either the docstring should say "of the same kind (the same culprits etc. hold of the analyses, `slotAdequacy_repackage`)", or the statement should be strengthened. | moderate: a user relying on the docstring will look for a theorem that is not there | statement vs docstring; `CE22.ask_joint_repackage_agree` |
| C2 | `JointCorrect` is redundant inside `JointAdequate`. Harmless, but it obscures what adequacy demands. | low | `CE22.jointAdequate_iff` |
| C3 | Exactness depends on `slotAdequacy_of_progress`, which is a fact about two *procedures*, not about meaning. Nothing marks it as a load-bearing obligation for anyone changing `Form.Joint.JInput.progress`. | moderate (maintenance) | proof of `jointRoutes_reply` |
| C4 | Refusal content is not presentation-invariant as data. `jointSlotsDecline` renders `reprStr` of instance lists, and `RepackageAgree` compares them only as sets. Two equivalent presentations can therefore refuse with different strings. | low; not demonstrated (§10) | definitions |
| C5 | Scope of repackaging: only `constraints` vary. Two things are missing at the entry: invariance under equivalent *questions*, and the supply-congruence theorem `slotAdequacy_supply_congr`. | gap | search of `Cascade.Ask`, `Cascade.Answer.Joint` |
| C6 | The `hwf` and `hns` witnesses are named for `JointPotentialDemo` but live in `Form/JointLimits.lean`. | nuisance | source |
| C7 | `ask_sound_joint` has no docstring. | nuisance | source |

**Where the idea itself could be criticized.** `ConsEquiv` quantifies over *all* readings σ, not only
contract-respecting ones. Two lists that agree under every contract-respecting reading but disagree
under some reading the contracts forbid are therefore *not* covered. Whether `ask` treats them alike is
unknown from these theorems. This matches the conservativity in §4, where "needed" also ranges over all
valuations. The library's choice is principled, because it keeps "needed" independent of the contracts,
but an application whose equivalences hold only under its intended meanings gets no guarantee here.

## 8. Notes for each reader

### 8.1 Teacher

Teach in this order: §2's vocabulary, then spine S (soundness from route certificates), then the hub
`ask_joint_reply` (an answer is exactly `slotAdequacy = adequate v`), then exactness and repackaging as
corollaries. Use the two checked examples in §2. Don't present `JointCorrect` as a separate demand
(C2). When explaining "essential instance", note the open objection `b27te9rw`: it is the analogue of
a *relevant* premise in §9.4 under the natural reading, not of an *essential* one.

### 8.2 Formalizer: results to state and prove

1. **Done:** `CE22.ask_joint_repackage_agree` (full `RepackageAgree`, answered-iff, refused-iff). If
   adopted, put it in `Cascade/Ask.lean` next to `ask_joint_repackage`, or replace the second conjunct
   of that theorem.
2. **`ask_joint_supply_congr`** (specified, not written). For `J` and `ms`, `ks`, under the hypotheses
   of `Form.Joint.JInput.slotAdequacy_supply_congr` (`hwf`, `hm`, `hko`, `hk` at needed instances),
   conclude:
   `(∀ v, (∃ r, ask (.joint ⟨{J with meanings := ms, contracts := ks}, q⟩) = .joint (.answered v r)) ↔ (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r))) ∧ RepackageAgree …`.
   Proof plan: the same shape as `ask_joint_repackage_agree`, using `ask_joint_reply` and
   `RepackageAgree.adequate`.
3. **`ask_joint_repackage_needs_nonSlot`** (specified). The entry-level counterpart of
   `membership_written_form`: `(JPipeF cJoined).ConsEquiv cMem`, `(JPipeF cJoined).wf = (JPipeF cMem).wf`,
   `ask` answers the first *determined yes*, and never answers the second. Proof plan: as in
   `CE22.ask_joint_repackage_needs_wf`, plus a `decide` for the `wf` equality.
4. **Open:** a notion of equivalent joint *questions* and an invariance theorem for it. There is nothing
   in the library to build on directly. `jAnsS` would need to agree on the stratum.
5. **Optional:** a docstring for `ask_sound_joint`, and a mark in `Form.Joint.JInput.progress`'s module
   that `slotAdequacy_of_progress` must be kept.

### 8.3 Archivist

- `ksn8c2we` is accurate but repeats the docstring's slip: "the slot-adequacy analyses are of the same
  kind" is right, but it does not say this is about the analysis rather than the reply. A refinement
  could cite `ask_joint_reply` as the hub and record C1, C2 and C3. This commission files no records.
- Under `t72pqxzb`/`gktm4c9c`, record that the `written_form` witnesses live in `Form/JointLimits.lean`.
- The cone-size measurement in §6 is tool guidance worth keeping wherever dependency questions about
  `ask_*` theorems recur.

### 8.4 Investigator applying this

**To use it:**

- Build `⟨J, q⟩` and call `ask (.joint ⟨J, q⟩)`.
- On `.answered v r`, you hold `CE22.ask_joint_answered`: the answer is robust to every
  contract-respecting reading of the slots where they matter.
- On a refusal after validation, `ask_joint_reply` tells you the second declined entry is the analysis
  outcome: missing or unusable supply (named), unfaithful (culprit instances), or unresolved (contested
  answers and open instances). Each of these is actionable: supply a meaning or contract, fix the
  meaning, or tighten the contracts at the listed instances.

**Pitfalls:**

- (a) An unfaithful refusal may be conservative (§4).
- (b) Equivalences that hold only under your intended meanings are not covered (§7).
- (c) Idle conjuncts can still cause refusals through well-formedness or no-slot needs (§5).
- (d) Cost: the analysis expands the slot instances read under each reference assignment. That is
  exponential, with no allowance and no resource refusal (`m8mktjz8`), so a large slot vocabulary can
  make `ask` run arbitrarily long rather than refuse.
- (e) The `route` in a reply is not meaningful across presentations (`CE22.route_may_differ`).

## 9. Lean written

File `ce22/JointAsk.lean` (sha256 `de40add5c71bc5a8769e8bfdeac652469b334626f708cf2f207cccf4c92e0e35`).
It imports `Cascade.Ask` and `Form.JointLimits` and declares, in namespace `CE22`:

- `jointAdequate_iff`
- `ask_sound_joint_via_reply`
- `ask_joint_answered`
- `ask_joint_answers_iff_via_reply`
- `ask_joint_repackage_agree`
- `ask_joint_repackage_needs_wf`
- `route_may_differ`

**`lean_check` result:** `ok: true`, exit 0, no diagnostics. The admission audit found no `sorryAx` and
only the axioms `propext`, `Classical.choice` and `Quot.sound`. It audited 21 declarations, which
includes auxiliaries. The foundation is the cached build `1.0.1+lean4.36.0-1657eb89fad5eb75`, which was
not re-checked. This is a fresh elaboration, not a kernel replay: I did not run `lean_verify`.

## 10. What I could not establish

- **C4.** I did not produce two equivalent presentations whose refusals differ as data, for example by
  list order inside the decline string. The claim rests on the definitions only.
- **Necessity of `hns` at the entry.** Only the analysis-level witnesses exist. §8.2(3) specifies the
  entry-level form, but I did not write it.
- **The objection in §7.** I did not settle whether a contract-relative notion of `ConsEquiv` would
  still support repackaging, or find a counterexample.
- **Edge completeness.** The edges in `structure.json` are those of the proof chains I read. I did not
  check them against the full compiled graph below L4. The transitive `uses` listing was truncated at
  1000 of 4813 entries, and I used only its counts and spot checks.
- **Review.** No independent review or case-bank examination was done; the commission excluded bank
  writes. Every conclusion here is provisional under the guidance's rule on conclusions.
