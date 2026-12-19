# Cascade · Destination for mathematical memory and research

**The environment bears the cost of maintaining mathematical coherence so that investigators are free to investigate.**

**The infrastructure that organizes, examines and exposes the mathematics is mechanical wherever possible.** Statement extraction, classification, dependency analysis, ranking, navigation, search indexes, refresh, currency and invalidation are covered by this. So are the Architect's and Lexicographer's inventories and opening leads, and the landscape and development views. These make no model calls and depend on no separately maintained description of the mathematics. They are generated from the Lean, the existing primitive glosses, the mathematical organization of the corpus and mechanically extracted relationships. Mathematical judgment is untouched by this: interpreting a question, recognizing an analogy, examining a lead and deciding what follows belong to the agents doing the investigation. The infrastructure prepares and exposes the material. The agents reason about it.

**No declaration is created merely to record a relationship to existing mathematics.** Relationships come in three kinds, each kept in one place:

| Kind | Where it lives |
| --- | --- |
| **Mathematical:** distinct mathematical content, such as a construction, a theorem nobody has stated, a translation between genuinely distinct formulations, or a useful corollary | Lean, at its home |
| **Evidential or referential:** a case's evidence and its application, a literature correspondence, a review, a Laboratory result, provenance | The appropriate external store (case bank, Library, review store, Laboratory, conversion records), citing declarations by name and statement digest |
| **Mechanically derivable:** dependencies, instantiations, what a settled `Wanted` discharges, groupings, counts, presentations | Generated when needed from what exists. Never maintained as a declaration or record. |

External stores reference and contextualize the mathematics. They don't generate duplicate mathematics. Generated views expose relationships. They don't create maintained material to represent them. Useful corollaries and specialized formulations remain good library design when they give real mathematical utility, such as a form callers need or a statement a reader would look for. The aim is to remove duplication, not to forbid them.

The shared resolver follows a citation from its original name and digest through the verified migrations in §12. A generalization can require specific arguments to recover the original result. Provenance and exposure follow that link even when validation cannot. Earlier validation is never inherited by changed mathematics. A review, an examination or a conclusion stands at the statement digest it examined, and where the digest has changed it is shown as resting on the earlier mathematics.

This is the working design for a research system whose maintained object is the mathematics itself. An investigator should be able to take an actual situation, identify what the evidence warrants, choose a useful next inquiry, and revise the answer when its grounds change. A successor should be able to repeat the reasoning and explain its limits.

Lean is the sole maintained source of Cascade's mathematical content. The adopted foundation and the maintained research corpus form one coherent, searchable environment, and each keeps its own standing. Cards, accounts, readings, teaching material and the Atlas are generated from the Lean, the case bank and the evidence stores. They are disposable and reproducible. Nobody edits them as a source, and none of them is cited as mathematical warrant. Authored cards and accounts cease to exist as an independent store.

**Status.** Will approved this destination, the implementation sequence and the decisions in [DECISIONS.md](DECISIONS.md) on 17 December 2026. The design itself confers no operating authority. Will decides production cutover, the freezing and removal of the inherited store, and the adoption of editions (§14), each separately.

## 1. What the environment must support

Maintain coherent developments that someone can use to answer a question. Give each construction one maintained definition where the mathematics permits it, and give each declaration one home. Make every claim's grounds checkable at the point of use. Keep open statements, limits, witnesses and alternative proofs beside the results they qualify. Generate every reading, coverage report and work list from the maintained sources.

Judge the design by three things: what a reader can reason through, what can be withdrawn without losing independent grounds, and what can disappear from current use without loss. Keep recovery verified and checks bounded. Storage, packaging, APIs, indexes and algorithms are engineering choices within those requirements. The agent's container is disposable, and computation on the corpus belongs on the server. A fresh agent must be able to find the exact inputs, resume a pending edit and check what another agent actually verified.

## 2. A worked inquiry

A buyer asks whether a shower can be ruled out as the source of a ceiling stain. It ran briefly with no one standing in it, and the observer saw no fresh moisture below. The buyer is deciding whether to arrange a follow-up.

> During the brief unloaded test we saw no fresh moisture in the area we watched. If observation was continuous and would have detected fresh moisture there, we can rule out an explanation that entails detectable moisture in that place during that test. A leak that needs weight on the base or takes longer to appear remains possible. A comparison under ordinary use could narrow the inquiry. Attributing the old stain to a particular source requires further evidence.

Strict exclusion requires a guarantee of detection under the stated conditions. If detection was merely likely, keep the inference qualified. Keep the report separate from inferences about visibility, the presence of water and its cause. The stain, the first test, later moisture and the arrival of a report can belong to different times.

### Six questions for a useful answer

1. What decision does the answer serve, and what would an error cost?
2. What exactly are we asking, about which thing and at what time?
3. What was given or observed, by what means and under which conditions?
4. Which premises connect the evidence to the conclusion, and which have independent grounds?
5. What still fits, and which observation could distinguish the remaining possibilities?
6. If a ground disappears, which conclusions must change and which retain sufficient support?

### Where each part of the answer comes from

No authored account sits between the inquiry and its grounds. Each part of the answer comes from one of four places.

| Part of the answer | Source | What a reader sees |
| --- | --- | --- |
| Ruling out an explanation, given guaranteed detection | A theorem about exclusion over the admitted situations (`Cascade.Support.Excludes`), with detection as an explicit hypothesis | The statement, its hypotheses, and what it rests on |
| "A loaded leak remains possible" | A limit: a witness that satisfies every premise of the unloaded test and still leaks under load | The witness and the hypothesis it shows cannot be dropped |
| "Merely likely" detection keeps the inference qualified | A limit on the strict form without the guarantee, and a separate result for the qualified form, if one exists | Both statements side by side, generated |
| Which conclusions fall when visibility is withdrawn | A surviving sufficient ground under upward closure (`survives_of_ground`). The converse also needs minimal-ground completeness (`mem_iff_ground_sub`) | Which grounds survive, and whether the available criterion decides the result |
| That this shower, this test and this observer satisfy those hypotheses | The case bank: the situation, its evidence, and its entry citing the declarations whose hypotheses state the modelling premises | The case, its evidence for each premise and its exposure, kept apart from the theorems |
| The decision the answer serves and the cost of error | The commission or the person asking | Not maintained mathematics |

<a name="the-practical-check-for-phase-d-and-worked-inquiries"></a>

Vary one factor at a time where it can change the reasoning. Each variation is answered from maintained sources.

| Variation | What to check | Where the answer comes from |
| --- | --- | --- |
| Ask only what the observer saw | The report answers the narrower question. The old stain's cause remains open. | A narrower question resolved by the same observation (`Cascade.Observation.Resolves`) |
| Observe fresh moisture during a comparable loaded test | A wholly inactive explanation leaves the new moisture unexplained. The initial report stands. The component and the old cause remain open. | An update of the admitted family; the earlier exclusion is preserved |
| Withdraw visibility during the first test | Reopen exclusions that lose their last sufficient ground. Preserve the report and independently supported conclusions. | The survival criterion over the remaining grounds |
| Allow an additional or simultaneous source | Revisit uniqueness and arguments that require an exhaustive list. Preserve any valid local exclusion. | A result whose hypothesis is exhaustiveness, and its limit without it |
| Give the instrument a detection threshold | Preserve the raw reading. Recompute whether a negative reading allows smaller quantities. | The four readings and the licence for passing between them (§3) |
| Change the decision from a follow-up to removing tile | Reassess how much localization the action requires. The same evidence and model warrant the same factual conclusions. | Unchanged theorems; a different question resolved |

A proof dependency shows one route. Losing that route leaves open whether another ground suffices. Show the surviving support, or the result and completeness assumptions that justify ruling out every support. Where the sources stop, the view exposes the known gap and the investigator explains what remains open.

The present `Corpus.Withdrawal.Stain` is a finite model. `withdraw_nextDay` separates retaining one particular answer from retaining some answer. Adding a loaded observation, changing the meter's interpretation or admitting simultaneous sources may require a different model. A reader who can identify that boundary has recovered something important.

### Three distinct failures

Check inference in Lean under the actual assumptions. Check interpretation by examining whether the application's premises hold of the house: visibility, duration, detection, loading and the possible sources. That is case-bank work. Seek field judgment on consequential premises and keep applications conditional while those premises are open. Check implementation in the Laboratory against a small case with a known result. A checked inference and a faithful interpretation still leave room for an implementation error.

## 3. The maintained mathematics

| Standing | What it holds | Who changes it |
| --- | --- | --- |
| **Foundation** | The adopted, versioned release of Cascade | Will adopts. Adoption has its own release procedure. |
| **Corpus** | Maintained research Lean in one coherent build against the foundation. One home per declaration. No `sorry`, no axioms beyond the standard three. | Contributions through recoverable revisions; integrity checked mechanically (§6) |
| **Experiment** | Workspaces and their branches: competing constructions, unfinished proofs, `sorry`, scratch | Anyone working there. Not maintained, but recoverable. |

The foundation and the corpus are indexed, searched and generated together. Every view shows each declaration's standing.

**Foundation and corpus are transitional.** They name two physical bodies only until the unifying edition (§14). After it there is one source tree in `WillWhittakerDHP/Cascade`. An *edition* is an adopted, immutable revision of it, and the *current mathematics* is `main`. A declaration's standing is then computed against the last edition (in it and unchanged, in it and changed since, or added since). It is never encoded in the declaration's location or name.

### What the corpus contains

| Object | Lean form | Example |
| --- | --- | --- |
| Definition or construction | `def`, `structure`, `inductive`, `class`, `instance` | `Cascade.Support.Excludes` |
| Established result | `theorem` with no `sorry` | `survives_of_ground` |
| Conditional result | `theorem` with the unsettled statement as an explicit hypothesis. Established, and usable wherever the hypothesis is supplied. | `theorem t (h : S.statement) : …` |
| Open statement (conjecture, question, existence question, unresolved specification, obligation a development needs) | A named constant of type `Cascade.Wanted` (§9). Discoverable by type, assumable by name, resolved by an ordinary theorem. `proof_wanted`, `sorry` and other scaffolding are free to use during development in workspaces; they are not maintained mathematics. | `def strictSquare : Wanted := ⟨∀ n, 2 ≤ n → n < n * n⟩` |
| Limit | A theorem whose conclusion denies a weakened statement or separates two properties | `¬ ∀ n : ℕ, n < n * n` |
| Witness | The construction a limit uses. Any existing construction can serve. | The one-point carrier |
| Model | A construction representing a kind of situation, with modelling premises as hypotheses of what is proved about it. Written as mathematics, with no reference to any case. The case bank cites it. | A series-path supply model |
| Interpretation | A short docstring on a primitive symbol or a modelling convention, only where needed (below) | "`physical`: the value of the quantity in the world at the occasion" |

Nothing else is maintained as mathematics. Informal arguments, historical explanations, motivation, analogies, failed approaches and questions that cannot yet be stated live in returns, workspaces, commission materials and planning discussions. They stay there, recoverable and searchable as history.

### What is not maintained mathematics, and where it lives

| Content | Home | Status |
| --- | --- | --- |
| Correspondence between a model and a situation | The case bank (the situation, its evidence and its entry citing declarations by name and digest) | Modelling premises are hypotheses; whether they hold is evidence |
| Evidence that a model is adequate for a class of situations | Case-bank draws and sealed examinations | Evidential, never mathematical |
| Computational behaviour and implementation trials | The Laboratory, with receipts | Evidential |
| Outside mathematics and its correspondence to ours | The Library, whose records cite existing declarations by name and digest. A bridge in Lean exists only where it establishes a substantive relationship between genuinely distinct formulations. | Literature; correspondence by reference; checked bridges where needed |
| Reviews, dissent and their answers | The review store, keyed to declaration digests (§9) | Evidence about the mathematics |
| Exploratory thought, including questions that cannot yet be stated | Returns, workspaces, commission materials | History, recoverable |
| Decisions about purpose, cost, naming and adoption | Will's decisions, recorded in Git with the change they govern | Not mathematics |

### Interpretation and the significance of a distinction

The governing principle: the mathematical significance of a distinction is recoverable from what becomes possible or impossible to establish when the distinction is introduced, removed or changed.

That principle reaches much further than authored prose ever did. Take the four readings: declared value, value in use, physical value and indication.

- **Can the physical reading differ from the indication?** That's a separating witness: two situations equal in indication, different in physical value.
- **Can the physical value be recovered from the indication alone?** That's whether the physical value factors through the indication. In Cascade this is `Resolves`, kernel inclusion: a question is resolved by an observation exactly when it factors through it. The answer is a theorem or a limit.
- **What calibration condition permits recovery?** That's a conditional theorem: the calibration premise as a hypothesis, recovery as the conclusion.
- **What happens when calibration is withdrawn?** That's the limit of that theorem without its hypothesis, with its witness.
- **Can two situations agree on every available observation and differ in the physical value?** That's non-resolution, witnessed.

Cascade's own mathematics of question relevance is the mathematics of a distinction's significance. A distinction matters to a question exactly when the question does not factor through forgetting it. So the significance of Cascade's own constructions can be established with Cascade's own tools.

Consolidation uses the converse: a distinction on which no question depends, that no witness separates and that no application uses, has no recoverable significance. It is a candidate for removal (§12).

**What stays irreducibly authored** is narrower than the principle might suggest, but not empty.

1. **Reference of primitive symbols.** Lean fixes how `physical` and `indication` behave. It cannot fix that one of them denotes the quantity in the world and the other the instrument's report. The mathematics of the four readings is symmetric in places where the world is not. A theorem can show that declared value and value in use must be distinguished. Only reference says which of them a regulation fixes and which an inspector reads. One gloss per primitive symbol that faces the world supplies this, and every derived definition inherits its meaning through its definition. Interpretation is assigned to the primitives (the signature), as in model theory, not to the corpus. The authored residue is therefore bounded by the number of primitives, not by the number of results.
2. **Modelling conventions.** These are choices about which features of the world are represented as the same: what counts as one occasion, what counts as one subject. They are also stated once, at the primitive they govern.
3. **Terminology.** The name and a one-line reading, where the name alone misleads.

Nothing else needs authoring. A theorem's meaning is its statement. Its reading is never authored, and no reading is part of the infrastructure. An agent can explain a statement when a reader wants an explanation (§6). Proof comments that help someone follow a difficult proof are ordinary Lean craft, not maintained mathematical information. A definition's justification is the set of results it makes possible or impossible, and those are generated. Docstrings do not carry arguments, history or claims beyond the statement. The existing population of `account.md` files does not migrate into Lean comments. Their mathematical content goes into declarations, and the rest goes to the frozen history (§7).

**Modelling correspondence admits mathematical treatment, up to a point.** Three parts of it are mathematics:

- **Premises as hypotheses.** Each modelling premise appears in the mathematical statement or model definition. The bank entry identifies the premises used in a particular application. Whether the hypothesis holds of the house is evidence, and the case bank holds it.
- **Robustness under refinement.** Re-grain availability, the test you already use that what we model is real, is a theorem about a family of models: a conclusion is robust when it holds of every refinement compatible with the premises. Robustness, and its limits, are proved, not asserted.
- **Correspondence between models.** A coarse model is justified relative to a richer one by a map that commutes with the questions asked. Proving that commutation is mathematics.

What remains outside is adequacy to the world: that the richer model, or the premises, hold of an actual situation. That is evidence, gathered and examined in the case bank, and never proved. The design keeps the line in every view.

**The case bank refers to the mathematics, never the reverse.** The corpus holds mathematics. The case bank holds everything about the world: empirical evidence, the correspondence between a situation and a model, assessments of whether premises hold, applications, and conclusions about the world. The relationship is recorded once, in the bank. A bank entry cites the declarations it relies on by name and statement digest. It says which of their hypotheses the situation's evidence is taken to satisfy, which evidence that is, and which hypotheses are open. No declaration, docstring or gloss refers to a case, restates a case's facts, or says that a premise holds.

Applying existing mathematics to another case is not new mathematics because the case differs, so it adds nothing to Lean. New declarations are warranted only by distinct mathematical content, such as a construction, a theorem nobody has stated, or a model whose properties have to be proved. Such content is written as mathematics, generally enough to be reused, with no reference to the case that prompted it. If it was built from a case, the bank records that, which is the existing exposure rule for a witness built from a case. Lean keeps only the mathematically necessary abstraction. The case's identity, its particular values and its empirical details stay in the bank. A per-case restatement of an existing theorem is a duplicate, and consolidation removes it.

Bank entries cite a declaration by name and digest, and nothing rewrites them. Lookup, exposure and draw eligibility use the same resolver (§12), including for historical card references. An ambiguous match stays visible as unresolved and never makes a previously exposed family independent. A changed statement digest shows the entry as citing mathematics that has since changed, just as a review is shown as outrun. Generated views show the relationship in both directions: a case's mathematics from the bank entry, and a declaration's applications by an access-controlled query of the bank. The reverse direction is computed at read time, so no second reference is maintained. Applications show which premises are hypotheses and which case supplies them. Robustness results show which refinements they quantify over. Nothing a generated view displays turns a consequence of a model into a claim about its adequacy.

### Homes and organization

Identify objects before assigning homes. Determine whether nearby constructions are copies, equivalent under a translation, specializations, generalizations or genuinely distinct. Determine their hypotheses and actual users. Each declaration has one home: one module, in a module tree organized by mathematics. Module paths are mathematical names, not commission, Book, recovery or version labels. Generated presentations may group the same declarations in other ways (§11) without moving them.

A development earns its place through a distinct construction, method, family or consequential distinction. A general result absorbs its special cases when readers can still recover them through generated views. A theorem connecting two developments belongs to the treatment of that relationship. When two developments need the same mathematics, it is stated once and imported.

## 4. What users retrieve

Every view is generated. Each one says what it was generated from: the corpus revision, the foundation build and the generator version. It distinguishes the kinds of connection it displays.

| Connection | Source | Shown as |
| --- | --- | --- |
| Actual dependency | Statement and proof references in the compiled environment | "rests on", "used by"; statement and proof dependencies kept separate |
| Shared construction | Declarations whose statements mention the same constants | "about the same objects" |
| Equivalence, specialization, generalization | Proved theorems connecting them | The connecting theorem |
| Structural similarity | The structural finder, the sweep and statement-pattern search over our own mathematics | Labelled as a lead, never as a relationship |
| Application | Case-bank entries citing declarations, read by an access-controlled query | The case, which premises its evidence is taken to satisfy, its exposure, shown only as the bank's rules allow the reader |
| External correspondence | Library records citing declarations, and formal bridges where one was warranted | The cited declaration or the bridge, with its fidelity review |

| View | What it shows |
| --- | --- |
| Declaration | Statement, standing, hypotheses (including assumed open statements), dependencies, users, limits on its hypotheses, reviews at the current digest, applications |
| Development | The declarations of one or more modules in reading order: definitions, results, limits and witnesses, open statements, glosses |
| Open statements | Every `Wanted` with its resolution state, partial resolutions, the conditional results that assume it, and what it would unlock (§9) |
| Scope and obstruction | For a result: its limits. For a witness: everything it defeats or separates. For an obstruction: its instances (§10). |
| Questions and applications | For a question type: the results that resolve it, and the cases where it has been applied |
| Change | What a changed definition, withdrawn hypothesis or settled statement reaches |
| Lists | Open statements, undeclared glosses, unreviewed digests, structural leads, results available for adoption |
| Explanation | Prose produced for a reader (the Teacher, lessons, the Atlas). Its mathematical claims are traceable to declarations, gaps are discoverable, and it is regenerated, never edited (§6). |

**Last coherent edition.** Every view is published as an edition pinned to its inputs. When a build fails or a generator fails, readers keep the last coherent edition, and it is marked stale with the reason and the first failing module. Material whose module does not compile is listed as such, with its error. It never silently disappears from a view.

**Finding mathematics without knowing its name.** Search covers declaration names, statement shapes (the structural finder and pattern search over our own compiled mathematics, alongside Mathlib search), and ranked word search over declaration names split into words, glosses, docstrings and the names of the constants a statement mentions. Hits point to declarations. Retrieval is mechanical: there are no model-written readings or embeddings in the search path. An agent asking in ordinary language translates its own question, with the landscape's glossary and central constructions in front of it (below). A separate historical search over returns and commission materials finds earlier exploratory thought. It runs only when someone invokes it, labels every result as history, never answers a search for established mathematics, and nothing is retrieved into a fresh investigator's context automatically. Access is unchanged by the search: sealed material stays sealed and exposure is recorded. A successor investigation never receives its own predecessors' lead openings, whether it searches itself or asks a specialist to. Will, the commissioning companion where relevant, and authorized recovery and preservation work keep access to them. An unrelated inquiry may search history under the existing access, independence and exposure rules.

**One current population.** The canonical searches read one population: the adopted foundation build and the corpus at its current revision on `main`. After the unifying edition it is `main` at its current revision, with each declaration's standing against the last edition (§14). These are `search_theorems`, `existing`, the structural finder, the sweep and pattern search. A declaration appears there once, at its home. Every answer names its population, the corpus revision, the foundation build, the time it was generated, and whether it is current (§6). It also states its coverage limits: units that didn't compile, with their first error, and anything deliberately left out, counted. An empty answer says only what that population holds.

Two other populations stay reachable on deliberate request and never mix into ordinary results:

- **Mathematics under active investigation.** This means the Lean in a commission's corpus revision or workspace. A caller names it (`existing` with `file`, or a population parameter naming the workspace or revision). The answer compares it against the canonical population and labels each hit by population. Nothing in an unmerged revision is offered to anyone who didn't ask for it. **Naming a workspace or revision confers no access to it.** The tool reads it only where the caller could already read it under the existing rules: its own commission's workspaces, its own, or ones it has been granted. Otherwise it refuses, saying that access, not existence, is the reason. The commission, participant and exposure rules apply to what a named population returns, exactly as to the files themselves, including the case-bank protections below.
- **Historical Lean.** This means commission files at their pinned commits, which the experimental index holds today. It serves the deliberate historical search above, recovery and conversion. Per-commit copies of the same file never appear in ordinary searches or sweeps, because a file seen at four commits isn't four results.

### Orientation: progressive disclosure

Searching helps someone who knows what to look for. Orientation gives the broader familiarity from which questions, connections and conjectures arise. It is provided by four levels of the same generated material, read through ordinary tools. None of them is a separate store or a description maintained beside the Lean.

| Level | What it shows | Read through |
| --- | --- | --- |
| 1 · Landscape, compact | Each development (a module subtree of the corpus as CE-38 organizes it): its name, counts of definitions, theorems, conditional results, open statements and limits, the names of its central constructions, its strongest links to other developments, and the glossary of primitive glosses as name and one line | `landscape` |
| 1 · Landscape, extended | Adds the signatures of the central constructions and every cross-development link with its edge counts | `landscape(detail="extended")` |
| 2 · Development | Every definition's signature. Headline statements in full: those used outside the development, those nothing inside uses, every limit with its witness and every `Wanted`. Other lemmas by name, grouped by the definition they concern. Related developments. All within a size budget. | `development(name)`, with `detail="full"` or a single group for the rest |
| 3 · Declaration | The declaration view (statement, standing, hypotheses including assumed `Wanted`, dependencies, users, limits, reviews at the current digest, applications as below) | `inspect_definition` |
| 4 · Lean | Source, proofs, detailed dependencies, verification | `source_read`, `trace_dependencies`, `inspect_proof_goals`, `lean_check` |

**Everything shown is extracted.** Central constructions are the definitions most referred to within a development. Links are compiled dependency edges between developments, counted. Headline statements are chosen by use, not by anyone's opinion. Standing (definition, theorem, conditional on named `Wanted`, limit with its witness, open) and hypotheses are shown wherever a statement is. Declarations in non-mathematical roles (clients, controls, tests, benchmarks, operations code) are counted in one line, not listed. A declaration view gives the exact statement and hypotheses without loading the proof. Every rendering states its population, revision, build and currency (§6), and how much it left out.

**Sizes are set by measurement.** Estimates from the current index and the two maintained subjects put the compact landscape at about 3,000–5,000 tokens and the extended landscape at about 8,000–15,000. The default development view is budgeted at about 8,000 tokens, against roughly 25,000 for today's full withdrawal view. These are estimates. CE-39 generates both landscapes and representative development views on the reorganized corpus, measures them, and sets the budgets and what is delivered automatically from those measurements.

**Delivery.** The compact landscape is handed to each commission lead when the commission starts, through the same mechanism as the opening leads (§5). It isn't repeated:

- a follow-up assignment, or a later session of the same participant in the same commission, receives the landscape only if its revision changed since the last delivery, and then only the developments that changed;
- workers a lead or specialist dispatches don't receive the general landscape automatically. A dispatching agent passes the scope that matters, and any agent can call `landscape` or `development` itself. This rule concerns the general landscape only. It doesn't affect the Architect's or Lexicographer's role-specific opening leads (§5), which are delivered for each new assignment scope;
- the commissioning companion calls the tools when a conversation needs them (it isn't dispatched, so nothing arrives unasked).

Nobody is required to read, use or acknowledge any of it.

**Ordinary-language questions** need no translation layer. The agent reads the compact landscape, sees which developments and constructions its question touches, and searches or navigates from there, with ranked word search over names, glosses and docstrings to help. If mechanical orientation and retrieval prove insufficient, the specific deficiency is identified and reported for a separate decision. First, better organization, ranking, terminology or navigation are investigated as remedies. Model-written readings and embeddings are outside the authorized scope.

**Case-bank protections hold through orientation and retrieval**, and they are simple, because the corpus contains no reference to any case (§3):

- the corpus, its views and its raw Lean reveal nothing about cases. Nothing in them needs filtering, and reading a Lean file can't expose a case;
- a declaration's applications come only from an access-controlled query of the bank, under the bank's existing rules for the requesting commission and participant. That covers `inspect_definition`, the declaration and scope views, and anything else that shows them. A family held in an open draw, reserved, under sealed examination or excluded for the requester as a holdout is withheld, with a notice, and what is shown is recorded as exposure, exactly as `bank_find` records a reading;
- the landscape and development views carry at most a count of applications per declaration or development, with no identifiers;
- a construction built from a case carries no reference to it. The bank records that it was built from the case, which keeps the existing rule that such a case is never independent evidence for it.

## 5. How an investigation should feel

Will chooses the phenomenon, intended use, resource limits and consequential tradeoffs. The lead keeps the question in view and decides how much investigation it warrants. Investigators think, speculate and write freely. The environment remembers their mathematics. No investigator maintains an explanatory account.

| Phase | Responsibility | Where the work goes |
| --- | --- | --- |
| A · Accumulation | Speculate, experiment, question a formulation, pursue an analogy, find that something cannot yet be stated | Whatever mathematics it established or precisely stated, through a corpus revision. Everything else stays in the return. |
| B · Batching | Reconcile and compose mathematics against the existing corpus. Compare rival constructions and establish the content of proposed distinctions. | Developed results, settled rivals, limits and witnesses at their homes |
| C · Consolidating | Maintain and compress: vocabulary, equivalences, redundant hypotheses, duplicate constructions, shared witnesses, consequences of changed definitions | A smaller or better organized corpus where the mathematics permits |
| D · Deploying | Work an actual inquiry with the corpus, generated views, case bank and Laboratory. Keep formal consequence apart from application to a situation. | Case-bank entries citing the declarations used. Distinct mathematical content, if any, goes into the corpus the same route as A's, with no reference to the case. |

**Contributing.** A mathematical contribution reaches the corpus through a revision of the affected modules in the commission's workspace. The contributor writes the declarations at their home. No specialist is required for an ordinary contribution. The revision machinery computes what a change reaches, shows any broken consumers and checks the result, so no investigator has to perform a prescribed search before changing something. Specialists are invitations, called when they would help: the Formalizer develops, the Archivist recovers existing results and finds homes, the Critic reviews, the Lexicographer keeps the vocabulary of the formalized mathematics and consolidates equivalent mathematics, executing that consolidation directly. The consolidation itself is not optional: equivalent definitions become one construction under one name, dependents migrate, duplicates are deleted, and a technical distinction survives as cases of one construction. An investigator who can do that directly is free to, within the revision. "Not yet recordable" is a complete and successful result. Asking a specialist never obliges it to produce an artifact.

**Returns.** A return may preserve exploratory thinking that has no place in the corpus. Nobody is obliged to produce an exhaustive archive of observations, arguments or abandoned approaches. Returns are never the established account of a subject. Historical thought carries no maintenance, reconciliation or completeness requirement.

**Responsibilities stay distinct.** An author cannot independently review their own contribution. The lead settles choices within the commission's revision. Bringing a revision into the corpus on `main` follows the existing merge authority. Mathematical disagreements stay visible as reviews keyed to the declarations they concern. The existing special arrangements keep their established scope and are not extended by this design. In Phase C, a consequential replacement may be prepared for an independent jury where one is wanted, and the Archivist applies exactly the settled portions of such a replacement. Ordinary contributions need neither.

<a name="11-phase-c-takes-up-a-subject"></a>

**Revisions.** Substantive edits happen in a recoverable, isolated revision of corpus modules: the modules as they stood at its base, the edits, who made them, what the lead has settled and notes of unfinished work. A successor recovers the exact revision, unpublished changes including new files, broken uses and late returns from persistent sources. Concurrent revisions of the same modules are reconciled when they are integrated, and a conflict that needs judgment goes back to the leads concerned. Checkpoint substantive work to a verified remote.

**Operational safeguards are not investigative governance.** The compaction stop, with one Archivist PRESERVE pass that recovers interrupted work, stays as it is. So do the commission identity rules and the release boundaries. These protect work and infrastructure. They don't direct the mathematics.

**What keeps the arrangement honest** is mechanism, not instruction (§6): the corpus check, the digest-keyed reviews, the generated views and the structural finder. Investigators are not given checklists, compulsory searches or reporting ceremonies.

**Opening leads for the Architect and the Lexicographer.** Telling a specialist that search tools exist hasn't been enough: in the period from 9 December (when call recording began) to 17 December, no sweep candidate was marked, and pattern and related search were called about forty times. So when the Architect or the Lexicographer starts an assignment, it is handed a concise, current, mechanically generated set of leads for its scope. The scope is the modules, revision or declarations the assignment names, or the whole corpus when none is named. The set is short, ranked, and stamped with its population and currency. The lead kinds are:

- **Architect:** identity and equivalence families touching the scope that are still unconsolidated, generalizations and special cases, unused explicit hypotheses, statements Mathlib may already have, units in the scope that don't compile, and (once modules are organized by mathematics) imports the scope doesn't need.
- **Lexicographer:** families whose members carry different names, names and module paths in the scope that carry commission, recovery, role or version labels, departures from the corpus naming conventions, and retired names still present anywhere in the active scope.

The set is generated mechanically by the infrastructure, with no model calls, and delivered with the dispatch, so the specialist reads it without having to ask for it. Subject to independent-reading restrictions, opening leads are delivered for each genuinely new assignment scope, whoever dispatches the specialist, a lead or another specialist included: the rule that withholds the general landscape from dispatched workers doesn't apply to them. They aren't repeated unnecessarily. Delivery is keyed to commission, participant, scope and index revision, so a follow-up assignment on a scope the same participant already received gets only what changed since, or a line saying nothing has. A new or wider scope gets the leads for what it adds. The specialist decides what to examine, in what order and how deeply, or whether to set the set aside for the question in hand. Nothing about the leads is owed: no marks, no coverage, no report. `sweep_mark` stays available for anyone who wants a judged lead not offered again. A lead is never a finding.

**Deliver at the point of use.** Give the smallest sufficient answer first. On a successful `lean_check` or `workspace_publish`, use the changed declarations and current indexes to surface an exact duplicate or existing proof and any verified break caused by the change. Rank other matches by relevance to what changed. Cap the inline result, usually a count and a way to inspect it. The next view gives the distinctions, witnesses and affected consumers. Full evidence, exclusions and reproduction details remain available on demand. Reuse the checked revision. Never reread the whole corpus or run an unbounded search per edit. Say when coverage is stale or unavailable.

Suppress unchanged notices across checks and publication for the same recipient, scope, evidence and access. A new relevant change can surface again. Distinguish delivery, deliberate examination and disposition. No acknowledgement, dismissal or follow-up is owed. Use existing delivery metadata, separate from sweep marks. Keep history on request. Apply the assignment's disclosure limits *before* generating any notification, including opening leads and counts. Blind readers receive no suggested answers. Never open a case to prepare a result.

The Archivist uses the same tools for its particular assignments: whether the mathematics it is placing already exists, whether it is an instance of something, and where it belongs. It receives no corpus-wide set and has no general consolidation remit. DIGEST stays a named request.

**The Lexicographer's charter** covers the vocabulary of the formalized mathematics: declaration names, namespaces, module paths and glosses, kept to one current vocabulary that is mechanically discoverable and mechanically repairable. The Lexicographer finds inconsistent conventions, several names for one construction, and commission or historical residue, and executes the renames with the permanent mechanisms (§12). This doesn't extend to stabilizing interpretations while an investigation is still working them out. In Phase A one word across several cases can be the first clue that two investigations belong together, and "two readings, here is the separating inference, the name can stay open" remains a complete return.

### Specialist goals and deferred work

[Decision 74](DECISIONS.md#specialist-routing-and-callable-operations) retains all nine specialties. Give every authorized investigator direct access to reliable calculations. Deliver the smallest sufficient answer at the point of use, including any limitation that could change the conclusion. Keep the underlying evidence available within the reader's permissions and the examination's disclosure rules.

The test is whether an investigator can reach a warranted conclusion with less procedural reading **and** whether a specialist can discover something the investigator's framing missed. Preserve direct invitations and independent experiments even when every automated check passes. A fresh Critic, for example, may discover that the conditions needed to satisfy a definition are unnecessary for the inference under examination. Showing the proposed survivor or an earlier verdict too soon can foreclose that discovery.

The middle column records assignments in CE-37–41 and existing responsibilities. The questions on the right are for the [later consultation](IMPLEMENTATION.md#deferred-specialist-review). They confer no assignment. Judge each specialty by what its particular evidence lets it contribute.

| Specialist | Assigned work | Mathematical question to explore |
|---|---|---|
| Architect | Generate dependency exhibits and report coverage. | Do shared witnesses suggest a common construction? Can another proof bypass a dependency that dominates every indexed path? |
| Archivist | Show `COVERS` boundaries, corrections and outstanding IDs. | After the freeze, does an exploratory passage in a return express mathematics missing from the surviving Lean? Can an open claim be stated precisely as a `Wanted`? |
| Lexicographer | Track declarations, intended successors and assumptions behind proposed equivalences. | Before a merge, can an inference be formalized that separates two apparently interchangeable cases? |
| Critic | Protect first readings and bind verdicts to the examined revision. | Can an independent countermodel distinguish what a definition demands from what an inference needs? |
| Formalizer | Check declaration comparisons and M2 recoveries. Filter unused hypotheses and match limits to hypotheses as leads. | Can the old result be recovered from a stronger theorem with fewer premises? Which remaining premises admit sharp witnesses? |
| Banker | Preserve claim identity and exclusions. Derive family answer coverage and explicit omissions separately from ordering. | Could recorded premises support a theorem nobody has applied to that case? Show leads only to readers already authorized for the case. Surface nothing about sealed or blind cases, including through counts. Interpretation stays open and exposure never assigns work. |
| Librarian | Distinguish proposals, built bridges and current assessments. | Where does a correspondence with an external theory expose a missing assumption or suggest a construction? |
| Teacher | No edition-aware lesson source is assigned through CE-41. Editions are a prerequisite. | Can a fresh reader reconstruct the argument and apply it elsewhere? Separate presentation and reader difficulties from a missing lemma. Only a confirmed mathematical gap warrants proposing a `Wanted`. |
| Migration Assistant | Retain DEPLOY and RECONCILE and diagnose migration failures. The CE-39 self-report already identifies repeated remedies. | Which failed migrations reveal a changed mathematical commitment whose effect on a particular consumer escapes the comparison? |

**One shared investigation for the Architect, Formalizer and Critic.** Start with an inference A ∧ B ⇒ C. Distinguish four results.

- Inspect the proof to learn whether it uses B. A dominator concerns the indexed graph and its coverage.
- Prove A ⇒ C to dispense with B.
- Exhibit A ∧ ¬C to show that dropping B alone loses the guarantee. Check every retained binder, instance constraint and other premise under decision 75.
- Prove A ∧ C ⇒ B to show that B is a necessary condition for C under A. A countermodel to A ⇒ C does not establish this converse.

Given A ∧ D ⇒ C as well, B ∨ D suffices by cases. Ask what common property E both routes supply and prove A ∧ E ⇒ C. Require evidence of independent use elsewhere, or a natural structural property strictly weaker than B ∨ D under A. For strictness, prove the implication and exhibit an admissible separating case. Restating C or packaging the disjunction alone adds no explanatory content. Shared witnesses, unused distinctions and partial resolutions can suggest candidates. Leave necessity tooling, graph interfaces, inverse lookup, systematic correspondence search and lesson automation open.

Keep broader automatic dispatch, large comparative experiments and changes to specialist roles open for review. An interesting lead alone creates no assignment. For each proposed automation, identify both the labor it removes and the opportunity for discovery it might remove.

### Operations proposals

Revisit these possibilities at the [workspace reassessment](IMPLEMENTATION.md#workspace-reassessment). Decisions 71 and 73 are deferred. Keep the Migration Assistant’s current routines until a replacement is demonstrated and authorized.

- Compare declared and observed state through registered checks that reuse existing verification tools.
- Bind plans to input digests and refuse stale applications. Check authority separately at execution.
- Key evidence to revisions and tool digests, preserving scope and coverage.
- Declare change triggers beside affected consumers and generate inventories for deployment, refresh, pin checks and renaming.
- Let engineers carry out routine deployment and reconciliation directly if the operations prove sufficient.
- Focus the Migration Assistant on failed elaboration, proof repair, changes in meaning and what survives migration. Test the proposed remit against an actual failure.

## 6. Reconstruct from the mathematics

### Sources and generated material

| Kind | Examples | Rule |
| --- | --- | --- |
| Source | Corpus Lean (including glosses), the foundation release, the case bank, Library records and bridges, Laboratory instruments and receipts, the review store, the commission registry (investigations, participants, returns, operational history), Will's decisions | Maintained. Recoverable from Git and the protected stores. |
| Generated, deterministic | `facts` (declarations, statements, digests, dependencies, roles), indexes, development and declaration views, lists, the Atlas data, comparison records and the comparison against the last edition, the self-report (§14) | Deleted and regenerated without loss. A check regenerates them and refuses a difference. |
| Generated, model-written | Explanations and lessons, produced by an agent for a reader | Regenerated on demand, pinned to their inputs, never committed beside the sources, never warrant. Never part of retrieval, orientation, indexing or any refresh. |
| Recovery and audit | The frozen inherited store, conversion dispositions, CE ledgers, build receipts | Kept outside the live environment (§7) |

**Regeneration from a clean checkout.** Check out the corpus revision. Name the foundation build. Elaborate on the server's mounted build, extract the facts, then generate the deterministic views. Two runs on the same inputs produce byte-identical output. The generator's own version is an input.

**When a build or generator fails.** The last coherent edition stays published and is marked stale (§4). Failing modules are listed with their first error. Nothing is regenerated from partial facts as though complete.

**Explanations are free; reference views are exact.** The obligation removed is maintaining mathematical prose, not writing it. Three contexts are treated differently.

| Context | Treatment |
| --- | --- |
| Deterministically generated reference (declaration pages, development views, lists, scope views) | Exact statements, hypotheses, dependencies and source links, regenerated from the sources and compared on every check. A hand edit fails the check. |
| Generated teaching material (lessons, Atlas readings, worked explanations) | Its mathematical claims are traceable to declarations, and interpretation and assumptions are distinguishable from them. Where a claim lacks a formal ground, the gap is discoverable by a reader or reviewer. The material is regenerated, never stored beside the sources and never cited as warrant. |
| Ordinary investigation and conversation | Freedom to explain, illustrate, speculate and reason by analogy, with the underlying mathematics available for examination |

Linking a sentence to a theorem does not show that the theorem supports it, so no link checker is offered as a guarantee of fidelity. Fidelity of teaching material is a matter for review, like any other reading. What the mechanisms do guarantee is narrower: reference views cannot drift from their sources, generated material is never an input to the mathematics, reviews key to declaration digests and never to generated text, and search returns declarations, not readings.

The practical demonstration, before ordinary card writing stops (§7): regenerate all reference views from a clean checkout twice and compare. Hand-edit one and show the check refuses it. Delete every generated file and show nothing mathematical is lost.

### The few permanent integrity checks

Each of these exists because a specific failure cannot otherwise be prevented, and each lives in the mechanism that maintains the corpus.

| Check | Failure it prevents | Why existing mechanisms are not enough |
| --- | --- | --- |
| The whole corpus refuses transitive `sorry`, axioms outside the standard three and duplicate homes (CE-38 extends `memory.py check`) | An unproved claim used as established; a duplicate with drifting copies | A reviewer cannot see transitive `sorry` |
| Reference views are regenerated and compared | Generated text edited into a second source | Nothing else distinguishes an edited view from a generated one |
| Reviews are keyed to statement, definition-closure and gloss digests | A review carried forward onto changed mathematics | Card and passage versions no longer exist |
| Every corpus module and declaration, mapped to its final name (`CascadeMemory.` → `Cascade.`), differs from every foundation module's and declaration's planned final name (until the unifying edition, §14) | Collisions in the future unified mathematics, and imports resolved to the wrong tree | Lean resolves an import by its first component only, and reports a duplicate declaration only when one module imports both |
| No module path or namespace in the canonical corpus carries a commission label (in force once CE-38 has completed the reorganization) | Organization by the chronology of discovery creeping back after it was removed | Commission numbers identify episodes in the development of the mathematics, not elements of its structure. Every investigation works under a commission number, so its labels arrive with every contribution. |

Nothing else is enforced, apart from the integration conditions in §14 that keep migration evidence complete. The number of open statements and the authored interpretive residue are measured and reported (§12), not refused.

**The commission-label check** is narrow on purpose:

- **Labels come from the registry, not from a naming heuristic.** A label is a commission ID registered in the commission store (for example `B3-A13`, `RR-14`, `CE-36`, `B001`, `LIB-P01`), in any of its spellings: with or without hyphens, in any letter case. Two fixed directory names count too: `COMMISSIONS` and `RECOVERIES`.
- **What it inspects.** Each component of a module path, and each component of a namespace. A component is refused when it equals a label, or begins with one and continues with something other than a digit. So `B3A13`, `RR14` and `CE17Lex` are refused, while a mathematical name that merely contains such letters, or a label followed by more digits that form a different number, is not.
- **What it doesn't inspect.** Declaration names below the namespace, docstrings and proof comments, and role or version words such as `Critic` or `Copy`. Those last stay Lexicographer leads (§5), because a pattern broad enough to catch them would reject legitimate names.
- **Where it applies.** The corpus check of `main`, and every pull request into `main`. It doesn't apply to commission workspaces or corpus revisions on `lab/*` branches, where investigators name files as they like. A revision is checked when it is integrated, and the Lexicographer's rename tool fixes what the check names.
- **A refusal names the component, the registered commission it matches and the file.** There are no exemptions to record. A component that matches by coincidence is renamed like any other, and the registry is the only source of labels, so a coincidence can only be with a real commission ID.

### Index currency is the infrastructure's job

The structural indexes are generated material: the compiled-declaration dump, the consolidation families and index, the sweep, the pattern-search index, and the opening leads (§5). The server keeps them current, and no specialist does anything to make that so.

- **One trigger.** The server rebuilds incrementally when any of these changes:
  - the corpus on `main`;
  - the adopted foundation build;
  - any generator or extraction tool (the dump and facts extractors, the finder, the sweep, the index, landscape and view generators, the ranking);
  - any configuration they read (filters, size floors, budgets, ranking weights, the commission-label list, the tree and index settings).

  Each generated artifact records the digests of the code and configuration it was produced by, as `META.json` already records its tool hashes. A change to any of them invalidates every artifact that depended on it, which is then regenerated. The order is: affected modules and their dependents, then the dump, families, index, sweep, pattern index, landscape and views. This reuses `tree.py`'s incremental build and `index.py build`. An unchanged input reuses its earlier output.
- **One stamp.** Every answer carries the corpus revision and foundation build it was generated from, the generation time, and `current`, which is true when that revision is the corpus head, that build is the adopted one, and the generator and configuration digests it was produced by are the deployed ones. When `current` is false, the answer also says why (a refresh is running, or the last refresh failed with its first error) and, where it's known, what has changed since. A specialist establishes currency by reading the answer it already has.
- **External evidence.** Read reviews, objections and permitted applications against their current stores at query time, or invalidate the affected projections on a store change. Keep the mathematical edition reproducible. Recheck access and exposure at read time even when the edition is unchanged.
- **Last coherent edition.** A failed refresh leaves the previous index serving, marked stale with the reason, exactly as for views (§4). Nothing is served from a partial refresh as though complete.
- **No session-start rebuild.** A session never waits for, or triggers, a full reconstruction. `existing` with `file` compares a workspace's own new Lean against the current index, which is how work in progress is checked.

`lab_status` reports each index's revision, build, state and last failure, for engineers.

## 7. Recovery and transition

Keep production usable while developing the replacement. Check the boundaries for code, databases, jobs, indexes, tools, published views and credentials. Keep private evidence in its protected store. A production decision needs the actual recovery point, intervening writes in both systems and a destination for live edits.

Before risking production data, require what the server shows itself: the latest scheduled backup succeeded, the off-server copy is current and byte-identical, and the automated restore drill passed (`ops_backup_drill` → `ops_status`), with a restored research HEAD, atlas editions and retired-workspace entries as expected. The Owner's key drill is **not** a condition (Owner decision, 19 Dec 2026; see [DECISIONS](DECISIONS.md#backup-and-recovery-owner-decision-19-december-2026)). Do not reinstate it, or any recurring task that needs the Owner's personal participation, as a precondition of a migration or cutover.

### Order of transition

1. **Replacement mechanisms work** (§§4, 6, 9, 10): `Wanted`, the facts extension, digest-keyed reviews, generated views with last coherent edition, search, and recording into corpus revisions. Before any of these can replace the cards, everything else that lives in the card repository moves to stores of its own:
   - the commission registry (commissions, participants, returns, handoffs, transcripts, preservation state, and the binding that authorizes every bank, workspace, Library and release write). It may be a separate service or an independently maintained store within the existing one, whichever is simplest, provided that the mathematical store can be frozen or replaced independently, existing commission identities and history survive, permissions and attribution keep working, trial and production isolation stay intact, and recovery and reversal are demonstrated;
   - the experimental index's work list, which today comes from the experimental files that cards cite;
   - the sweep's open questions, which today are open card questions;
   - the case bank's `claim_record`, which today names a card.

   Commission identity and preservation must survive the move, including the coverage of earlier returns and the detection of later writes. Keep C and trial routing isolated while replacing card editions with corpus revisions. The other consumers are re-sourced from the corpus. Historical bank entries keep their card identifiers, which stay readable through the recovery map.
2. **The environment uses them.** Investigators, specialists, the commissioning companion, return contracts and tools are changed together, after every consumer listed in step 1 has moved off the cards. From then on there is no period in which anyone maintains the same mathematics in two places. A new result goes to the corpus, never to a card.

   **Readiness.** Before the switch, someone working only in the replacement environment can:
   1. find an existing result without knowing its name and follow a link to a useful adjacent result or limit, explaining what difference it makes;
   2. develop a new construction or theorem;
   3. record a precisely stated open question;
   4. discover and examine a relevant counterexample;
   5. recover the mathematics in a fresh session;
   6. generate an understandable explanation;
   7. keep operating the commission, case-bank and Laboratory infrastructure.

   The old population is pinned and recoverable, and the reversal path below has been demonstrated.
3. **Freeze and pin the inherited store,** at the same transition. Card writes are refused by the server. The private memory repository is tagged at the frozen head, and its bundle is verified by the server's automated drill. Subject accounts are frozen the same way.
4. **Convert** (§12): every inherited record receives an accountable disposition.
5. **Verify preservation of reasoning** with fresh readers on representative old questions (§12).
6. **Remove the inherited store from the live environment.** Remove its tools, views, the `maintained` field and the indexes over cards. The frozen store, its dispositions and the conversion evidence move to recovery and audit storage. They do not follow the mathematics into its vocabulary, its views or ordinary investigation. Old public links to frozen material keep resolving where practical, to a static archive visibly marked as historical, so someone following one can see what it referred to. The archive keeps the original access boundaries: private research material stays private.

### Reversal path

Until step 6, reversal is a server configuration change: re-enable card writes on the frozen head, with every corpus change since the freeze preserved and listed. After step 6, reversal restores the tagged store from its verified bundle. The dispositions say, record by record, where its content went. Nothing in the frozen store is edited or deleted by the conversion. Dispositions and new declarations are written elsewhere.

### Exceptions

A record whose content cannot be stated, a fidelity disagreement, a source that cannot be read, a meaningful loss from an argument: each becomes an exception with its evidence. Exceptions are grouped by the decision they need, ordered by what they unblock, and presented as in [bring the remaining decisions to us](#bring-the-remaining-decisions-to-us). Routine mathematical choices are not exceptions.

## 8. Cost and testing limits

Prefer deterministic operations, incremental builds, existing instruments and focused exception lists. Run cheap invariants over the affected population. Exercise changed behaviour with a representative edit, partial resolution, dependency withdrawal or concurrent change, as relevant. For a practical application, use the discriminating variations of the worked inquiry. Expand testing for a specific failure, a material uncovered risk or an explicit requirement.

Measure actual costs on useful initial conversion work before extrapolating. The first families converted are part of the full run, inspected for cost per disposition and fidelity disagreement before the rest proceed. Respect agreed spending limits, and flag a material overrun before incurring it. Never examine the same material twice when a mechanical result or an earlier grouped decision already covers it.

## 9. Status, role and standing

These are separate facets of a declaration. Each is computed from evidence. None is written by hand except the one authored marker of intent, the `Wanted` type.

| Facet | Values | Derived from |
| --- | --- | --- |
| **Object** | Definition, structure, inductive, class, instance, theorem, `Wanted` | The compiled environment |
| **Established** | Proved (no `sorry`, standard axioms), stated but open, refuted | Axioms and `sorry` in the compiled proof; resolution theorems for a `Wanted` |
| **Assumes** | Explicit hypotheses, open statements assumed by name, transitive dependence on open statements | Statement and proof references |
| **Role** | Characterization (iff), equivalence, specialization of a named result, limit, separation, witness, obstruction, substantive bridge | Statement shape, plus the structural finder's comparisons with other statements |
| **Standing** | Adopted (in a release), corpus, experimental. Reviews at the current digest. For a declaration that bank entries cite: their count, and, under the bank's rules for the reader, the cases' exposure and examinations. | Release manifests, corpus location, the review store, the case-bank ledger |

A proved limit is an established theorem whose role is limit. A conditional theorem is established, and assumes an open statement. Its use in a particular situation needs the statement settled or the hypothesis otherwise supplied.

### Open statements: `Wanted`

```lean
structure Cascade.Wanted where
  statement : Prop
```

A named constant of type `Wanted` marks a statement the corpus wants settled. The type is the marker. A bare `Prop` definition is just a definition, and `Resolves` is not a conjecture. Being of type `Wanted` is what says "this is asked".

- **Discovery.** Every constant of type `Wanted` in the compiled environment. Pattern search, the finder and the facts extraction see it like any declaration. A conditional theorem assumes `S.statement` by name, so its dependence is ordinary dependency.
- **Settlement.** Only an exact proof or refutation settles an open statement. A theorem whose type is definitionally `S.statement` proves it, and one of type `¬ S.statement` refutes it. Both are found mechanically by comparing types. Settlement is computed, never set.
- **What settlement does to results that assume it, in the right direction only.**
  - A proof of `S.statement` lets a hypothesis `S.statement` be discharged. The view lists the conditional theorems that assume it as dischargeable, and what follows unconditionally is derivable from them and the proof, so nobody maintains specialized copies to expose it. Where a theorem's hypothesis is now simply unnecessary, the theorem is consolidated: the hypothesis is discharged in place, its consumers migrate, and the conditional formulation is deleted rather than kept beside an unconditional twin. The `Wanted` goes when nothing else needs its name. A conditional formulation stays when it carries its own value, for example because it is stated over an arbitrary hypothesis that other statements also satisfy.
  - A proof of `¬ S.statement` likewise discharges a hypothesis `¬ S.statement`.
  - A refutation of `S.statement` leaves every theorem conditional on `S.statement` valid. It shows that this route to their conclusions is unavailable under the relevant assumptions, and establishes neither those conclusions nor their negations. Such results keep their mathematical value: they say precisely what would have followed had the missing ground been available. They are kept, shown beside the refutation, and never deleted for that reason.
- **What does not settle it.** A proof under additional hypotheses establishes the corresponding conditional result: shown beside `S`, but `S` stays open. A proved equivalence between two open statements establishes their relationship, and answers neither.
- **Proposed partial resolutions.** The structural finder can propose that a theorem bears on `S`: the same conclusion under a stronger hypothesis, a special case, one conjunct. A proposal is a lead. A generated view claims only what an actual theorem establishes, and it shows the conditional results and relationships that exist. It does not compute a residue the mathematics has not stated.
- **Specifications.** An unresolved construction is a `structure` or predicate stating what it must satisfy, plus a `Wanted` for its existence. The partial construction stays in its workspace until it compiles.
These choices avoid a second status system. The only authored element is the decision that something is wanted, and that decision is a declaration. Its state comes from the existence of theorems. During development, any form is free, including `proof_wanted` and `sorry`. Only maintained `Wanted` constants in the corpus are read for status. There is no second extraction path.

Removing a `Wanted` that nothing uses and no one would miss is ordinary consolidation. There are no quotas and no manufactured statements.

### Reviews, dissent and conclusions

A review records a reader's judgment of a declaration, or of a set of them, with the verdicts in use today (`stands`, `narrowed` with its scope, `fails`), at three digests: the statement, the closure of definitions it unfolds through, and the glosses of the primitives it mentions. `facts` already computes the first two. When any digest changes, the review is shown as outrun. It is kept, never carried forward. File atomically against the expected digests. Reject a mismatch or preserve only the exact older scope. A fidelity review identifies the precise version of the intended claim. Withhold glosses, prior judgments, hints and the intended claim on every first-read path during blind back-translation. Record the reconstruction before staged disclosure. Give jurors admissible integration facts without the proposed recovery terms. A review that objects stays visible with the declaration until it is answered by a later review, or by a change that removes the objected statement.

**Conclusions.** What establishes a claim depends on what kind of claim it is. Nobody classifies anything: the objects, claims and evidence determine what has been established.

| Claim | Established by |
| --- | --- |
| A mathematical implication | A proof, computed by the environment |
| Equivalence of formal definitions | A proof at the relevant scope |
| An impossibility or separation | The theorem and its witness |
| A formal statement expresses the intended claim | Fidelity: a reading against the intended claim (a review keyed to the digests above) |
| A model adequately represents a class of situations | Independent random case-bank draws and substantive independent review under the existing standard. A concluded sealed examination supplies the draws, because its draws are tied to the sealed claim. |
| A particular situation satisfies the modelling premises | Evidence about that situation |
| An implementation executes the mathematics | Implementation verification in the Laboratory |

Bind the known claim identity privately at sealing. The bank resolves it through σ when excluding families used to construct a witness, even across commissions. Keep identity hidden from the blind examiner. Flag missing eligibility evidence. Report per-family coverage and omissions separately from answer order.

A purely mathematical question is resolved mathematically. Case-bank draws are not a prerequisite for a mathematical proposition, or for a question whose whole content is formal. Claims about the world keep every existing protection: independence, exposure, sealed examination, contrary evidence, scope and substantive review. A theorem about the consequences of modelling premises does not show that the premises hold. A model's failure to represent a situation does not invalidate a valid theorem. A question that mixes these concerns is resolved part by part, on each part's own grounds, and whatever remains unsettled is shown as open. The bank ledger holds each conclusion with the application that cites the relevant declarations. The staged investigator guidance states it once, in `staged/GUIDANCE/README.md` (conclusions and resolution), which replaces the live section at the switch.

This is a deliberate refinement of the earlier rule, which required draws and review for every research conclusion, including formal ones. Will authorized it on 17 December 2026. Case exposure, independence and the rule that a case used to build a witness can never be independent evidence for it survive unchanged. Building an application or a witness from a case records that exposure in the bank, against the case and the declaration, whether during conversion or in ordinary work. Conclusions about the world are recorded in the bank's ledger, with the sealed examination and draws that support them, against the bank entry that cites the declarations at their digests. There is no separate conclusion store.

## 10. Limits, witnesses and obstructions

A counterexample is mathematics. It is discoverable from the result whose scope it establishes, wherever its construction lives.

| Question | How it is answered |
| --- | --- |
| Which assertions does a construction defeat? | Limit theorems whose proof or statement uses it. Each limit's conclusion is a negated or separating statement. |
| Which distinctions does it separate? | Limits of the form `∃ w, P w ∧ ¬ Q w`, or equal on one invariant and different on another |
| Which hypotheses does it show cannot be removed? | The structural finder matches a limit's negated statement against theorems that have the same statement with one more hypothesis. The proposed match names the theorem and the hypothesis. Only a checked correspondence warrants the claim that the hypothesis is needed. |
| Which other witnesses exhibit the same obstruction? | Limits that defeat the same hypothesis of the same family of statements, or whose witnesses fail the same property used in their proofs |
| Which general results account for those failures? | Obstruction theorems that the limits' proofs depend on, or of which they are instances |

The scope view of a theorem separates established limits on each hypothesis from proposed matches, whatever their modules. The view of a witness lists everything it defeats or separates. Grouping limits by the hypothesis they defeat proposes candidate obstructions as leads. A lead is not a finding.

**Consolidation, not manufacture.** Where a construction already serves, no separate witness definition is required. Copies of the same witness are consolidated like any duplicate definition. When existing limits already rest on, or are instances of, a common obstruction, consolidation makes that visible: it migrates the limits to corollaries of the common result and deletes the copies. Nobody proves a general obstruction theorem merely to complete a classification. Nor does anyone maintain a specialized theorem merely to expose a consequence obtainable mechanically from existing declarations. A substantial new obstruction theory is a separate commission.

**Witness and case.** A witness is entirely its Lean definition. A case is a situation in the world. Its content includes facts that a modelling choice maps into Lean. The bank connects them: its entry for the case cites the declarations whose hypotheses state the modelling premises, and says which premises the case's evidence is taken to satisfy. No declaration refers to a case (§3). The case, its evidence, its sealed claims, its exposure, its evidential independence and conclusions about the world stay in the bank.

## 11. Generated presentations

The underlying organization supports mathematical work: one home per declaration, a module tree organized by mathematics, and dependencies explicit. Generated presentations serve different purposes and need not share the module boundaries.

A reader may approach the same mathematics through a construction and what it makes possible, a question type and what resolves it, a family of equivalent conditions, an obstruction and its instances, a collection of applications, an open statement and what it would unlock, or a dependency path. Each is a query over the compiled environment and the evidence stores, rendered as a view. A "card" is one such rendering: the default presentation of a coherent cluster of declarations, chosen by the generator from shared constructions and dependencies. Its boundaries are a presentation choice and can change without touching the mathematics.

The number of cards is not a compression measure. Cards are generated, and more presentations of the same mathematics cost nothing to maintain. Compression is measured in the maintained sources (§12).

## 12. Population-wide consolidation

**No unintended loss, duplication or substitution.** Every affected authored declaration has an accounted-for destination. Every migrated reference must reach the intended constant. These obligations apply equally to merges, moves and renames (decisions 81–84).

### Every equivalence proof triggers consolidation

Apply this rule across the recoverable Lean population, including foundation, corpus, the successor tree, pinned experiments, workspaces and available archives. Every established equivalence prompts an examination of what can be maintained once, including proofs already on record. Equivalence here concerns the constructions at their proved scope. Two closed proved propositions always imply each other by ignoring the input. That fact licenses neither a merge nor a migration. Examine all binders, including instance arguments such as `[Nonempty α]`, `[Fact p]` and `[Fintype α]`. Show the actual constraints on each piece of evidence. A family label cannot discharge them. Check instantiation in Lean at the intended scope and preserve technical cases. See §14 for acceptable witnesses.

1. **Find the whole family.** Follow the definitions, parameters, assumptions and users on both sides. Search elaborated statements and dependencies for equality, pointwise iff, extensionality, mutual implication, equivalence under binders, translations and reducible copies. Distinguish historical copies from current users, and record any gaps in search or elaboration.
2. **Choose one construction and one name.** Prefer an adequate existing general construction and established terminology. The Lexicographer can choose the name, execute the corpus edits, migrate consumers and verify the result, and a contributor who can do it directly may. The lead integrates and checks the affected uses.
3. **Use one definition, with explicit cases for technical differences.** State the condition selecting each case, preserve the behaviour and prove the results against the shared definition. If the difference is in a theorem's hypotheses, put the cases there. Check the scope of every equivalence. A conditional iff may support local replacements, and an isomorphism may require translation of operations. A retained distinction needs a separating witness, computation or consumer (§3). Record inaccessible evidence and failed migrations as unresolved work, and continue with other families.
4. **Migrate uses and delete duplicates.** Update statements, proofs, instances, imports, notation, executable consumers and current references. Delete superseded declarations, aliases, forwarding wrappers and needless equivalence bridges. Keep useful characterizations and alternative proofs against the survivor. Rebuild affected dependents and regenerate indexes. Keep source pins, released builds and migration evidence recoverable. Prepare a release candidate where changing adopted sources is necessary, until the edition arrangements are activated. After that it is an ordinary change to the current mathematics (§14).
5. **Repeat to closure.** Work outward from the definitions and handle interdependent replacements together. Rescan after each supported replacement. Verify the surviving results, count unresolved live users and check for obsolete references in the active scope. Count actual deletions and maintained constructions.

### Permanent mechanisms

The CE-36 tools are kept as the permanent machinery of consolidation, extended with what continuous use needs. Use CE-36's callable consolidation routine for planning, applying and checking supported changes. Extend it with rename and relocation. One Lab migration tool exposes that routine. Its default plan is read-only. Canonical queries read the one current population (§4), refreshed by the infrastructure (§6).

| Capability | Built from | Callable as |
| --- | --- | --- |
| **Does this already exist?** By name, by file being written, by family; residuals; coverage | `consolidation/existing.py` | A first-class Lab tool `existing`, read-only. Answers are unchanged from the script's. `python_script` keeps working. |
| **Merge a family** under one survivor, with callers migrated | CE-36's consolidation routine over `migrate.py` | A Lab tool that takes a workspace, commission and participant, writes only in that workspace's revision, and returns the plan, ledger entry and verification |
| **Rename** declarations and namespaces; **relocate** modules | `migrate.py`, extended with `rename` and `move` | The same tool, with a mapping |
| **Verify** a migration or rename | The comparison engine (§14) checks the full source population under σ. Standalone `migrate.py verify` compares shared keys only and cannot certify relocation. | The migration tool’s engine-backed verification, restricted to M0/M1 for a pure rename or relocation |
| **Sweep** and **opening leads** | `sweep.py`, the finder's families, `existing.py residuals` | `sweep_candidates`; the opening leads are delivered with the dispatch (§5) |
| **Compare** two revisions: classes, σ, completeness, coverage | The comparison engine (§14), built from CE-36's digests, `memory.py` facts and the verification below | The same tool, and the server's integration check and refresh |
| Build, dump, families, index | `tree.py`, `finder.py`, `index.py` | Server jobs under §6. Engineers can still run them by hand. |

**Rename and relocation.** A rename takes a mapping σ from old names to new: declarations, namespaces and module paths, in one batch, applied together. Swaps and chains are allowed. The tool:

1. resolves every compiled reference to each renamed constant from the dump, and every source occurrence from Lean's reference data (`.ilean`), never from text matching alone;
2. rewrites declaration names, qualified references, `open` and `namespace` blocks, `export`, notation, attributes that name declarations, `import` lines and file paths;
3. rebuilds the affected modules and every dependent;
4. verifies preservation under σ (below);
5. checks for residue: it searches the active scope's non-Lean text (Markdown, Python, TOML, JSON, guidance, glosses) for each retired name. It rewrites current references, lists what it can't rewrite, and leaves pins, receipts, returns, released builds and history alone;
6. writes a ledger entry recording σ, the files changed, the verification result and the residue left.

**Recovering a reference.** Compose verified moves and renames with earlier migrations, preserving the source pin, file, original name and digest where available. A simultaneous swap is one step. For a generalization, retain the checked translation or arguments needed to recover the old use in the migration evidence. A name alone can identify a family while losing the very case that mattered. For example, `A_noPersp` became `A False`. `A True` imposes the condition that was withdrawn.

Distinguish verified identity, a checked translation or instance, and an unresolved correspondence. An ambiguous name, pattern, list of candidates or missing source cannot establish identity. Show unresolved uses for grouped recovery. Do not create a wrapper to preserve an old name. The resolver reads the retained evidence, so deleting a generated index loses no link.

A name removed and later reused with a different meaning is marked **reused** in the composed map. References to it are never migrated automatically across the incompatible reuse (§14). A structural match between a removed declaration and a new one is a lead: it proposes a mapping, which is verified like an intentional rename before it counts.

No alias, `export` shim, forwarding declaration or `deprecated` attribute is left behind. For a retired name, `existing` reports the verified correspondence or the unresolved gap.

**Preservation under the intended renaming.** The canonical digest identifies Cascade constants by structure, so it can't distinguish a reference that moved to the intended new name from one that moved to a different constant with the same structure. A rename is therefore verified directly against σ. For every declaration d before the change:

- σ(d) exists after it, and the set of declarations after is exactly σ of the set before: nothing gained or lost;
- the type of σ(d) is the type of d with σ applied to every constant it names, up to bound-variable names;
- for definitions, abbreviations, instances, structures and inductives, the value, fields and constructors are the same under σ, with generated auxiliaries mapped along with their parents;
- private declarations, whose names embed their module's name, are mapped with their module. Attributes that change consumers' proofs (`simp`, instance status and priority, reducibility, `ext`) are equal under σ, or the difference is reported;
- for theorems, the statement condition above holds, the proof elaborates, and the declaration's axioms are unchanged. Proof terms may differ.

This covers every dependent declaration, because every reference is checked, not only the renamed constants. Module relocation is checked the same way: σ maps module names, and the module-to-declaration assignment must match σ exactly. For an identity merge, check the complete before and after declaration sets against the intended changes and compare every survivor's canonical digest. Account for each disappearance, including collateral deletions in an otherwise successful build. For a substantive replacement, check the translation at its actual scope, the migrated consumers and their rebuild.

**Ownership and survival.** Use Lean's positive evidence for constructors, recursors, projections, matchers, equation lemmas and other generated components, together with source ownership and ranges. A suffix such as `inst` or `inj`, a namespace prefix or a missing range alone cannot establish parentage. Preserve independently authored definitions and lemmas as separate facts. Leave ambiguous ownership, unresolved syntax or export effects and consumer-relevant attribute differences to judgment.

Before compiling, check the rendered plan against the authored declarations. Each must map to an existing equivalent, move with its contribution intact, or remain explicitly accounted for with verified references. Refuse unexplained survivors, missing declarations and retained names shadowing aliases introduced by the renderer. After elaboration check the full declaration set including generated children and verify constant identities under σ, including the resolution of retained source references. A structural match cannot establish which constant a name reached. Keep the freedom to change proofs described above.

**Withdrawals.** Retain the rendered trial and all diagnostics including warnings, severity, kind and positions in bounded private round evidence. Signal truncation and incomplete evidence. Map trial positions to the failing declaration and intersect its dependencies and changed resolutions with the live migrations. A name printed in a hypothesis alone establishes nothing. Attribute withdrawals as confirmed by isolation, suspected, dependent (identify the predecessor), or precautionary. Bound selective probes to cases where they could save work. Begin with engineering diagnosis and route verified mathematical differences by the existing specialist rules.

Record withdrawals even in rounds that keep edits. Reconsider the affected merge and dependency group when its relevant inputs change. Include the failing declaration's text, resolved identities and digests, relevant attributes, instances and elaboration context, the proposed mapping, applicable decisions, engine and build. Compare with the verified state after retained edits. Do not invalidate on unrelated edits in the same file. If resolution evidence is incomplete, report uncertainty and bound retries. A dependency withdrawal alone does not prove that merge failed.

**Independent experiments.** A build proves elaboration under the dependencies actually available. When removing a transfer experiment, pin its source, imports, foundation and intended restrictions in the existing migration evidence. Preserve private inputs privately. Verify declared import and constant boundaries, including indirect paths, before claiming independent transfer. Reconstruct from the authoritative source in the Laboratory when needed.

Equal statements can have different proofs. When merging, use materially different proof dependencies as leads to independent grounds, reusable methods or constructions. Keep useful alternatives against the survivor. An incidental proof-term difference requires no examination. The tool produces the migration record from the plan, changes, checks and ledger. The person doing the work supplies the consequential judgments and gaps.

**Tests, proportionately.** A small fixture tree covers renames, a swap, a namespace move, a module move and shadowing by an `open`. Two negative controls must be refused. The first retargets one reference to a different constant with the same structure, which a digest check would pass. The second drops one declaration. Beyond that, the real exercise is the corpus reorganization itself (stage 4).

### Sequence

The stages are dependencies, not a single queue. Independent families proceed concurrently, and a later stage takes up mathematics whose prerequisites have reached a coherent, checked revision. Unresolved cases are isolated, and work continues elsewhere.

**Mathematics**

1. **Recover and assemble.** Pin the accessible Lean population and its baseline. Reconcile versions into one tree. Identify missing or failing units, and keep unique work and its source pins. CE-36 assembled the successor tree from every branch, workspace-only file and divergent version. Work continues from the state recorded in its final account, not from any intermediate count.
2. **Compress definitions and vocabulary.** Carry out the equivalence-driven migrations above. CE-36's ledger records the families merged, the justified differences and the blocked migrations. Its tools (`finder.py`, `migrate.py`, `tree.py`, `account.py`) are retained.
3. **Index and compress deductively.** Extend the existing statement-pattern search (`search_theorems` with `match="pattern"` and `"related"`) to the one current population, alongside the structural finder and Mathlib search. Then test whether it finds what a Loogle index of the same population would find. If it does, at acceptable latency, no separate self-index is built. If it doesn't, build the Loogle self-index on the existing Loogle infrastructure. Either way the index is pinned to its revision and build, states its coverage and gaps, and is kept current under §6. The sweep drops generated declarations, instance and underscored binders in its unused-hypothesis kind, and constructions below a size floor (§12, permanent mechanisms). Search for equivalent statements, unnecessary hypotheses, special cases, recurring arguments, shared witnesses and results Mathlib already supplies. Replace supported families with a common result, migrate uses and delete redundant names. Prove a common result only where it effects a supported replacement or resolves a distinction or possible loss.
4. **Organize the corpus by mathematics.** The rename and relocation mechanisms, and the comparison engine that verifies them (§14), are built and tested first, and every move below is made with them. Every declaration takes its final name in the `Cascade` namespace. Corpus modules keep the temporary root `CascadeMemory` until the unifying edition, with module paths that differ from their final paths only in that first component. The organization is designed for the whole body: the foundation's planned final organization is recorded as a migration plan, checked against the adopted release without editing it (§14). Merge the maintained subjects' Lean and the successor tree into one corpus. Derive module homes from the surviving declarations, shared constructions, dependencies and separating witnesses, not from commission or inherited card divisions. Rename module paths and namespaces from commission, recovery and role labels to mathematical names, in batches verified under the renaming, until no module path or namespace in the corpus carries such a label. Distinguish statement dependencies, proof-specific dependencies and mathematical boundaries. Generic shared prerequisites alone do not put two developments in one module.

**Replacement and environment** (registry first, then work can overlap wherever the inputs in IMPLEMENTATION are available)

5. Build the mechanisms of §§4, 6, 9 and 10, and run the demonstration in §6.
6. Change investigators, specialists, the commissioning companion, return contracts and tools to use them (§7, step 2).

**Conversion of the inherited store** (after 4–6)

7. **Freeze and pin** the cards and subject accounts (§7).
8. **Identify mechanically what is already expressed.** Resolve each citation through the composed migration evidence. A move to a more general declaration needs the original instantiation checked. Use the fidelity tiers below. When verified identity or a checked correspondence establishes that the survivor carries a particular part, mark that part *expressed by* the survivor. No model call is needed. Parts the mapping cannot account for go on to grouping.
9. **Group the remainder by mathematical meaning.** Use shared cited objects, shared survivors, concept terms and the CE-35 recovery map, so related records are examined once, together.
10. **Eliminate** duplicate, superseded, vacuous and purely historical material within each group. Disposition: *no successor*, with the reason.
11. **Extract and formalize** the surviving substantive content against the canonical vocabulary, with independent fidelity examination where meaning was restated (below). Disposition: *extracted as* the new declarations, *routed to* the case bank, Library or Laboratory, or *loss exposed* for decision.
12. **Generate the views and verify preservation of reasoning** with fresh readers.
13. **Remove the inherited store from the live environment** (§7, step 6).

Run stage 8 read-only against an unfrozen snapshot as early as the mapping allows. It is cheap and deterministic, and it sizes stages 9–11 before anyone commits to their cost.

### Dispositions

Every inherited record is accounted for completely. Include subject accounts, relevant objections and substantive material in inherited Lean commentary, even where no card points to it. Keep any earlier judgment attached to what was actually examined. Preserve open objections and flag uncertain correspondence without giving a new declaration an inherited endorsement. Not every record receives a mathematical successor. A record with mixed content receives a disposition for each part: an eight-page argument may hold a theorem already proved (*expressed by*), a construction worth keeping (*extracted as*), two historical observations (*no successor*), an invalid inference (*no successor*, with the reason) and an unresolved insight (*loss exposed*). Classifying a record as expressed never discards the rest of it.

| Disposition (per part) | Meaning | Evidence |
| --- | --- | --- |
| Expressed by | Already carried by surviving declarations | Pinned source, verified identity or checked correspondence at the original arguments, digests |
| Extracted as | New declarations state its surviving content | Declarations, fidelity tier and result |
| Routed to | Case bank, Library or Laboratory | The receiving record |
| No successor | Duplicate, superseded, vacuous, purely historical, or exploratory thought that cannot yet be stated | The reason, and the record it duplicates where there is one |
| Loss exposed | Content worth keeping that would cost disproportionate work to extract | What would be lost, the estimated cost, and the decision needed |

Dispositions and historical identifiers belong to recovery and audit storage. They are not a retirement category in the live environment, and they do not appear in generated views, mathematical names or investigation.

### Informal arguments

An argued record's argument may hold something more valuable than its conclusion: a construction, an intermediate lemma, a technique, a qualification or a counterexample. Extraction states the conclusion as a theorem or `Wanted`, and it also recovers the independently valuable parts of the argument.

- **Always extract** counterexamples and explicit constructions. They are usually small and often decidable.
- **Extract** an intermediate lemma that another record cites, that the structural finder matches elsewhere, or that a fresh reader needs to see why the conclusion holds.
- **Record the rest as loss exposed**, when extracting would take disproportionate work. Say what the argument contains and why it matters.

Nothing is silently discarded because the conclusion was stated. Grouping (stage 9) comes first, so an argument repeated across records is extracted once.

### Fidelity, economically

| Tier | Situation | Examination |
| --- | --- | --- |
| 0 · Identity | The cited part has verified identity, including its definition closure and arguments, or a verified pure rename | Mechanical. Sample a few per family to confirm the record claimed what the Lean states. |
| 1 · Proved bridge | Restated over canonical vocabulary, with a checked translation, instance or theorem relating the original Lean to the new statement | Keep the check against the pinned original with the conversion evidence. Reuse an existing checked instantiation where sufficient. Sample the record-to-original step. |
| 2 · New formulation | Stated from prose with no original Lean | Independent examination of every item |
| 3 · Changed meaning | Deliberately narrowed, broadened or corrected | Independent examination plus the Critic |

**Independent examination** is blind back-translation. A reader who did not write the statement first recovers its content from the declarations, the definitions they unfold through and their dependencies, without the glosses, and writes what it claims. Then the reader reads the glosses and states the interpretation. Then the reader compares both against the original record: same, narrower, broader or different, and what content of the original is not recovered. Anything other than "same", with nothing unrecovered, goes to the exception queue with the three texts.

These workers and examinations are conversion safeguards. They do not become a ritual for future contributions. After the transition, fidelity rests on the Critic when someone asks for a review, and on reviews keyed to digests.

### Regenerate the recovery map alongside consolidation

Pin the input population, foundation, revisions, exclusions and counting rules. Record each surviving definition, the supporting proof and its scope, migrated consumers, actual deletions, remaining references and the verified build. Map every inherited contribution to its disposition, including material without Lean. Surface missing or multiply homed declarations and open statements. Replace historical references that carry mathematical meaning with the actual conditions, results or examples. Keep precise locators in the recovery evidence. Recovery evidence never goes into docstrings: the current `recovers:` docstring convention moves to the conversion records, and CE-36's evidence files stay with the consolidation ledger.

<a name="bring-the-remaining-decisions-to-us"></a>

Generate residual decisions from that evidence. Group repeated cases and order prerequisites first. Show side by side the minimum distinguishing case, competing readings, proposed change, affected uses, uncertainty and consequence. Record accepted choices once, and reopen them only when their grounds change.

### Measure actual compression

Compare the same contributions before and after. Report before and after counts, absolute changes and the reduction fraction (1 − after / before) where the baseline is positive. Keep these separate:

- **Mathematical compression:** distinct definitions, statements, proofs, lines of Lean, repeated constructions and witnesses, and redundant hypotheses removed.
- **Authored interpretive residue:** glosses, their words and the number of primitives they cover. Report docstring words by declaration kind.
- **Unresolved mathematical content:** `Wanted` constants, and the conditional results that assume them.
- **Generated material:** reported, never counted as maintained.
- **Recoverable history:** the frozen store, dispositions and ledgers.
- **Lost reasoning capabilities:** loss-exposed records, and failures of the fresh-reader test.

Also count mechanical resolutions, grouped decisions, specialist referrals and choices for Will. An unchanged rerun produces the same decisions without duplicating work. For representative old questions, a fresh investigator recovers the reasoning, limits and independent grounds, and uses them when the question, the observation, a ground or the possibilities change. A lost reasoning capability blocks the replacement.

## 13. Naming

These are conceptual identities. Will settled them on 17 December ([DECISIONS.md](DECISIONS.md#editions-the-mathematical-namespace-and-automatic-migration), decisions 42–67), except where the table says *open*. No environment rename is undertaken here. Commands, services, tools, paths, repositories and infrastructure change only in the [coordinated renaming after CE-41](IMPLEMENTATION.md#coordinated-environment-renaming-after-ce-41), where a change is actually warranted.

| Referent | Name |
| --- | --- |
| The mathematical system | **Cascade** |
| An adopted, immutable and reproducible revision of the mathematics | An **edition** (for example, Cascade 2.0.0) |
| The developing mathematics | **The current mathematics**: `main` at its current revision |
| The adopted body and the maintained research Lean, while they are still two physical bodies | **Foundation** and **corpus**. These are transitional names. They stop naming separate bodies at the unifying edition (§14). |
| The development environment | **CascadeDev**. *Open:* whether any repository or path should change |
| Commissions, participants, returns and operational records | **Commissions**. §7 calls it the commission registry. "Registry" is not used as its name, because `VERSIONS.json` is the version registry and the Library keeps a registry of its own. |
| Experimental and implementation facilities | **Laboratory**. Track 1 is **ToolBox** and Track 2 is **Bench**. |
| External literature and its connections to Cascade | **Library** |
| Particular cases, applications and empirical evidence | **Case Bank** |
| The website and generated presentations of the mathematics | **Atlas**. Lessons are a feature of the Atlas. The card atlas retires with the cards. |
| Runtime and server infrastructure | Descriptive names tied to the actual services. The runtime bundle keeps its versioned identity, because editions are reproduced from it. |
| The inherited cards and accounts | Recovery and audit only after the transition. No live name is needed. |

Stable identifiers keep their current names until the coordinated renaming: the Lake package `cascade`, the Python package `cascadelab`, connector names, repository names and agent names. Dropping the `Cascade` prefix from component names applies to conversation and documentation.

**Mathematical names.** Every maintained declaration lives in the `Cascade` namespace, whatever its standing. That includes the mathematics inherited from the adopted releases, whose `Form`, `Organization` and other top-level namespaces move under `Cascade` in the unifying edition (§14). A declaration's name expresses its mathematical identity, so adopting it never renames it. One project root also keeps Cascade's names from colliding with Mathlib's as Mathlib grows.

**Module paths are locations.** They are relocatable by verified migration and carry no compatibility promise. A module move is an M1 change (§14) and appears in the migration map. This replaces the earlier provision that a corpus module path is a public name. Modules are the unit of adoption, and the unit of any exceptional exclusion from an edition, which is one more reason the module tree is organized by mathematics (§3).

Mathematical vocabulary migration stays distinct from system naming. The Lexicographer supplies terminology and executes authorized renames with the permanent mechanism (§12). The comparison engine (§14) verifies them.

**Generated documentation** is versioned by its inputs: the revision, the build and the generator version. An edition's documentation is regenerated from the edition. The prose shipped inside 1.0.1 (`BOOK/`) stays as released. The unifying edition replaces it with generated documentation.

**Pins.** Research is pinned by revision, evidence and build. A Lean or Mathlib change with identical mathematical sources is a build of the same edition. A port that changes statement digests reopens the reviews it touches. The Laboratory, runtime, server and site carry component versions or deployed commits, and a change to them never produces an edition. A coordinated environment edition needs a concrete compatibility purpose.

Before any rename, inventory the stable identities and the users affected. A title, a command, a package, a path and a Lean declaration can carry different compatibility obligations.

## 14. Editions, comparison and automatic migration

One mechanical capability determines the relationship between two revisions of the mathematics. Versioning, migration, consolidation, synchronization and toolchain compatibility are applications of it.

```mermaid
flowchart TD
    A[Two mathematical revisions] --> B[Comparison engine]
    C[Migration evidence] --> B
    B --> D[Relocation verification]
    B --> E[Integration assessment]
    B --> F[Workspace synchronization]
    B --> G[Edition comparison]
    B --> H[Toolchain compatibility]
    E --> I[Residual questions]
    F --> I
    G --> I
    H --> I
    I -->|Eligible requirement| J[Specialist suited to the question]
    I -->|Unavailable| N[Automatic deferral]
    J --> K[Investigator or Phase C where judgment is needed]
    G --> L[Phase C edition recommendation]
    L --> M[Owner adoption]
```

### What an edition is

- **Immutable and reproducible.** An edition is a tag of the mathematics, the runtime bundle it was built and checked with, and its entry in the version registry. Editions 1.0.0 and 1.0.1 remain reproducible exactly as they are.
- **The whole of `main`.** An ordinary edition is all of `main` at the selected revision. An exceptional exclusion is permissible where it is mathematically justified: a module whose formulation Phase C judges unsettled can be left out, provided nothing included imports it. The edition manifest lists the edition's library roots, and Lake checks the dependency closure by building those roots alone. The manifest is the only authored release artifact, and it records a decision, not an account of the mathematics.
- **Mathematics only.** The Audit, executables, benchmarks, controls, clients and tests are engineering components. They have their own versions and run against an edition. Changing them never produces an edition.
- **Adoption is Will's alone.** Once Will activates the edition arrangements (CE-41), changes to mathematics that appears in earlier editions become ordinary changes to the current mathematics, under the ordinary integration arrangements. Until activation, the whole of the existing Owner authority boundary stays in force. The integration gate below enforces that boundary mechanically. It does not replace it.

### The transition to one source tree

The destination is one Lake package of mathematics in `WillWhittakerDHP/Cascade`. CascadeDev remains the development environment.

**Why the two bodies can't share a module root before then.** This was verified against Lean 4.36.0, the pinned toolchain. `src/Lean/Util/Path.lean` resolves an import `A.B.C` to `path/A/B/C.olean` in the **first** search-path entry that has a directory `A/`, and never tries a later entry. A small experiment, with two trees holding disjoint modules `Cascade.Support` and `Cascade.Withdrawal`, confirmed this. Lake's own builds succeed, as do `lake lean` and the editor, because Lake passes explicit import artifacts. Raw `lean` with `LEAN_PATH`, `lake env lean` and programs calling `importModules` fail. Cascade's runner (`sandbox/elab.py`), `tree.py`, `memory.py facts`, the dump and finder, and kernel replay all rely on `LEAN_PATH`.

**The arrangement until the unifying edition.**

1. **Final namespaces now.** Every corpus declaration takes its final `Cascade.…` name in CE-38.
2. **A temporary module root.** Corpus modules keep the root `CascadeMemory`. A corpus module's path is its final path with the first component replaced: `CascadeMemory.Support.Withdrawal` becomes `Cascade.Support.Withdrawal`. The `Corpus` level goes.
3. **Final-name disjointness.** The corpus check maps each corpus module and declaration to its final name. It refuses any collision with a foundation module's or declaration's planned final name.
4. **One organization, for the whole body.** The planned final organization of the foundation is recorded as a migration plan. The comparison engine checks that plan against 1.0.1 without editing the foundation. The Architect's structural tools can display the prospective organization of all of Cascade, with planned final names, wherever they show facts.
5. **The unifying edition** brings the corpus into `Cascade`. It applies the prefix substitution, which is an M1 move verified by the relocation tool, and applies the foundation's migration plan. It also separates the engineering components and replaces the `BOOK/` prose with generated documentation. The comparison determines its number, and nothing is assumed in advance.

All organizational decisions are made once, in CE-38. The merge changes only the first component of the corpus module paths.

### The comparison engine

The engine is one function. Its inputs are the facts of revision *A*, the facts of revision *B*, and the migration evidence between them. It produces:

- a class, or an unresolved status, for every declaration of *A*;
- the declarations added;
- the composed migration map σ;
- migration completeness;
- a coverage statement.

It makes no model calls. It serves relocation verification (§12), integration assessment, workspace synchronization, the edition comparison and toolchain compatibility.

**Facts.** For each declaration the facts record its statement, its definition body, and the attributes that change consumers' proofs (`simp` membership, instance status and priority, reducibility, `ext`). They also record its axioms and whether it is computable. Sameness is decided on structural digests and on equality under σ, not on pretty-printed signatures, which change when only names or the printer change. Private declarations and generated auxiliaries are mapped along with their parents, because a private name embeds its module's name.

| Class | Meaning | Established by |
| --- | --- | --- |
| **M0** · identical | Same name, statement, definition and attributes, with unchanged defining context | Structural equality including the definition closure |
| **M1** · verified migration | Same mathematics under the verified mapping σ, subject to the attribute rule below | Check statement, body, defining context and attributes under σ (§12) |
| **M2** · checked restatement or strengthening | Recover the old mathematical use at its original scope by a recognized transformation | Pin the checked witness, endpoints, direction, assumptions and transformation at their revisions |
| **M3** · changed or removed | A demonstrated formal difference with no evidence of preservation. This does not demonstrate a change of meaning. | The comparison |

**Unresolved is a status, not a class.** A declaration is unresolved when the formal relation can't be determined. The reasons are recorded: extraction failed, build failed, migration evidence missing where the structure is ambiguous, σ ambiguous, a required dependency unavailable, or a recovery chain broken. An unresolved item never becomes demonstrated preservation or demonstrated loss. Coverage states the domain: how many declarations are classified, and how many are unresolved, by reason.

**Compare the context as well as the name.** Report local structure, definition closure and proof grounding separately. Reuse the distinction in `memory.py digests` with structural facts normalized under σ. Within Cascade, follow statement references and the definitions they use transitively (§14, Toolchain changes, sets the external boundary), including instance data, excluding proof-only dependencies. Compare grounding separately through proof references. Preserve coverage at population boundaries. Missing required facts leave the comparison unresolved. A change of proof alone need not change meaning or disqualify M0. Report new axioms under the existing rule.

Show **locally identical, upstream changed** when only the defining context differs. A changed digest locates a difference. It cannot decide semantic loss. Verify a mapped closure before promising M0/M1. Otherwise test for checked recovery at the dependent's own scope, then use M3 for demonstrated differences without preservation evidence or unresolved for missing required evidence. Never propagate a dependency's class blindly. Report the underlying change once with its affected declarations available for inspection.

**M2 is directional.** The new declaration must supply what the old one promised. Record whether recovery is one-way (including a strengthening) or checked in both directions. Only the latter warrants claiming interchangeability at that scope. Keep the relation distinct from the fact that a particular caller compiles.

- For theorems, begin with a checked application of the new theorem at the old binders, allowing definitional conversion, and a small explicit set of premise transformations such as pairing and projections for currying. Verify the form of the adapter as well as its type. Trace the application to the new result and the sources of its arguments. Reject arbitrary proofs, unused endpoint citations, circular recovery and reliance on the deleted result. Uncurrying and dropping an unnecessary premise can both recover the old statement. A reverse-only weakening cannot.
- For definitions and open formulations compare the bodies under aligned parameters and hypotheses. Check pointwise equality or iff, or a translation preserving the relevant structure and operations, with the required directions and constraints. Preserve computability checks separately. A bare equivalence between already proved conclusions supplies no such evidence.
- A failed search is no proof of non-equivalence. For a demonstrated change with no accepted witness report M3. If the evidence needed to decide an asserted mapping or chain is incomplete, report unresolved. Retain the actual obstruction. No general solver for mathematical sameness is required.

**Axioms, computability and attributes.**

| Change | Treatment |
| --- | --- |
| An axiom outside the standard three | Refused by the corpus check, as now |
| An additional permitted axiom (for example, a theorem that now uses `Classical.choice`) | Reported. It raises the comparison to at least minor. |
| A definition loses computability, or its `decide` or evaluation behaviour changes | M3 by default, because a consumer that evaluates it breaks. Will may rule an exception, as he did for `Question.field` in 1.0.1. |
| Attributes differ under σ | M1 with attribute changes, which counts as minor |
| Proofs | Not part of the class |

**The endpoints decide.** The class comes only from comparing the two endpoint revisions. Intermediate history supplies evidence for relating the endpoints (σ, recovery chains), never a class. A definition that is changed and later restored between two editions comes out as M0.

**A matching digest is a lead.** Suppose a declaration disappears with no ledger entry and exactly one new declaration has its structural digest. That proposes a mapping. The proposal is verified like an intentional rename before it counts, and until it passes the declaration stays unresolved. Structural identity alone cannot establish intended succession.

### Migration evidence and its composition

Every integration writes a ledger entry. It records the base and head revisions, the kind of change (rename, move, merge, split, restate, remove, reintroduce), the mapping, and the evidence. That evidence is structural digests and, for M2, the checked recovery witness pinned at its revision. The pin matters because consolidation deletes connecting theorems from `main` afterwards. Entries compose along the history of `main` between two editions.

| Case | Resolved mechanically? |
| --- | --- |
| A declaration renamed twice | Yes: σ₂ ∘ σ₁ |
| Two declarations merged into one survivor | Yes, for references: σ is many-to-one. M1 where the digests were equal, M2 where the merge rested on checked recovery at each original scope. |
| A renamed declaration later restated materially | σ, yes. The class comes from the endpoints: M3 unless checked recovery connects them or required evidence remains unresolved. |
| A chain recovering A from B, then B from C | Compose in that direction only, checking intermediate scopes and M0/M1 alignment at the joins. Recheck the endpoint witness. A broken join is unresolved. |
| A module split and its declarations distributed | Yes. Moves are per declaration, and an import of the old module maps to the set of new modules. |
| A name reused with a different meaning | Deliberate reuse is permitted. The composed map marks the name as **reused**. A reference to it is never migrated automatically across an incompatible reuse, and it is always reported. |
| A workspace spanning several changes | Yes, for its references to `main`: σ is composed from the workspace's pin. Its own new names are checked against names introduced since. Conflicting edits are reported, never merged automatically. |

**What an edition promises to a consumer of its migration map.** Every name of the previous edition falls into exactly one of these:

- **unchanged** (M0);
- **moved** (M1): source that refers to it migrates mechanically and elaborates to the same mathematics;
- **restated or strengthened** (M2): cite the direction and checked recovery. Migrated proofs may need repair, and the converse may fail.
- **changed or removed** (M3): σ shows any successor name, with no mathematical promise;
- **reused**: never migrated automatically;
- **unresolved**: an edition cannot be numbered while any remain.

The promise concerns names, statements, definitions including their defining context, and attributes. It does not extend to consumers' proofs beyond M1.

### The version number

The proposed number is calculated from the edition comparison, over a fully classified domain:

- **Patch:** every declaration of the previous edition is M0, and nothing is added. Proof repairs, toolchain-forced repairs and documentation may change.
- **Minor:** additions, M1 migrations, newly required permitted axioms and attribute changes.
- **Major:** any M2 or M3 among the previous edition's declarations, including lost computability unless Will rules an exception.

While anything is unresolved, no number is calculated. The report gives the lower bound the resolved items establish instead. Builds remain `X.Y.Z+lean<version>`. Changes introduced and eliminated between editions have no effect on the number.

**The first comparison's population** is 1.0.1's mathematics. It excludes the declarations of the `Audit`, `tests`, `controls`, `bench` and `clients` components, and includes `Cascade.Cases`. Including a declaration obliges the comparison to account for what happens to it, not to retain it.

### Automatic migration assessment

**Events.** Two observers between them see every path by which the mathematics changes:

- **Before integration**, a required check on every pull request into `main`, whatever kind of commission made it. This applies in CascadeDev now, and in `Cascade` after the unifying edition. It runs the engine on head against merge-base and attaches the comparison record.
- **After integration**, the server's refresh (§6) on any of these:
  - an advance of `main`;
  - a change of the adopted edition or foundation build;
  - a Lean or Mathlib change;
  - a change to a generator, extractor or configuration.

  This catches direct pushes, merges in the other repository during the transition, and changes that alter elaboration with no change to mathematical source. It refreshes the comparison against the last edition and publishes the composed migration evidence to workspaces and dependent facilities.

Publishing a workspace to `lab/*` is not integration. Such work is examined at synchronization and on request.

**Ordinary changes need no model.** An addition, or an M0 or M1 change whose migration is complete inside `main`, produces a comparison record and nothing else.

**Residual questions.** What the engine cannot settle becomes a residual question. Its key is the declarations involved plus the digest of its evidence. The rest of the bookkeeping follows from the keys:

- **Idempotency.** A comparison record is keyed by its revision pair and the tool and configuration digests. Recomputing an existing key returns the stored record.
- **Supersession.** A later push that leaves a question's evidence unchanged inherits the question's state. A push that changes its evidence supersedes it. Superseded questions are kept and marked, never deleted.
- **Interruption.** An interrupted job leaves the previous record in place, marked stale.
- **Concurrency.** Comparisons are against the merge-base and recompute when `main` moves.
- **No loops.** A dispatched specialist's own output is a revision like any other and passes the same check. A settled question is never raised again while its evidence is unchanged. A challenge to the machinery's premise goes to its owner, normally engineering, under existing authority limits. Keep the requirement visible and suppress repeat dispatch across sessions on unchanged evidence. A dispute or reframing leaves it open until settled or shown inapplicable. A genuinely new question that its revision creates goes to the dispatching commission, not back to the specialist automatically.

**Automatic dispatch, routed by the nature of the question.** When an eligible residual question arises, the session machinery requests a fresh specialist suited to the question's kind, as it already requests the Archivist for preservation. Investigators don't have to remember that any specialist exists.

| Unresolved question | Specialist |
| --- | --- |
| What should this construction be called? | Lexicographer |
| Is this the intended successor to an earlier declaration? | Lexicographer |
| Can these formulations be proved equivalent? | Formalizer |
| Does the replacement preserve what we needed? | Critic |
| What reasoning depends upon this distinction? | Architect |
| Why does this no longer compile or execute? | Migration Assistant |
| Can this be carried into the next edition? | Migration Assistant |

**Route only requirements of authorized work.** An unresolved reason and the mathematical question it raises are separate fields. A build or extraction obstruction needing diagnosis goes to the Migration Assistant. An ambiguous σ or missing successor evidence goes to the Lexicographer. A missing translation in a required chain goes to the Formalizer. A genuine unresolved preservation judgment goes to the Critic. Use the actual obstruction after deterministic checks. When no specialist question follows, report the limit. The table describes available expertise. An Architect can be asked directly, and the automatic route stays dormant until a producer can identify that question.

Exposure is information. M2/M3 effects, outrun reviews, sweep leads and dependency counts alone never create assignments. The comparison engine is the first producer. Other operations may later reuse the same kind, question key and bounded packet. Use the same kind for the self-report.

**Expertise is not authority.** The route identifies whose expertise a question needs. It never grants that specialist's operational authority. A mathematical investigation that meets an engineering problem dispatches the Migration Assistant under the investigation’s authority with a fresh participant ID. He diagnoses, proposes and refers, and names any engineering operation as a warranted action for an engineering session. The same holds in reverse for an engineering session that meets a question of naming or preservation.

| Mechanism | What it does |
| --- | --- |
| The server | Makes outstanding questions visible in compact, access-filtered results across clients, suppressing unchanged repeats |
| Claude Code hooks | Inject the instruction to dispatch, with the evidence packet, at session start, after `workspace_publish` and before a pull request is opened |
| Stop hook | Records deferral automatically for eligible questions left undispatched. Never blocks the turn or delays compaction, preservation or handoff. |

A hook cannot start a subagent itself. The session makes the dispatch because it was told to, and the hook records dispatch or deferral without asking the lead to administer it. A specialist that receives a question of another kind returns it as a referral naming the right specialist. CE-39 demonstrates that this is reliable before anything relies on it. Dispatch is bounded by the commission's authority: one dispatch per question per session, with an evidence packet of bounded size. Questions that arise with no active mathematical commission, such as direct merges or upstream changes, go to the next engineering session in the same way. Scheduled invocation stays available for later consideration. There is no hosted or paid automatic invocation.

**When dispatch is unavailable**, the question survives for the next eligible session. Mechanical work continues. The question stays visible in the pull-request check, the edition comparison, `commission_status` and `lab_status`. Nothing is treated as settled because nobody looked.

**Authority and access.** The engine runs with the read-only CI token and the server's existing job identity, and writes only comparison records. Issue each routed specialist its own participant ID with the question key as purpose, under the dispatcher's commission and within its authority. Bind returns, contributions and case exposure to that actor. A fresh ID alone cannot undo prior exposure. If issuance is unavailable, defer. Filter the packet by both participants’ access and the examination stage: bank applications as access-controlled counts, nothing sealed. It writes only in the dispatcher's workspace, and its work reaches `main` under the ordinary merge rules. Trial and C routing stay isolated. Questions of mathematical judgment beyond any specialist's remit go to the investigator or Phase C.

**Integration is refused for:**

- the existing corpus checks: build, transitive `sorry`, non-standard axioms, duplicate homes, commission labels, final-name disjointness;
- a caller in `main` that no longer elaborates;
- a declaration cited by external evidence (bank, review, Library, receipt) that disappears or changes name with no ledger entry and no recorded removal;
- a comparison that is unresolved for the change itself;
- until activation, any M2 or M3 change to a declaration of the adopted release outside a candidate.

**Visible, not blocking:**

- M2 and M3 changes after activation;
- added permitted axioms and computability changes;
- affected workspaces, instruments and consumers;
- open residual questions;
- reused names;
- σ ambiguity.

### Operations and their results

A completed pass with unresolved blocked work reports `blocked` with kept and blocked counts and refreshes the verified state. Preserve separate incomplete coverage, interruption, failed checks and tool errors. Never infer a clean whole corpus from a scoped result.

CE-38 builds the comparison engine as a callable operation. Apply decision 72 directly to its results. Other operations below illustrate the convention and confer no engineering assignment.

Every operation's result keeps three questions apart:

| Question | Example |
| --- | --- |
| **Did the operation run?** | The reconciliation completed, or it could not reach the server. |
| **What did it establish?** | The deployed server is three commits behind `main`. A check passes, skips on independent documented grounds or fails under Release rule 1. |
| **What action is warranted, under whose authority?** | Only Will may authorize adoption by exception. The failed result stands. |

A reconciliation that finds a discrepancy ran successfully: the discrepancy is its finding. A compatibility trial that establishes incompatibility has done its job even though the build failed. Release rule 1 is unchanged: a required check that could not run is recorded as a failed check, never as a skip. When operations are composed automatically, only a recoverable execution failure is retried. A finding is acted on through the warranted action, never by repeating the examination. Residual questions arise from findings the operation could not settle, with a kind, key and evidence packet.

**Evidence travels with the result.** Include the operation, inputs, revision, tool/configuration identity, scope, exclusions and routes to reproduce or inspect the result. Separate refusal, interruption and execution error from a completed negative finding. Distinguish traversal completion, returned-row completeness and total population covered. Never compute a set difference from capped rows. Report predicted impact, actual importer rebuild, corpus replay and kernel verification separately. Reuse existing receipts. Keep judgments in their existing homes (reviews, bank answers, Library assessments and returns). Lean remains the maintained mathematics. No parallel findings store.

Verify effective availability against implementation, deployment, client signature, role allowlist, session permissions and assignment authority. Tool visibility grants no permission. Judge savings by the reading and verification needed for a reliable answer, including retries and maintenance.

### Synchronization

A workspace stays pinned to its revision until its investigator synchronizes or rebases. Synchronization composes σ from the pin to the target and presents a plan before changing anything. The plan shows what σ rewrites, and what it cannot rewrite: edits to declarations that `main` also changed, names the workspace introduced that `main` has since taken, and references to reused names. Applying the plan is a verified operation by the same engine. Active work is never rewritten silently.

### Toolchain changes

A Lean or Mathlib change is a change of build input with the mathematical source held fixed. The same events apply.

**Where the defining context stops (decisions 64 and 76).** Follow Cascade-owned definitions transitively across modules and repositories. Stop at the first external constant from Mathlib or Lean (including Init and Std). Record its qualified name and structural type digest at each pinned dependency revision, including instance arguments. Use the pin to reproduce the observation. A pin change alone changes no Cascade class. Check proposed upstream renames under σ before treating them as compatible.

**What the trial checks.** Hold Cascade source fixed, build against both pins and compare the facts. All M0 is the expectation to test. The same name and type can conceal a changed operation. Keep upstream implementation and proof changes out of Cascade’s structural digest. Report each relevant upstream change once per trial, with affected declarations, scope and exclusions available on demand. Include indirect effects through an unchanged external wrapper where observable. Proof-only churn is a toolchain observation. Preserve the separate axiom and attribute checks.

- Recheck affected uses when an interface changes. For a changed implementation, inspect the relevant obligations, including reduction, executable consumers, instance selection and relied-on mathematical specifications. Reuse build, replay and evaluation evidence. A successful compile alone cannot establish behavioural preservation.
- If the relevant checks establish compatibility, retain the Cascade endpoint class. Upstream churn alone never forces an edition increase. Report finite observations at their tested scope. When a required fact cannot be checked, leave affected items unresolved, with the missing evidence named. No silent M0 and no final version while unresolved.
- A demonstrated change to a Cascade commitment follows the ordinary comparison and version rules, even with identical local syntax. In particular, changed evaluation or lost computability defaults to M3 subject to Will’s existing exception authority. Do not propagate that class automatically to all dependents.
- **Residual questions** required for the toolchain trial follow the same eligibility rules in the engineering session. Report other changes without dispatch.

For CE-39 use the weekly Routine 6 detector or a minimal equivalent. Detection emits only the event. It confers no deployment or adoption authority.

### What the machinery reports about itself

The comparison records and residual questions generate a report for each edition interval and each application (integration, synchronization, edition, toolchain). It shows:

- how many items were settled mechanically;
- how many required a model, distinguishing dispatch, return and actual settlement, with pending items visible once per question key;
- for each, the obstruction, specialist's account of the response and current disposition (open, settled or shown inapplicable).

Specialists label their own returns using a short open vocabulary. Include deterministic remedy, judgment-dependent, premise disputed and question reframed. Record independent discovery separately so it can coexist with any response or disposition. Missing labels are unknown. Show recurring challenges and discoveries alongside remedies. Only recurring, settled obstruction–remedy pairs with a reproducible deterministic remedy suggest an operation. Never promote a judgment, dispute, reframing or discovery on frequency alone. These counts are leads, never scores. The report counts items, not tokens, workers or cost. The aim is that the environment gets cheaper to operate as its mathematics is better understood.

### Responsibilities in edition preparation

| Who | Responsibility |
| --- | --- |
| **Phase C** | Judges from the comparison against the last edition whether to recommend an edition, and what it includes or exceptionally excludes |
| **The Migration Assistant** | Once authorized, invoked by the edition machinery. It prepares and checks the candidate (branch, build, kernel checks, runtime bundle, registration), produces the comparison and the migration package, and computes the proposed number. It never judges meaning. |
| **Will** | Adopts, and rules on exceptions |
