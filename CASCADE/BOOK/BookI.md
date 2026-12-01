# Cascade, Book I — Exact Answers about Partially Known Situations

## How to read this book

An inspector writes: *water below the supply line; the furnace is probably atmospheric; the return duct seems to
connect to the supply plenum somewhere behind the panel.*  Every clause is incomplete in its own way.  "The supply
line" may not pick out the pipe that leaks.  "Probably atmospheric" is a classification with its own evidence.
"Connects somewhere behind the panel" is a statement about structure that has not been decomposed.  This book asks
what can be said **exactly** about such a situation, and answers in three steps.

* What is represented is never the house but a **family of admissible situations** — the interpretations or
  completions compatible with what has been declared and observed.
* What a question receives is the set of answers it takes across that family, its **answer field**.
* What a procedure does is stated against that field: it is proved to return it on a stated class of questions, or it
  **refuses** in a way that cannot be mistaken for an answer.

Nothing in the mathematics depends on what the situations are made of.  The record above is about a house; the same
theorems apply to a family of interpretations of a catalogue, of a clinical note, or of a timetable, and to families
whose members are graphs, relational structures or pairs of local parts.

**The route through the book.**  Chapter 1 works through a two-pipe example in ordinary language.  Chapters 2 and 3
make it exact: answer fields, verdicts and refusals; descriptions, bearers, attributions and the three report
policies.  Chapters 4–9 are the **algebra of families**: restriction, revision and widening, splitting, expansion
(Chapter 4, with the four laws of the answer field that explain them); projection, products and correlation
(Chapter 5); views and sameness relative to a question language (Chapter 6); hulls and the two-search principle,
with its general form, the bracket theorem, and inner and outer families (Chapter 7); readings of an open parameter
(Chapter 8); and what an answer rests on — supports, and added supply (Chapter 9).  Chapter 10 treats reuse
and assembly: when meeting at a middle value is enough, routes through a separating interface, and gluing families
along an interface.  Chapters 11–12 give the general language of questions and the two searches along homomorphisms
and polarities.  Chapter 13 is about partial presentations with unboundedly many undeclared parts, Chapter 14 about
the information a question needs, and Chapter 15 about exact answers and executable reasoning, including what a
reply rests on.  Chapter 16 states what the book establishes and what it does not.

**What Book II treats.**  This book does not say how situations are organized.  Its structural relations — which
part a bearer is a constituent or member of, what it reaches — are read through any supplier (Chapter 3), and every
theorem holds whatever the supplier is.  Book II constructs suppliers: interpreted organizations, after Harel's
higraphs, with constituency and membership, bearers that are not blobs, and the limits of the higraph's edge clause
(Book II Chapter 2); classifications by several perspectives (Chapter 3); what survives reorganization (Chapter 6);
and inquiry over one fixed organization or over alternatives — `which` questions, formal supply of an organization's
meanings, the reference evaluator and its relevance closure, observation schemas and `Cascade.inquire`, counting, and
the public entry `Cascade.ask` (Chapter 9).  The third clause of the inspector's record, structure behind a panel that
has not been decomposed, is Book I's Chapter 13 (open presentations), with organizations whose holders have unboundedly
many unnamed portions in Book II Chapters 7 and 8.

**The Lean library beside the book.**  The book explains; the library states and proves.  Every result stated as a
theorem has a declaration, checked by the Lean 4 kernel with no `sorry` and only the axioms `propext`,
`Classical.choice` and `Quot.sound`.  In the running text a declaration is named only where the name helps; each
chapter ends with a **map** of the declarations that carry its claims, by topic.  *Convention* marks a choice of
representation, *remark* an interpretation, *limit* the boundary of what is proved or computed.

| you want | import |
|---|---|
| the families and answer fields of Chapters 2 and 4–9, alone (without their reference instances) | `BookI.Families` |
| all the mathematics of this book | `BookI` |
| to ask a question and get a certified answer | `Cascade.Public`, then `Cascade.ask` (or `Cascade.askScoped` for what the answer rests on); both are described in Book II §9.4–9.5, the settings they dispatch to in Chapter 15 |
| every procedure, with its cost and refusals | `Cascade.Technical` (described in `OPERATIONS.md` and `technical/`) |
| the worked cases and countermodels | `Cascade.Cases` (described in `CASES.md`) |

`PRIOR_ART.md` states what is taken from earlier work and how exactly it corresponds; `INDEX.md` lists every module
by layer.

## Contents

1. An incomplete record
2. Questions and answer fields
3. Descriptions, bearers and attributions
4. The algebra of families
5. Projection, products and correlation
6. Views, abstraction and sameness
7. Hulls and the two-search principle
8. Readings of an open parameter
9. What an answer rests on
10. Reuse and assembly: middles, interfaces and summaries
11. A general language of questions
12. Two searches along homomorphisms and polarities
13. Partial presentations
14. The information a question needs
15. Exact answers and executable reasoning
16. What Book I establishes, and what it hands forward

Notation

---
## 1. An incomplete record

### 1.1 What the record leaves open

Take the first clause alone: *water below the supply line*.  Suppose the inspector could see two pipes, A and B, and
the record does not say which of them "the supply line" is.  Three different kinds of thing are in play, and the
whole book keeps them apart.

* **"The supply line"** is a **description**: something a question can be about.  It comes with a closed list of
  **candidate bearers** it may denote — here pipe A and pipe B.  Being available for questions does not mean that
  anything answers to it.
* **Pipe A** and **pipe B** are **bearers**: what descriptions may denote and what attributes, such as *leaking*,
  are values of.
* **"Water below the supply line"** is an **attribution**: a claim, made by a source, about whatever the description
  denotes.  Whether it constrains anything depends on the **policy** attached to its source.

An **interpretation** fixes everything the record leaves open: which bearer the description denotes, which bearers
exist, and the value of every attribute of every bearer.  Read strictly, the report says that the supply line
denotes something and that this thing leaks.  The interpretations that respect it form the **family of admissible
situations**.  Ignoring bearers other than A and B, and whether the pipe not denoted exists, there are four:

| situation | "the supply line" denotes | A leaks | B leaks |
|---|---|---|---|
| 1 | A | yes | yes |
| 2 | A | yes | no |
| 3 | B | yes | yes |
| 4 | B | no | yes |

### 1.2 What a question receives

A question is asked of every admissible situation at once, and its exact answer is the set of answers it takes
across the family — its **answer field**.

* "Does the supply line leak?" — *yes* in all four situations.  The field is {yes}: the answer is **determined
  yes**.
* "Does pipe A leak?" — *yes* in 1–3, *no* in 4.  The field is {yes, no}: **underdetermined**.  The record does not
  warrant *yes*, and it does not warrant *no*.
* "Is the supply line pipe A?" — underdetermined as well, although every situation has a leaking supply line.

The classification of a field — empty, determined, underdetermined — is a **verdict**.  Two other outcomes must not
be confused with it.

* If the input were inconsistent — the report read strictly together with a constraint "neither pipe leaks" — the
  family would be empty and every question would receive **no admissible situation**.  That is not a vacuous
  certainty: nothing at all is certified.
* "Does the drain line leak?", asked of an input that declares no description "the drain line", is not answered *no*.
  It is **refused** as out of scope.  A refusal is a fact about a procedure, not about the family.

### 1.3 What the policy changes

Suppose the report comes from a source whose reports are only **recorded**.  Then it constrains nothing: every
interpretation in which the supply line denotes A or B is admissible, and "does the supply line leak?" becomes
underdetermined.  A third policy, *if it denotes, it leaks*, differs from the strict one only when the description
may denote nothing; add "nothing" to the candidate list and the three policies give three different families and
three different fields.  What a record warrants depends on how its reports are taken, and that is supplied, not
discovered.

### 1.4 What the rest of the book does with this

The example is small, but every later idea is already in it.  The family, not a list of separately possible facts,
is the object of inference: the pairs (denotes A, A leaks) and (denotes B, B leaks) go together, and a summary that
kept only "the supply line is A or B" and "A may or may not leak" would lose that.  Accepting a new observation
removes situations; changing a policy or adding a candidate can add them; describing the pipes more finely
replaces each situation by several; and an answer can be computed from a few well-chosen situations only under
exact conditions.  The rest of the book states each of these precisely, proves it, and says where it fails.
## 2. Questions and answer fields

The example of Chapter 1 had four situations and a few questions.  This chapter fixes the general objects.  Nothing
here depends on what situations are: they may be interpretations of descriptions, completions of a partial
drawing, relational structures, or anything else.

### 2.1 The answer field

A **situation** is an element of a type `M`.  A **family** is a set `Γ` of situations declared admissible.  A
**question** is any map `q : M → A` into a type of answers.  Its exact answer over `Γ` is the set of answers it takes
across the family, the **answer field**

  Field(Γ, q) = { q(m) | m ∈ Γ },

the image of the family along the question (`Cascade.Answer.Field`).  Exactly one of three cases holds.

* **No admissible situation.**  The field is empty, and this happens exactly when the family is empty.  Nothing is
  certified — not *a*, not its negation.
* **Determined *a*.**  The family is nonempty and every member answers *a*; equivalently, the field is {a}.
* **Underdetermined.**  Two members give different answers, each realized by a member.

An answer is never a procedure's output by definition.  It is this field, defined from the family; procedures are
proved to return it.  And an empty family is not a vacuous certainty: a determined answer requires a member.

*Example (a bibliography).*  An unsigned pamphlet is attributed to "the author of the Letters"; the bibliography lists
two candidates, and only one of them lived past 1790.  Over the family of attributions the bibliography allows, "did
the author live past 1790?" is underdetermined; accept the evidence that the pamphlet cites a book of 1791 and the
family shrinks to the situations in which the author is the one who lived past 1790, and the same question is
determined *yes*.  Accept instead evidence that contradicts both candidates and the field is empty.

### 2.2 Polar questions, presupposition and *inapplicable*

A **polar question** is a pair ⟨presupposition, body⟩.  In a situation where the presupposition holds its answer is
*yes* or *no* according to the body; where the presupposition fails its answer is **inapplicable** — a third value,
not *no*.  The three values partition the admissible situations.  Coding presupposition failure as *false* would
merge a determined *inapplicable* with a determined *no*.

The classification of a polar field is a **verdict**: no admissible situation; determined *yes*, *no* or
*inapplicable*; or underdetermined, recording which of the three answers are possible.  A verdict is computed from
the set of possible answers and from nothing else.

Polar questions are not the only kind (Chapter 3 describes `which` questions, and Chapter 11 a general language of
questions).

### 2.3 Refusal is not an answer

A procedure may decline to answer: the input is malformed; the question uses vocabulary that is out of scope; the
procedure does not decide this kind of question; a meaning the question needs is missing; or a declared **allowance**
— a bound on the resources the procedure may use — was reached.  A refusal carries no information about the
family: the same refusal is sound for a determined family and for an underdetermined one.

Two outcomes need a word.  An **exhausted** search, one that met its allowance, is a refusal of the resource kind;
reporting it as underdetermination would violate the contract.  A **one-sided** answer "*a*, if anything is
admissible" is the honest result of evaluating a superset of the family without certifying that the family is
nonempty.  It may not be upgraded to a verdict, because on an empty family the superset's answer is wrong.

So three things are kept apart: an **empty field** is a fact about the family (it is inconsistent); an
**inapplicable** answer is a value realized by situations in which the presupposition fails; a **refusal** is a
fact about a procedure and says nothing about the family.

### 2.4 Listed families, and certain answers

When a family is an explicit finite list, its verdict is computed by evaluating every member, and the computed
verdict agrees with the field of the listed set.  Most families of interest are not finite lists, and much of this book
is about computing fields without listing families.

*Remark (certain answers).*  The certain answer to a query over an incomplete database is the intersection of its
answers over the represented worlds [Libkin 2015].  For answer types with at least two values, the certain answer
is {a} exactly when the field is determined *a*, and empty exactly when it is underdetermined; it forgets which
answers occur, which the field keeps.  Certain answers only grow as the family shrinks.  And an inconsistent input makes every answer classically certain, while its
field is empty and the verdict says that nothing is admissible.  *Convention.*  A family is declared; nothing in this
book constructs a family from physical evidence.

**Map.**  The field and its three cases: `Cascade.Answer.Field`, `Cascade.Answer.Field.mem_iff`,
`Cascade.Answer.Field.eq_empty_iff`, `Cascade.Answer.Field.determined_iff`, `Cascade.Answer.Field.underdetermined_iff`,
`Cascade.Answer.Field.trichotomy`, `Cascade.Answer.Field.determined_not_underdetermined`.  Polar answers and
verdicts: `Cascade.Ans`, `Cascade.Poss`, `Cascade.Verdict`, `Cascade.Verdict.ofPoss`,
`Cascade.Verdict.ofPoss_noAdmissible_iff`, `Cascade.Verdict.ofPoss_determined_iff`.  Refusals and one-sided answers:
`Cascade.Listed.Outcome`, `Cascade.Listed.Outcome.Sound`, `Cascade.Listed.unsupported_uninformative`,
`Cascade.Listed.oneSided_of_superset`, `Cascade.Listed.oneSided_not_verdict`.  Listed families: `Cascade.Listed.eval`,
`Cascade.Answer.Field.listedEval_noAdmissible_iff`, `Cascade.Answer.Field.listedEval_determined_iff`,
`Cascade.Answer.Field.listedEval_underdetermined_iff`.  Certain answers: `Cascade.PriorArt.Incomplete.certVal`,
`Cascade.PriorArt.Incomplete.mem_certVal`, `Cascade.PriorArt.Incomplete.certVal_eq_univ_iff`,
`Cascade.PriorArt.Incomplete.certInter_eq_sInter_image`,
`Cascade.PriorArt.Incomplete.certInter_antitone`, `Cascade.PriorArt.Incomplete.certain_of_empty`.
Further declarations of this chapter, not cited above: `Cascade.Listed.Agree.trans`.
## 3. Descriptions, bearers and attributions

Questions are about descriptions — "the supply line", "the furnace in the utility room" — not about bearers chosen in
advance of the evidence.  This chapter states exactly what a record of descriptions and reports determines, and
what it leaves to be supplied.  A reference input is one way of generating a family; Chapter 4 uses it for some
instances, and the theorems of Chapters 4–9 hold for any family.

### 3.1 Descriptions, bearers and interpretations

A **description** is something a question can be about.  Descriptions form a declared finite set, and each comes
with a finite, closed **candidate list**: candidate bearers, and possibly *nothing*.  A description may denote nothing
only when *nothing* is on its list — a sharper statement than "may always fail to denote", and the one the two-pipe
table of §1.1 uses: there *nothing* was not listed, so every situation had the supply line denote a pipe.  A **bearer** is
what a description may denote and what attributes are values of; bearers are bare tokens, and their type says
nothing about pipes, furnaces or people.

An **interpretation** (a *world*) assigns to each description one of its candidates, assigns existence to
bearers, and assigns attribute values to bearers.  **Denotation implies existence**: a description that denotes,
denotes something that exists in that interpretation.  A description that denotes nothing is represented; a
description that denotes a thing outside the modelled domain is not — a *convention* of the representation, not a
thesis about reference.  Attribute values are Booleans; units, tolerances and probabilities are not represented.

**Co-reference** is relative to one interpretation: two descriptions co-refer when both denote and denote the same
bearer.  It is a *partial* equivalence — symmetric and transitive, and reflexive exactly on the descriptions that
denote; a description that denotes nothing co-refers with nothing, not even itself.  Nothing identifies bearers
*across* interpretations: two interpretations may use one token for different things.  So co-reference can be
certain while the bearer is open — two descriptions constrained to co-refer, each able to denote bearer 0 or bearer
1, co-refer in every admissible interpretation, and which bearer they denote is not determined.  Questions are
therefore never "which bearer is this?" asked in advance; they are "across the admissible interpretations, what can
this description denote, and what follows?"

### 3.2 Attributions and the three policies

An **attribution** (a **report**) is a claim made by a source about what a description denotes: attribute *a* of
its bearer has value *v*.  A report can exist whether or not its description denotes the thing the source had in
mind.  What a report imposes is fixed by the **policy** attached to its source:

* under `record` it imposes nothing;
* under `ifDenotes` the claim holds *if* the description denotes;
* under `strict` the description denotes and the claim holds.

These policies have exactly their stated effect.  Reports whose sources are only recorded constrain nothing.  A
strict report implies its conditional reading, not conversely, and forces denotation.  Two strict reports with
conflicting values about one attribute forbid their descriptions to co-refer — a consequence of the strict policy,
not evidence that two observers saw different things.  *Example.*  Take one description *d* whose candidates include *nothing*, read as a polar
question "does the attribute hold of what *d* denotes?", presupposing that *d* denotes.  One report gives the possible answers {yes, no, inapplicable} under
`record`, {yes, inapplicable} under `ifDenotes`, and determined *yes* under `strict`: the three policies are
distinguished by the field, and *inapplicable* is an answer a policy can remove.

### 3.3 Structure is supplied

A question may also ask how bearers stand to the wholes of some structure.  The formula language has four
**structural relations**: a bearer is a *constituent* of a whole, a *member* of a whole, a constituent of a named
*component* of a whole, or *reaches* a whole within a bound.  Their meaning is not defined here.  It is given by an
**atom supplier** — any four relations of these shapes, with no law relating them — over a declared finite set of
wholes.  For instance, a supplier over the wholes 0 … 5 may say that bearers 0
and 1 are constituents of whole 3, that bearer 1 alone is a member of whole 5, that whole 3 has no named components,
and that bearer 0 reaches whole 5 within two steps — and nothing else.  Different suppliers give the same words
different meanings, and a family may let the supplier vary.  This book fixes no
supplier; where suppliers come from is said in the opening, under "How to read this book".

A formula reads a supplier only at the **keys** it mentions — "constituent of whole 3", "reaches whole 5 within 2"
— its definitional laws included, and only at bearers some description can denote.  Hence two suppliers that agree
there, and at the keys the input's constraints and definitional laws read, give the question the same possible answers
and the same verdict.  Adding facts about one whole changes no answer to a question when neither the question nor the
input's constraints and laws read that whole.

### 3.4 Inputs, constraints and laws

A **reference input** declares descriptions and their candidate lists, reports with their sources' policies,
**constraints**, and **definitional laws**.  An interpretation is **admissible** for the input, under a supplier,
when every description denotes one of its listed candidates, denotation implies existence, every constraint
holds, and every report holds to the extent its policy demands.  The admissible interpretations form the input's
**admissible family**; the answer of a polar question in one interpretation, and its semantic verdict over the
family, are defined classically from it, and not from any procedure.  Two consequences of the definition matter
throughout.

* **Candidate lists are closed.**  Admissible interpretations use only listed candidates.  Adding a candidate is an
  operation on the input that can only widen the family; an earlier answer does not silently anticipate it.
* **Constraints and laws do different things.**  A constraint restricts the family.  A definitional law names a
  formula that questions may call: appending laws changes no family when the constraints call only the laws already
  present, nor the answer in any interpretation of a question that calls only those.  A regularity meant to rule out
  arrangements is therefore supplied as a constraint, and its warrant is the supplier's.  The semantics reads a call
  of a law that has not been supplied as false, so whether every called law is supplied must be checked before a
  question is evaluated: such a question is out of scope, and it is never answered as if the law were false.

**Admissibility does not mention the question.**  A qualification inside a question — "some declared description
that is a pipe *in this interpretation*" — is evaluated within each interpretation; a candidate that fails it in one
interpretation does not delete that interpretation.  Imposing the qualification as a constraint instead is a
different input, and it can change the answer (*remark*: the constraint removes the interpretations in which the
candidate fails the qualification, and with them the answers they give).

**Which questions.**  A **which** question `which κ p` asks which declared descriptions satisfy `p` among those
satisfying a qualification `κ`, evaluated as above within each interpretation; its exact answer gives, for each declared
description, the verdict of "is it an answer?".  It is not a polar question and is never answered as one.

**What a formula can see.**  A formula's meaning depends on an interpretation only through the references of
descriptions, existence, and the attributes of referents; so changing an attribute of a bearer that no description
refers to preserves admissibility and every answer.  Hence (a remark) a nonempty admissible family is infinite: candidate
lists are finite, so infinitely many bearers are reached by no description, and their attributes can take any value.

**Map.**  What a formula can see: `Cascade.Reference.fsemA_local`, `Cascade.Reference.unreferred_invisibleA`.
Interpretations and admissibility: `Cascade.World`, `Cascade.Reference.InputA`,
`Cascade.Reference.AdmissibleA`, `Cascade.Reference.fsemA`, `Cascade.Reference.answerOfA`,
`Cascade.Reference.semanticAnswerA`; closed lists and laws: `Cascade.Reference.AdmissibleA.dom`,
`Cascade.Reference.admissibleA_addCandidate`, `Cascade.Reference.admissibleA_appendLaws_iff`,
`Cascade.Reference.answerOfA_appendLaws`.  Policies: `Cascade.Policy`, `Cascade.reportHolds`, and their consequences
(`Cascade.Reference.admissibleA_record_inert`,
`Cascade.Reference.reportHolds_strict_imp_ifDenotes`, `Cascade.Reference.reportHolds_ifDenotes_not_strict`,
`Cascade.Reference.strictA_forces_denotation`, `Cascade.Reference.strictA_conflict_forbids_coref`).  Co-reference:
`Cascade.Reference.corefA`, `Cascade.Reference.corefA_symm`, `Cascade.Reference.corefA_trans`,
`Cascade.Reference.corefA_refl_iff`, `Cascade.Reference.CorefOpen.coref_certain_bearer_open`.  Structure:
`Cascade.Fml`, `Cascade.Reference.Atoms`, `Cascade.Reference.Key`, `Cascade.Reference.Atoms.holds`; locality
`Cascade.Reference.fsemA_congr`, `Cascade.Reference.semanticAnswerA_congr`.
Further declarations of this chapter, not cited above: `Cascade.Reference.fsemA_coref_iff`.
## 4. The algebra of families

Chapter 2 fixed what an answer is.  This chapter asks what happens to answers when the family changes.  Every
operation below acts in one of two ways, and the difference must not be blurred.

* Some operations change **which situations are allowed**: accepting evidence, revising an assumption, adding a
  candidate.  The family changes, and so may the answer.
* Some operations change **how the family is represented or questioned**: splitting it into cases, expanding it
  with new vocabulary, viewing it through an abstraction.  The family's meaning for the old questions is meant to be
  preserved, and each such operation comes with an exact statement of what it preserves, on which questions, under
  which premise.

The results hold for families of any kind of situation and questions with any answer type.  They are first stated
operation by operation, as they are used; §4.5 then shows that four laws of the answer field explain all of them.

### 4.1 Restriction: accepting evidence

Restricting `Γ` by a condition `e` keeps the members satisfying `e`; write `Γ|e`.  Restriction can only shrink the
field: Field(Γ|e, q) ⊆ Field(Γ, q).  So a determined answer survives every restriction that leaves the family
nonempty, and if the restriction empties the family the answer becomes *no admissible situation* — never a different
confident answer.  Restrictions commute and compose as conjunctions.

Restriction is not injective: two different families can have the same restriction.  So a restriction cannot be
undone from its result.  Retracting evidence needs the family as it was before the evidence, and a procedure that has
kept only the restricted family cannot recover it.

### 4.2 Revision and widening

Revision is not restriction.  Introducing situations widens the family, and by the union law of §4.5 the field of
`Γ ∪ N` is the field of `Γ` together with the field of `N`.  Adding a candidate to a description's list is an instance:
every old situation stays admissible, so the field can only grow.  So adding a candidate can reopen a
determined answer, and it can recover from an empty family, which no restriction can.  Relaxing a source's policy,
removing a report, and dropping a constraint likewise **widen** the family — immediately from the definition of
admissibility (§3.4), of which each is one conjunct, and from the implications between policies (§3.2).  Replacing one family by another
arbitrary one — revising an assumption — has no monotone guarantee at all.

So the monotonicity facts are exactly these.  Under restriction, the field shrinks, and determined answers persist or
become empty.  Under widening, the field may grow, and nothing persists in general.  A general revision is neither.
Laws that only define vocabulary change no family when the constraints call only laws already present; constraints
restrict.  A determined verdict is relative to the
information state that produced it.

### 4.3 Splitting into cases

Splitting `Γ` on a condition `c` gives two restrictions whose union is `Γ`, and the field of `Γ` is the union of
their fields:

  Field(Γ, q) = Field(Γ|c, q) ∪ Field(Γ|¬c, q).

This is the algebraic form of case analysis, and it is exact: no answer is gained or lost.  It is what licenses
computing an answer as a join over a finite cover of alternatives — a disjunction split into its disjuncts, a
reference assignment fixed per case — provided the cases together are exactly the family.  Materializing one
member, picking one situation and asking the question of it, gives a member of the field, not the field; it is
evidence of possibility only.

### 4.4 Expansion: adding vocabulary

Expanding a family interprets new vocabulary in each member: `m` is replaced by the pairs `(m, x)` with `x` drawn
from a set `I(m)` of interpretations of the new vocabulary at `m`, and old questions are asked through the first
projection.  The governing theorem is a premise and an equivalence.

* If every member has at least one expansion, every old question keeps its field.
* Conversely, keeping the field of *every* old question at once is equivalent to that **coverage**.
* For one fixed question coverage is not necessary.
* Without coverage a member silently disappears, and an old open question can become determined.

Over listed families the same theorem says: a *partial* new name — one that may denote nothing — always has an
interpretation, so it keeps every determined verdict of the old family; a *total* new name, which must denote, is not, since a member with no bearer
to denote has no expansion.  And a constraint on the expanded family (an admissibility law) may legitimately change old answers.
Conservativity is a property to prove, never a consequence of "only adding vocabulary".

*Remark.*  The same theorem governs time-like extensions.  Pairing each present member with the successors that a
supplied transition contract allows is an expansion, so it preserves every present answer exactly when every member
has a successor, and two different contracts give different futures for one present family.  Book I proves no more
than that about change, and claims no theory of state.

### 4.5 Why these operations behave as they do: the laws of the field

Because the field is an image, four laws govern it.

| law | statement |
|---|---|
| monotone | `Γ ⊆ Γ'` gives Field(Γ, q) ⊆ Field(Γ', q) |
| unions | Field(Γ ∪ Γ', q) = Field(Γ, q) ∪ Field(Γ', q) |
| trace | Field(Γ', q ∘ τ) = Field(τ(Γ'), q) for a map τ |
| locality (of the field) | questions that agree on `Γ` have one field |

The operations above are these laws applied to particular relations between families.  Restriction is monotonicity
for `Γ|e ⊆ Γ`.  Splitting is the union law for `Γ|c ∪ Γ|¬c = Γ`; in the library its proof is two rewrites, the
union law and the identity of the branches.  Expansion is the trace law: old questions are asked through the first
projection, whose image is exactly the part of the family that has an expansion, so coverage is the condition that
this image be the whole family.  A view, in Chapter 6, is the trace law together with locality.

The laws also say what one question can and cannot detect.  Two families have included (or equal) fields for
**every** question exactly when the families are included (or equal) — the identity question sees everything.  For
one fixed question there is no such converse: a constant question has the field {a} over every nonempty family, so
it cannot tell a family from any nonempty part of it.  That is why "for one fixed question coverage is not
necessary" in §4.4, and it is the source of most of the precise statements below: what an operation preserves is
stated for every question, or for a stated class, never for "the question at hand" alone.

**Acts and their traces.**  Many acts of supply produce a new family `Γ'` over a different type, together with a
**trace** `τ` saying which old situation each new one describes — an expansion, a finer description, the
interpretation of a new word.  By the trace law every old question sees the image τ(Γ'), so what the act does to
every old question is fixed by comparing τ(Γ') with `Γ`: the act is **restricting** (τ(Γ') ⊆ Γ), **conservative**
(τ(Γ') = Γ) or **reopening** (otherwise).  Each class is characterized by its effect on every old question, and
every act is exactly one of conservative, properly restricting and reopening.  Restricting acts compose, and so do
conservative ones; reopening acts do not (*remark*: under the identity trace, {1} reopened to {2} and then to {1} is
conservative overall), and a reopening followed by
a restriction can be conservative overall.

**Evidence in the new vocabulary.**  Evidence stated in new vocabulary acts on old questions as the acceptance of its
**shadow**, the old situations some expansion of which satisfies it.  It cannot be moved before the expansion that
introduces its vocabulary; evidence in the old vocabulary can.

*Example.*  Over `Bool`, let `Γ = {true}` and `Γ' = {true, false}`.  The identity question separates them; the
constant question does not.  Accepting "= true" on `Γ'` is restricting and gives back `Γ`; introducing `false` into
`Γ` is reopening; expanding `Γ'` by interpretation sets that are nonempty at `true` and empty at `false` is not
conservative — its trace image is `{true}` — though the constant question cannot tell.

**Map.**  Restriction: `Cascade.Family.restrict`, `Cascade.Family.restrict_field_sub`,
`Cascade.Family.restrict_determined`, `Cascade.Family.restrict_comm`, `Cascade.Family.restrict_restrict`,
`Cascade.Family.restrict_idem`, `Cascade.Family.restrict_not_injective`.  Widening and revision:
`Cascade.Reference.admissibleA_addCandidate`, `Cascade.Supply.introduce_field`, `Cascade.Supply.introduce_reopens`, `Cascade.Supply.introduce_from_empty`,
`Cascade.Family.revise_not_monotone`.  Splitting: `Cascade.Family.split_merge`, `Cascade.Family.split_field`,
`Cascade.Family.materialize_mem`, `Cascade.Family.materialize_not_exact`.  Expansion: `Cascade.Family.expand`,
`Cascade.Family.fst_image_expand`, `Cascade.Family.expand_field`, `Cascade.Family.expand_cover_iff`,
`Cascade.Family.expand_all_questions_iff`, `Cascade.Family.expand_fixed_not_necessary`,
`Cascade.Family.expand_needs_premise`, `Cascade.Listed.partial_name_conservative`,
`Cascade.Listed.empty_expansion_not_conservative`, `Cascade.Listed.law_changes_old_answer`.  The
laws: `Cascade.Answer.Field.mono`, `Cascade.Answer.Field.union`, `Cascade.Answer.Field.comp`,
`Cascade.Answer.Field.congr`, `Cascade.Answer.Field.subset_iff_forall`, `Cascade.Answer.Field.eq_iff_forall`,
`Cascade.Answer.Field.const_of_nonempty`, `Cascade.Answer.Field.fixed_question_blind`.  Traces:
`Cascade.Supply.Restricting`, `Cascade.Supply.Conservative`, `Cascade.Supply.Reopening`,
`Cascade.Supply.restricting_iff`, `Cascade.Supply.conservative_iff`, `Cascade.Supply.reopening_iff`,
`Cascade.Supply.act_trichotomy`, `Cascade.Supply.restricting_comp`, `Cascade.Supply.conservative_comp`,
`Cascade.Supply.reopen_then_restrict_conservative`, `Cascade.Supply.fixed_question_not_restricting`,
`Cascade.Supply.expand_conservative_iff`; the shadow `Cascade.Supply.shadow`, `Cascade.Supply.trace_admit_new`,
`Cascade.Supply.old_fields_after_new_evidence`, `Cascade.Supply.admit_new_not_commuting`,
`Cascade.Supply.admit_expose_comm`.
## 5. Projection, products and correlation

A situation often has parts — the reference of a description, the value of an attribute, the truth of a report, the
local values at the nodes of a structure — and a family is then a set of joint assignments.  Within one situation the
parts are correlated, and a summary that keeps only each part's possible values loses the correlation.  This chapter
states exactly what can be answered from a part and what cannot.

### 5.1 The joint family is not the product of its marginals

For any family `Γ` and two questions `q₁`, `q₂`, the field of the paired question lies inside the product of the
separate fields:

  Field(Γ, ⟨q₁, q₂⟩) ⊆ Field(Γ, q₁) × Field(Γ, q₂).

The inclusion can be strict.  It is an equality when `Γ` is a product `Γ₁ × Γ₂` and `q₁`, `q₂` read the two factors
respectively; it can still be strict over a product when both questions read one factor.  Suppose only two pairs
occur: (pipe A, leak) and (pipe B, condensation).  "A or B" and "leak or condensation" together suggest the crossed
pairs (A, condensation) and (B, leak), which never occur; a question about the correlation is determined over the
family and underdetermined over the product of its marginals.

### 5.2 Projection and product locality

* **Projection is exact without any independence premise.**  For any joint family, coupled or not, a question that
  reads only one coordinate has the verdict it has over the projection of the family onto that coordinate.  This is
  the trace law, with the projection as the trace.
* **Product locality needs nonempty factors.**  Over an independent product, a question about one factor has that
  factor's verdict, computed without forming the product — provided every other factor is nonempty.  An empty factor
  empties the product, and with it every answer.

### 5.3 Two ways of ignoring correlation, erring in opposite directions

* **Recombining marginals** gives a superset of the joint family.  So it never produces a wrong *determined* answer
  over a nonempty family; its failure is false underdetermination.
* **Ignoring a coupling that leaves nothing admissible** errs the other way: one factor evaluated alone can give a
  determined answer where the truth is that nothing is admissible.

Both are instances of an asymmetry that recurs throughout the book.  Dropping admissible situations — an
under-approximation — can produce a wrong determined answer.  Evaluating a superset of a **nonempty** family — an
over-approximation — never produces a wrong determined answer, though it can hide one; over an empty family its answer
is only one-sided.  Chapter 7 states the general form: what an inner and an outer family settle about the family
between them.

### 5.4 Tree-structured families and the separator theorem

Correlation is not always an obstacle to local computation.  **Coupled chains** — parts `f₀, …, f_{m−1}` coupled by
a constraint between neighbours — form a joint family that is a subset, in general proper, of their product.  Backward
messages compute the feasible first values, forward messages the feasible last values, and the exact feasible values
at any position come from the two sides, which interact only through that position's value: any question about the
position has the verdict it has over those values.  **A cycle is not a chain**: three parts with values {0, 1} and
"adjacent ones differ" leave the first part open as a chain, while closing the cycle leaves no admissible situation.
A procedure that sees only chain coupling would report an open question where nothing is admissible.

The same holds on every tree, of which chains are the paths.  Place parts at the nodes of a finite rooted tree, each
with a list of local values, and couple neighbours by a compatibility on each tree edge.  The joint family is a subset,
in general proper, of the product of the local lists.  A bottom-up pass computes, for every subtree, its **message**: exactly
the values of its root that extend to the whole subtree.

> **Separator theorem.**  The feasible values at a node are the local values compatible, for each neighbour, with that
> neighbour's message: the subtrees interact only through the node's value.  A question about one node has the
> verdict it has over that node's feasible values.

After the pass a top-down choice never backtracks, and consistency of every tree edge in both directions is already
global consistency (in one direction it is not).  The procedure that returns a node's verdict performs at most
`Σ |D_u|·|D_v|` compatibility evaluations over the tree edges `{u, v}`, where `D_u` is the list of local values at
`u`, a bound that is attained, and it never lists the joint family.  The messages keep the correlation that the
product of the node fields loses.  Stored messages off the path from a changed node to the root may be reused; a stale
message on that path answers wrongly.  *Prior art:* backtrack-free search on tree-structured constraint networks
[Freuder 1982], adapted.

*Limit:* no exact procedure for cyclic coupling other than the general evaluators is claimed; questions about two
nodes at once are not treated.

**Map.**  Pairing: `Cascade.Family.pair_field_sub`, `Cascade.Family.pair_field_strict`,
`Cascade.Family.pair_field_product`, `Cascade.Abstraction.marginals_not_sufficient`.  Projection and products:
`Cascade.Decomposition.eval_proj`, `Cascade.Decomposition.eval_proj_snd`, `Cascade.Decomposition.eval_prod_fst`,
`Cascade.Decomposition.eval_prod_snd`, `Cascade.Decomposition.prod_premise_needed`.  The two errors:
`Cascade.Decomposition.subset_marginalProduct`, `Cascade.Decomposition.marginal_product_sound`,
`Cascade.Decomposition.corr_cross_query`, `Cascade.Decomposition.emptyCoupling_local_vs_joint`,
`Cascade.Decomposition.under_wrong_definite`, `Cascade.Decomposition.over_hides_definite`.  Trees:
`Cascade.TreeFamily.Tree.joint`, `Cascade.TreeFamily.Tree.separator`, `Cascade.TreeFamily.Tree.separator_at`,
`Cascade.TreeFamily.Tree.eval_local`, `Cascade.TreeFamily.Tree.eval_local_at`, `Cascade.TreeFamily.Forest.extend_complete`,
`Cascade.TreeFamily.Tree.feasibleAt_of_consistent`, `Cascade.TreeFamily.Tree.fieldAt_correct`,
`Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`, `Cascade.TreeFamily.Tree.refreshFeasible_eq`.  Chains:
`Cascade.Decomposition.eval_chain_local`, `Cascade.Decomposition.headsCost_le`,
`Cascade.Decomposition.odd_cycle_not_chain`.
## 6. Views, abstraction and sameness

To answer a question one rarely needs the whole situation: a view of it suffices.  This chapter asks when a view
suffices, whether it stays sufficient as evidence arrives, what it means for two situations to be "the same", and
when an observation that settles a question is only the question in disguise.

### 6.1 Views and abstraction

A **view** `α : M → V` is **sufficient** for a question `q` on a family when `q` factors through it there,
`q = q' ∘ α` on `Γ`; then the field of `q` on `Γ` equals the field of `q'` on the image of `Γ` — the trace law of
§4.5 together with locality.  Sufficiency is relative, and four boundaries make that precise.

* **The view must be applied to the joint family.**  A view of the product of marginals is not a view of the
  family; and a local answer computed on a part needs a global check that the rest is consistent.
* **Sufficient now need not mean sufficient after an update.**  A view that identifies two situations can be
  sufficient for the current family; after evidence removes one and admits the other — a revision, not a
  restriction — the same view gives the wrong verdict (§6.4).
* **Quotients can invent passage.**  Reading a graph through a map of its nodes — the **zoom** — is sound for
  non-reachability, and exact for reachability when the nodes of every fibre are mutually reachable in the original
  graph; otherwise it can connect what is not connected.  In a room with one outside node leading into the sink and
  the ceiling leading out to a second outside node, merging the sink and the ceiling into one summary node creates a
  passage between the two outside nodes that the room does not have.  Even with connected fibres, a quotient
  shortens walks, so bounded questions need distance-labelled summaries.
* **Forgetting can be irreversible.**  A view sufficient for one kind of question may lose what another needs: if
  two situations agree on every observation and disagree on a proposition, no function of the observations computes
  the proposition on both (**non-identifiability**).  This is why co-reference can be determined while the bearer is
  open over the same observations.

### 6.2 Sameness relative to a question language

The same laws compare situations.  A **question language** is a family of observations `obs : J → M → α`; two
situations **agree** on it when every observation takes one value on both.  Agreement is the kernel of one view, the
**joint observation view**, so it is an equivalence.  A question is answered by the language exactly when it is
constant on agreement classes; its field then depends only on the family's image under the joint view, and two
families have the same image exactly when every yes/no question read through the view has the same field over both.
Agreement on a language implies agreement on every sublanguage, and a finer observation can separate what a coarser
language identifies.  The diagonal and the antidiagonal of `Bool × Bool` have the same field under each coordinate, yet
disjoint joint images: for families, equal fields observation by observation do not give equal images under the joint
view (for single situations, agreement observation by observation *is* agreement of the joint view).  An operation on
situations **respects** agreement exactly when it descends to the joint view.

*Remark.*  Sameness is relative to a question language.  Agreement on the questions asked so far is a fact about
those questions, not an identity of situations; later chapters state, for each language, which identifications it
respects.

### 6.3 Observations that resolve, and observations that restate

An **observation** `obs : M → O`, once performed and its outcome accepted, restricts the family to the situations
with that outcome.  It **resolves** a question on `Γ` when the outcome determines the answer there: equivalently the
question factors through it on the family, and every outcome leaves at most one answer.  The question itself always
resolves itself.  An observation **restates** the question when outcome and answer determine each other on the
family, and a restating observation is exactly a **coarsest** resolving observation: every resolving observation
carries at least its information.  So a criterion that ranks observations by how many answers each outcome leaves
cannot tell an informative observation from one that merely restates the question — both leave at most one answer at
every outcome.  Over a listed family, whether an observation merely restates the question is decided.  What makes an
observation worth performing — cost, availability, reliability — is supply, and is not given here.

### 6.4 Sufficiency under update

A view chosen now must serve after evidence arrives.  Fix a set `D` of situations within which families vary, a view
`α`, and evidence `e`.  The **retained image** of a family `Γ ⊆ D` is α(Γ); the evidence is **fibre-uniform** on `D`
when members of `D` with one view all pass it or all fail it.

1. **Answering** is hereditary under restriction; a view sufficient now can fail after a revision.
2. **Recognizing evidence.**  The survivors' image is a function of the retained image, for every family `Γ ⊆ D`,
   exactly when the evidence is fibre-uniform on `D` — exactly when it is a predicate of the view.
3. **Updating a field without the survivors.**  The survivors' image lies between the retained views all of whose
   members in `D` pass the evidence and those some of whose members pass it; both bounds are attained, and, for a
   question to which the view is sufficient on `D`, the updated field is a function of the retained image exactly when
   the question agrees on the two bounds.  An answer can be
   recoverable when the survivors are not.

A cache keyed by a view is sound exactly when the cached value is constant on the view's fibres.  The domain, the view
and the evidence are premises of every statement here, and none of them is a cheap constructive check.

**Map.**  Views: `Cascade.Family.field_view`, `Cascade.Abstraction.Sufficient`, `Cascade.Abstraction.eval_view`,
`Cascade.Abstraction.local_needs_global_guard`, `Cascade.Abstraction.zoom_sound_unreachable`,
`Cascade.Abstraction.zoom_exact`, `Cascade.Abstraction.zoom_spurious_path`,
`Cascade.Abstraction.zoom_bounded_false_path`, `Cascade.Abstraction.nonidentifiable`.  Sameness:
`Cascade.Agreement.Agree`, `Cascade.Agreement.view`, `Cascade.Agreement.agree_iff_view`,
`Cascade.Agreement.agree_equivalence`, `Cascade.Agreement.factors_iff`, `Cascade.Agreement.field_eq_of_image`,
`Cascade.Agreement.image_eq_iff_fields`, `Cascade.Agreement.agree_comap`,
`Cascade.Agreement.Separating.finer_observation`, `Cascade.Agreement.Separating.marginals_not_joint`,
`Cascade.Agreement.respects_iff_descends`, `Cascade.Agreement.Separating.not_respects`.  Observations:
`Cascade.Observation.Resolves`, `Cascade.Observation.resolves_iff_factor`, `Cascade.Observation.resolves_iff_outcomes`,
`Cascade.Observation.Restates`, `Cascade.Observation.restates_iff_coarsest`, `Cascade.Observation.Example.same_score`,
`Cascade.Observation.restatesB_iff`.  Update: `Cascade.Sufficiency.SuffOn`, `Cascade.Sufficiency.suffOn_mono`,
`Cascade.Abstraction.one_shot_not_update_stable`, `Cascade.Sufficiency.image_update_iff`,
`Cascade.Sufficiency.recognizes_iff_factor`, `Cascade.Sufficiency.survivors_between`,
`Cascade.Sufficiency.lower_attained`, `Cascade.Sufficiency.upper_attained`,
`Cascade.Sufficiency.updated_field_recoverable_iff`, `Cascade.Sufficiency.recover_field_not_survivors`,
`Cascade.Sufficiency.cache_sound_iff`.
Further declarations of this chapter, not cited above: `Cascade.Agreement.field_eq_of_image'`, `Cascade.Agreement.image_of_descends`,
`Cascade.Agreement.image_restrict`, `Cascade.Sufficiency.one_shot_hereditary`,
`Cascade.Sufficiency.one_shot_is_revision`, `Cascade.Sufficiency.same_image_different_survivors`,
`Cascade.Sufficiency.sufficient_sublist`.
## 7. Hulls and the two-search principle

A family may be large or infinite.  When do two evaluations decide a question over all of it?  This chapter starts
from the familiar case — families of sets, searched at their intersection and their union — states the exact
condition under which two searches suffice, then gives the general theorem of which it is an instance, and finally
applies that theorem one level up, to what an inner and an outer family settle about the family between them.

### 7.1 Hulls of families of sets, and two searches

Suppose the members of a family are sets — the edge sets of the possible completions of a wiring diagram, say.  The
**hull** of the family is the pair (intersection, union) of its members, and the **concretization** of a pair (L, U) is
the interval of sets between them; hull and concretization form a Galois connection.  A question about a set is
**monotone** when it stays true as the set grows: "is there a path from a to c?" is monotone in the edge set.

For a monotone question the hull answers soundly in each direction: if some member satisfies the question, so does the
union; if some member fails it, so does the intersection.  But the hull of a correlated family is not complete: a
monotone question can hold of the union while failing on every member.  With the edge sets ∅, {a→b} and {b→c}, the
union has a path from a to c and no member does.  The exact statement is:

> **Two searches.**  Searching only the intersection and the union decides **every** monotone question correctly **iff**
> the family contains both its intersection and its union.

Nonempty intervals of sets, [L, U] with L ⊆ U, do.  Where a family is correlated, the result of the two searches is reported as *inconclusive*,
never as an answer.

### 7.2 The general form: the bracket theorem

Nothing in the two-search theorem needs sets, inclusion or membership of the extremes.  Let `le` be any relation on
situations, and call a question `p : M → Prop` **monotone along `le`** when `le m m'` and `p m` give `p m'`.  A situation
`t` **tops** a family `Γ` when every member lies below `t` and `t` lies below some member; `b` **bottoms** `Γ` when `b`
lies below every member and some member lies below `b`.  A member that bounds the family is the typical case, but a
top or bottom need not be a member.

> **Bracket theorem.**  If `t` tops `Γ`, a monotone question holds somewhere in `Γ` iff it holds at `t`.  If `b` bottoms
> `Γ`, it holds everywhere iff it holds at `b`, and fails somewhere iff it fails at `b`.
>
> **Converse.**  The two evaluations at `(b, t)` decide **every** monotone question iff `b` bottoms and `t` tops `Γ` in the
> reflexive–transitive closure of `le`.

Two evaluations decide the family, finite or not, and nothing about `le` is assumed.  For a preorder the converse
reads: `b` and `t` are equivalent to a least and a greatest member.  No nonemptiness hypothesis is needed, because
exactness forces a member; and the closure cannot be replaced by the raw relation.  For sets under inclusion,
antisymmetry turns "equivalent to a least and a greatest member" into "the family contains its intersection and its
union": the two-search theorem of §7.1 is this instance.  The same theorem is used later along other orders — along
homomorphisms of relational structures, and along polarity orders that raise some relations and lower others — and
it is the reason every "top and bottom" procedure in the book is exact where it is exact.  *Prior art:* elementary
order theory — a monotone question is an up-set, and a relation and its reflexive–transitive closure have the same
up-sets; what is used here is the reading as a decision principle and its converse.

### 7.3 Inner and outer families: what bounds settle

Often the family a record warrants is not available as a set one can compute with.  What is available are an **inner**
family `L` of situations established as admissible, each one witnessed, and an **outer** family `U` of situations not
excluded; they **bound** `Γ` when `L ⊆ Γ ⊆ U`.  By monotonicity of the field, the target's field lies between theirs,
and that is all one needs to read off what the bounds settle.

| from | follows | not conversely |
|---|---|---|
| *a* not in the outer field | *a* impossible | outer possibility may be spurious |
| *a* in the inner field | *a* possible, and the family nonempty | absence from the inner field is not impossibility |
| two answers in the inner field | underdetermined | — |
| every outer situation answers *a* | "*a*, if anything is admissible"; determined *a* once the family is known nonempty, for instance by an inner witness | over an empty family the field is empty, not {a} |
| the outer family empty | no admissible situation | — |

> **Bounds are exact information.**  For `L ⊆ U`, a set of answers is the field of some family between `L` and `U` iff it
> lies between their fields.  Hence the bounds settle the target's field iff the inner and outer fields coincide; over
> every question, iff `L = U`; over the questions of a question language, iff `L` and `U` have the same image under
> its joint view.

The families compatible with the bounds form an interval of families, and "is *a* possible?" is monotone along
inclusion of families: so the bracket theorem applies **one level up**.  *a* is possible for some compatible family
iff it is possible for `U`, and fails to be possible for some iff it fails for `L`.  An approximate indication is
therefore an exact answer to a question about the bounds, and it becomes an answer about the target exactly when the
interval of fields collapses.  Which family a record warrants — that every member of `L` is admissible, that `U`
excludes nothing admissible — is supply, not a consequence of these theorems.

Bounds compose with the operations of Chapter 4: restriction and expansion keep them, traces carry them, and two
bounds of one target combine into a tighter one.  Over listed bounds, the evaluator first checks that the inner list
lies in the outer one, and reports the lists inconsistent otherwise; it then returns an exact verdict, a one-sided
answer, or the established and the possible answers, each sound for every target between the lists; the verdict is
exact iff the bounds settle the field, and any other outcome comes with two families between the lists whose fields
differ.

*Example.*  Inner {1}, outer {1, 2, 3}, question "is it odd?".  The inner field is {yes}, the outer {yes, no}: *yes* is
possible, *no* is not excluded, and every set of answers between {yes} and {yes, no} is the field of some compatible
family — the bounds leave the question open.  Shrink the outer family to {1, 3} and the question is determined *yes*:
the inner witness certifies that the family is nonempty.

**Map.**  Hulls and two searches: `Cascade.Family.hull`, `Cascade.Family.hull_gc`, `Cascade.Family.MonoQ`,
`Cascade.Family.hull_sound_yes`, `Cascade.Family.hull_sound_no`, `Cascade.Family.hull_not_complete`,
`Cascade.Family.hull_closure_strict`, `Cascade.Family.twoSearch_exact_iff`, `Cascade.Family.interval_bot_top`,
`Cascade.Family.interval_exact`, `Cascade.Family.bottoms_sInter_iff`, `Cascade.Family.tops_sUnion_iff`.  The bracket
theorem: `Cascade.Bracket.Mono`, `Cascade.Bracket.Tops`, `Cascade.Bracket.Bottoms`, `Cascade.Bracket.exists_iff`,
`Cascade.Bracket.forall_iff`, `Cascade.Bracket.exists_not_iff`, `Cascade.Bracket.decides`,
`Cascade.Bracket.twoSearch_iff`, `Cascade.Bracket.mono_iff_closure`, `Cascade.Bracket.twoSearch_iff_of_preorder`,
`Cascade.Bracket.Tops.nonempty`, `Cascade.Bracket.converse_needs_refl`, `Cascade.Bracket.converse_needs_trans`.  Bounds:
`Cascade.Approximation.Bounds`, `Cascade.Approximation.field_bounds`, `Cascade.Approximation.field_attained`,
`Cascade.Approximation.settled_iff`, `Cascade.Approximation.settled_all_iff`,
`Cascade.Approximation.settled_language_iff`, `Cascade.Approximation.between`, `Cascade.Approximation.possible_iff`,
`Cascade.Approximation.field_of_fields`, `Cascade.Approximation.oneSided_of_outer`,
`Cascade.Approximation.determined_of_bounds`, `Cascade.Approximation.outer_agreement_empty_target`,
`Cascade.Approximation.Bounds.restrict`, `Cascade.Approximation.Bounds.expand`, `Cascade.Approximation.Bounds.combine`,
`Cascade.Approximation.evalBounds`, `Cascade.Approximation.evalBounds_inconsistent_iff`,
`Cascade.Approximation.evalBounds_sound`, `Cascade.Approximation.evalBounds_exact_iff`,
`Cascade.Approximation.evalBounds_unsettled`.
Further declarations of this chapter, not cited above: `Cascade.Approximation.Bounds.image`, `Cascade.Approximation.between_eq_conc`,
`Cascade.Approximation.bounded_along`, `Cascade.Approximation.empty_of_outer`,
`Cascade.Approximation.underdetermined_of_inner`, `Cascade.Approximation.witnessed`,
`Cascade.Approximation.witnessed_along`.
## 8. Readings of an open parameter

Some supply is not a premise but a **meaning**: an interpretation of a word that a question or a constraint uses —
"vents outdoors", "leaks".  A family may depend on how such an open parameter is read, and a **contract** may bound
which readings are acceptable without fixing one.  This chapter states when the answer does not depend on the
reading.

### 8.1 A missing meaning is not a value

Reading a missing meaning as the union of its possible meanings manufactures underdetermination, although every
supplied meaning might determine the answer.  And supplying a meaning can move a field outside the old field, so it
is not a filter of a fixed family.  A meaning is therefore treated as a parameter with its own space of readings.

A **reading space** has a **stratum** of members on which readings are judged and, at each member `x` and each candidate
meaning `ν`, says whether `ν` is within the contract at `x`, whether the **constraints** — the premises that use the
word — hold at `x` under `ν`, and what the answer at `x` is under `ν`.

### 8.2 Completion-relative readings and the invariance criterion

A **completion-relative reading** chooses, for each member of the stratum, a meaning within that member's contract;
different members may be read differently.  It admits the members whose constraints hold under their chosen meaning,
and so has a family and a field.  An answer is **possible** when at some member some meaning within the contract
satisfies the constraints and gives it, and **forced** when at some member every meaning within the contract satisfies
the constraints and gives it.

> **Invariance criterion.**  All completion-relative readings give one answer field iff every possible answer is
> forced.  The common field is then the set of possible answers; an answer possible but not forced is in the field of
> one relative reading and not of another.

Both sides are computed member by member and then pooled over the stratum, so an answer possible at one member may be
forced only at another.  Three kinds of reading — completion-relative, family-fixed and uniform — are separated by theorems,
and each inclusion is strict.

* A **family-fixed** reading uses one meaning everywhere.  Completion-relative invariance implies invariance over
  family-fixed readings, and not conversely; a contract may admit no family-fixed reading at all.
* A reading **uniform through an observation** depends on a member only through what the observation shows of it, as
  one rule evaluated member by member would.  Completion-relative invariance implies invariance over uniform readings;
  that fails to imply completion-relative invariance; and since every family-fixed reading is uniform, uniform
  invariance implies family-fixed invariance in turn.

*Remark (pointwise contracts).*  When any two meanings within the contract agree at each member on the constraints and the
answer — a condition on the contract, not a kind of reading — every reading is invariant; invariance does not need that.

If at some member no meaning lies within the contract, there is no relative reading at all and invariance holds
vacuously — so a standard of adequacy built on invariance must also ask that the supplied reading be relative.
Finally, whether a reading respects the contract must be judged on the stratum, never only on the members the reading
itself admits: that circular test can certify a false field.

*Example.*  Two members, `true` and `false`; two meanings, both within the contract everywhere; the constraint at `x`
holding exactly when the meaning equals `x`; a constant answer *a*.  Each family-fixed reading admits one member, so all
family-fixed readings give the field {a}.  The completion-relative reading that chooses at each member the other
meaning admits none, and gives the empty field: *a* is possible but forced nowhere, as the criterion predicts.
Chapter 14 applies the criterion to the meanings of domain words in joint questions.

**Map.**  `Cascade.Supply.missing_not_union`, `Cascade.Supply.meaning_change_not_restriction`;
`Cascade.Answer.Readings.Space`, `Cascade.Answer.Readings.Space.Relative`, `Cascade.Answer.Readings.Space.Possible`,
`Cascade.Answer.Readings.Space.Forced`, `Cascade.Answer.Readings.Space.invariant_iff`,
`Cascade.Answer.Readings.Space.field_eq_possible`, `Cascade.Answer.Readings.Space.contested`,
`Cascade.Answer.Readings.Space.invariant_fixedInvariant`, `Cascade.Answer.Readings.fixedInvariant_not_invariant`,
`Cascade.Answer.Readings.fixed_may_not_exist`, `Cascade.Answer.Readings.Space.invariant_uniformInvariant`,
`Cascade.Answer.Readings.uniformInvariant_not_invariant`, `Cascade.Answer.Readings.Space.pointwise_invariant`,
`Cascade.Answer.Readings.invariant_not_pointwise`, `Cascade.Answer.Readings.selfFaithful_unsound`.
## 9. What an answer rests on

A family is fixed by what has been supplied: premises accepted, reports recorded, meanings given.  This chapter asks
which part of that supply an answer rests on.  It is the family-level mathematics behind a contract of the execution
layer: a reply that says whether its answer is established by what the record warrants, or only under additional
supply.

### 9.1 Recording, accepting, and reading a report both ways

Recording a report changes a log and, by definition, never the family; **accepting** it under a construal restricts the
family.  One recorded utterance under two construals gives two families; a disputed pair of reports is harmless when
recorded and empties the family when both are accepted.

Between recording and accepting there is a third act that keeps the report's provenance without giving it a weight:
**reading it both ways**.  The family if the report is accepted and the family if it is rejected split the recorded
family, so the recorded field is the union of the two branches' fields.  A report **matters** to a question exactly
when its two readings give different fields; accepting it changes the field exactly when its rejection leaves an
answer its acceptance excludes.  A report both of whose readings determine one answer — each reading nonempty — is
immaterial.  Without nonemptiness that fails: if every accepted and every rejected member answers *a*, the recorded
family determines *a*, yet acceptance may empty the family, and then the report matters.

### 9.2 Declaration, fact, absence, completeness

Over situations that are relations, a declared relation with no fact leaves membership open; a list of known members
leaves an unlisted pair open; only a **completeness** claim closes it, and a positive fact and a completeness claim can
contradict each other.  Absence of a record is not a negative record.

### 9.3 Premise records and catalogues

A **premise record** is a base family and a list of accepted premises.  The order of acceptance is irrelevant, and
withdrawing a premise is well defined and can only enlarge fields — whereas no operation on families alone undoes an
acceptance (§4.1).  In general, a **premise catalogue** indexes premises by a set `P` over a background family; a set
`S ⊆ P` admits the family `Γ_S` of background members satisfying every premise in `S`.  More premises admit fewer
situations, so every field is **antitone in the premises**.  On a premise record, the family under fewer premises is an
outer family and the family under more premises an inner one (§7.3): what added supply makes possible stays possible
without it, while what added supply *determines* need not be determined without it.

### 9.4 Supports

*No admissible situation* is an exclusion of every answer; *determined a* is an exclusion of every other answer together
with a member; *underdetermined* is witnesses for the possible answers together with an exclusion of the rest.  A
premise set `S` **excludes** a set `X` of answers when no situation it admits answers in `X`.  A possible answer is
witnessed by a member and never by premises.  Exclusion is upward closed in the premises, so in a finite catalogue it is
described by its minimal premise sets.

> **Supports.**  A **support** of an exclusion within a catalogue `C` is a subset of `C` that excludes and no proper
> subset of which does; equivalently, removing any one of its members loses the exclusion.  In a finite catalogue every
> excluding subset contains a support.  A premise is **essential** when removing it alone from the catalogue loses the
> exclusion — single-premise ablation — and in a finite catalogue that excludes `X` that holds exactly for the premises lying in
> **every** support.  A premise is **relevant** when it lies in **some** support, and in a finite catalogue that excludes
> `X`, removing all irrelevant premises at once keeps the exclusion.

The converses fail in instructive ways.

* **Alternatives.**  Supports need not be unique, and an inessential premise need not be dispensable: two alternative
  supports {p₀} and {p₁} make neither premise essential, yet removing both loses the exclusion.  So "removing a member
  of a support changes the verdict" holds of the support, not of the catalogue.
* **Synergy.**  A support {p₀, p₁} makes both premises essential while neither excludes alone.
* **Emptiness.**  Conflicting premises exclude every answer, so a support must not prove a determination through
  emptiness: it explains a determination only together with a member of the full family.
* **Finiteness.**  Over an infinite catalogue an exclusion can have no support; every premise then lies vacuously in
  every support while none is essential, and the relevant premises do not exclude.

The **deletion filter** walks a finite catalogue once and drops each premise whose removal keeps a monotone test true; it
returns premises from which none can be dropped, with one test per premise, and over a listed background with decidable
premises it computes a support.  It finds *one* support; listing every support is a different, generally harder problem.

*Example.*  Situations {0, 1, 2}; premises p₀ and p₁, each "not 2"; question "is it 2?".  The full catalogue excludes
*yes*; {p₀} and {p₁} are both supports; neither premise is essential.  The filter tries to drop p₀: {p₁} still
excludes, so p₀ goes; it tries to drop p₁: nothing would remain, so p₁ stays, and the result is {p₁}.  A third premise
p₂, "not 0", would lie in no support, and removing it would change nothing.

### 9.5 Added supply

Split a finite catalogue into the premises **added** to the record — premises a reader of the record has not
accepted, such as modelling conventions, completeness claims and hypotheses — and the rest, the **unadded** premises
(the theorem `Cascade.Support.recorded_iff_support` calls them recorded, and the scope report of Chapter 15 calls
them unadded; this is neither the `record` policy of §3.2 nor that report's status `recorded`, which tags only some of
them).
The unadded premises alone exclude `X` iff some support lies inside them.  So, when the full catalogue excludes `X`,
the exclusion **rests on added supply** exactly when every support meets the added premises.  A determination by the
unadded premises alone needs, besides, a member of their family.  None of this says that
any one added premise is essential: with alternative supports, the exclusion rests on added supply while no single
added premise is needed.  Chapter 15 turns this into a contract of replies.

### 9.6 Replacing deleted information

Information that defined a nonempty family `Γ` is deleted — a premise withdrawn, a record lost — and the family grows
to `Rest ⊇ Γ`.  When can facts about a view `v` stand in for it?  The deleted information is **replaced**, for a
question, by a fact `φ` about the view when `Γ` entails `φ` and the question is determined over the members of `Rest`
satisfying `φ`; with `Γ ⊆ Rest` and `Γ` nonempty, the determined answer is then `Γ`'s.  Which facts may be used is a
supplied **grammar**; the deleted information is **indispensable** when no single entailed fact of the grammar replaces
it.

* One replacing fact gives the whole entailed theory; the converse holds when the theory has a strongest member — for
  every finite grammar closed under conjunction and containing the true fact, and for the grammar of all facts about
  the view.
* **The profile criterion.**  For all facts, the deleted information is replaceable iff every member of `Rest` whose
  view some member of `Γ` has gives `Γ`'s answer; it is indispensable iff some member of `Rest` shares its view with a
  member of `Γ` and answers differently, and such a witness defeats every grammar.
* **The theory is not one fact.**  For the infinite grammar "the view avoids this finite set", the entailed theory
  determines "is it 0?" over {0} inside ℕ, while no single entailed fact does.

**Map.**  Reports: `Cascade.Supply.Frame`, `Cascade.Supply.Frame.record`, `Cascade.Supply.Frame.admit`,
`Cascade.Supply.record_fam`, `Cascade.Supply.admit_field_sub`, `Cascade.Supply.same_record_two_readings`,
`Cascade.Supply.disputed_recorded`, `Cascade.Supply.disputed_admitted`, `Cascade.Supply.Frame.accepted`,
`Cascade.Supply.Frame.rejected`, `Cascade.Supply.record_field_cases`, `Cascade.Supply.Frame.Matters`,
`Cascade.Supply.report_matters_iff`, `Cascade.Supply.accepting_matters_iff`, `Cascade.Supply.report_immaterial`,
`Cascade.Supply.record_determined_of_readings`.  Completeness: `Cascade.Supply.absence_not_negative`,
`Cascade.Supply.known_members_open`, `Cascade.Supply.completeness_closes`, `Cascade.Supply.fact_vs_completeness`.
Premise records: `Cascade.Supply.famOf`, `Cascade.Supply.famOf_perm`, `Cascade.Supply.withdraw_field_sup`,
`Cascade.Supply.no_withdraw_on_families`, `Cascade.Approximation.famOf_bounds`,
`Cascade.Approximation.added_supply_determines_not_record`.  Supports: `Cascade.Support.fam`,
`Cascade.Support.fam_anti`, `Cascade.Support.field_anti`, `Cascade.Support.Excludes`,
`Cascade.Support.excludes_iff_field`, `Cascade.Support.excludes_univ_iff`, `Cascade.Support.determined_iff_excludes`,
`Cascade.Support.Excludes.mono`, `Cascade.Support.IsSupport`, `Cascade.Support.isSupport_iff_single`,
`Cascade.Support.exists_support`, `Cascade.Support.Essential`, `Cascade.Support.essential_iff_forall_support`,
`Cascade.Support.Relevant`, `Cascade.Support.excludes_relevant`, `Cascade.Support.Alternatives.alternatives`,
`Cascade.Support.Alternatives.member_removal_keeps`, `Cascade.Support.IsSupport.remove_member`,
`Cascade.Support.Synergy.synergy`, `Cascade.Support.conflict_excludes_everything`,
`Cascade.Support.determined_of_support`, `Cascade.Support.Infinite.no_support`,
`Cascade.Support.Infinite.none_essential`, `Cascade.Support.Infinite.relevant_fails`,
`Cascade.Support.recorded_iff_support`; the filter `Cascade.Support.shrink`, `Cascade.Support.shrink_sound`,
`Cascade.Support.shrink_minimal`, `Cascade.Support.shrinkC_snd`, `Cascade.Support.excludesB_iff`,
`Cascade.Support.shrink_isSupport`.  Replacement: `Cascade.Substitution.Replaceable`,
`Cascade.Substitution.Replaceable.answer`, `Cascade.Substitution.FactDetermines.empty`,
`Cascade.Substitution.FactDetermines.outside`, `Cascade.Substitution.JointlyReplaceable`,
`Cascade.Substitution.Indispensable`, `Cascade.Substitution.indispensable_iff`,
`Cascade.Substitution.jointly_of_replaceable`, `Cascade.Substitution.replaceable_of_strongest`,
`Cascade.Substitution.replaceable_iff_jointly_of_finite`, `Cascade.Substitution.strongest_univ`,
`Cascade.Substitution.replaceable_univ_iff`, `Cascade.Substitution.indispensable_univ_iff`,
`Cascade.Substitution.underdetermined_of_witness`, `Cascade.Substitution.indispensable_of_witness`,
`Cascade.Substitution.Cofinite.jointly_not_replaceable`.
Further declarations of this chapter, not cited above: `Cascade.Substitution.indispensable_mono`,
`Cascade.Supply.restrict_restricting`.
## 10. Reuse and assembly: middles, interfaces and summaries

A summary is a view stored for later use, and it is reusable exactly where it is sufficient.  This chapter asks three
versions of that question.  When two steps compose through a middle, is it enough to know the middle's *value* — its
class, its interface reading — rather than the middle itself?  When a walk can leave a region and come back, what
must be known about the outside?  And when a family is assembled from an inside and an outside that meet at an
interface, when is the inside's answer determined at the interface alone?  None of the results says that reuse saves
time.  They say when reuse is correct.  (Gluing partial presentations, with its summaries, comes with presentations in Chapter 13.)

### 10.1 Composites through a middle: a value is not a witness

The zoom of §6.1 already showed the problem.  Steps `0 → 1` and `2 → 3`, and a map that identifies `1` and `2`: in the
zoomed graph there is a path from the image of `0` to the image of `3`, but no walk in the original lifts it.  The two
steps meet at a common **value** (the image of `1` and of `2`) and at no common **witness**.

In general, write `R ; S` for relational composition and `h` for a map giving each middle its value.  The composite
through values, `R ; ker h ; S`, always contains the composite through witnesses, `R ; S`.  The reverse inclusion is a
condition, not a law:

> **Middle exchange** (`MiddleExchange R h S`): whenever `a` reaches some middle `m` by `R`, `c` is reached from some middle
> `m'` by `S`, and `h m = h m'`, there is a single middle `m''` with `R a m''` and `S m'' c`.

It holds in particular when one side absorbs the kernel of `h`: the **back condition** (`ker h ; S ⊆ S`, also called
right saturation) or the **forth condition** (`R ; ker h ⊆ R`, left saturation).  Neither is necessary.  For quotients:

* the image of a composite along a map is the composite of the images **iff** middle exchange holds for the
  corresponding pair; the back condition suffices;
* the image of a transitive closure is always contained in the closure of the image; the converse inclusion — every
  coarse path is the image of a fine one — holds iff a strictly weaker exchange condition holds ("a lifted path
  extended by one coarse step at the same fibre is again a lifted path");
* **zoom**: reachability absorbs the kernel when the nodes of every fibre are mutually reachable in the original graph
  (not necessarily inside the fibre), so the zoom theorem of §6.1 is an instance, and it has an exact converse —
  zoomed reachability lifts for all pairs iff the nodes of every fibre are mutually reachable in the original graph.  The spurious zoomed path is a failure of middle exchange at one fibre;
* recognizing evidence through a view on the whole carrier (§6.4) is the back condition for the evidence relation.

*Prior art.*  Relational calculus and allegories [Freyd–Scedrov 1990] for composition, converse and kernels; the back
condition is that of bounded morphisms in modal correspondence theory [van Benthem].  No allegory or Beck–Chevalley
condition is formalized here.

### 10.2 Reachability through a separating interface

Split the vertices of a step relation into an **inside**, an **interface** and the rest; the split is **sealed** when no
step joins the inside and the rest.  An **excursion** is a walk of one or more steps outside the inside, between
interface vertices, with its length; the excursions of an outside form its **summary**.

> **Excursion theorem.**  For a sealed split and endpoints in the inside or the interface, a walk of exactly `k` steps
> exists iff a walk of total length `k` exists through single steps touching the inside and whole excursions.  Hence
> bounded route questions between such endpoints are read off the inside steps and the excursions alone, and two
> sealed step relations with the same inside steps and the same excursions answer them alike.

Nothing is assumed finite.  Sealing is needed: if a step joins the inside to the rest, a walk can leave without passing
the interface.  Every split becomes sealed when the inside vertices touching the rest are added to the interface, and
this is the least such enlargement.  The interface vertices alone do not suffice — two outsides with the same interface
can differ in one excursion and answer a route question differently.  And the excursions of a *family* of outsides
cannot be combined independently: two summaries can each refuse a route that their union allows, because the union
joins excursions that no single outside has together — correlation is not marginals, at an interface.  A greatest
member of the family of outsides decides possibility of a route, and a least member its absence; without them,
combining summaries (by union, for instance) is not exact in general.

### 10.3 Interfaces and amalgamation

The tree families of §5.4 already showed the pattern: cut a tree at a node, and the two sides interact only through the
node's value, so any inside part and any outside part that agree there occur together.  In general, a family `Γ` whose
situations have an **inside part** `ins : M → X` and an **outside part** `out : M → Y`, with interface
readouts `ι : X → I` and `κ : Y → I` that agree on every situation, **amalgamates** when any inside part and any outside
part with matching interface values occur together in some situation.  An **inside evidence** is a condition on the
inside part, an **outside evidence** one on the outside part.

> **Field locality.**  Take the inside part itself as the question.  The inside field under every inside evidence `i`
> and outside evidence `o` is the union, over the interface values the outside evidence leaves possible, of the inside
> field at that value — **for all such evidences at once** — **iff** the family amalgamates.

The equivalence is for that universal statement with the identity readout.  For one arbitrary question about the
inside, amalgamation suffices but is not necessary; without amalgamation the equation can fail; on a family that is not
closed under recombination the naive guard "the local field whenever the outside evidence is satisfiable" is wrong;
two locally satisfiable parts may glue to nothing; and pairwise consistent pieces can have no global assignment
[Vorob'ev 1962].  With the situation as the middle and its interface value as the middle's value, amalgamation *is*
middle exchange for the pair of readouts; the back and forth conditions of §10.1 suffice but are not necessary,
and they typically fail, because they quantify over situations outside the family.

Which compatibilities single interface values can represent is exact as well: a compatibility `K` between parts is
equality of single-valued readouts iff it is **difunctional** (`K x y`, `K x' y` and `K x' y'` give `K x y'`) [Riguet
1948]; set-valued readouts that must intersect — **shared witnesses** — represent every compatibility.  A family of
pairs is the compatible join of its projections iff it is compatible and closed under recombination with matching
interface values; the one-point interface gives the product theorem.  **Assembly order** matters: when the coarse
compatibility contains the image of the fine one, assembling and then redescribing the parts gives at most what
redescribing and then assembling gives, with equality exactly under an **interface back condition**: whenever two realized parts' redescriptions are compatible at
the coarse grain, some realized parts with the same redescriptions are compatible at the fine grain.  These are characterizations: whether a family built from actual constructors amalgamates
must be proved for that family.  A tree-structured family (§5.4) cut at a node does amalgamate, so the separator
theorem is field locality at a node, with amalgamation proved rather than assumed.

### 10.4 Listed assembly routes and join trees

For listed families two certified procedures compute the inside field under outside evidence without building the joint
list, both proved to agree with listed evaluation: one for single interface values, one for shared witnesses with a
set-valued message, of which the first is the singleton case.  The message is exact for questions about one side only:
two joint families with the same parts and the same message can differ on a question about both sides.  For one fixed
outside evidence a single-valued readout always suffices; what needs shared witnesses is an interface **reused** across
evidences — a single-valued interface serves every point evidence exactly when the compatibility is difunctional.
*Limit:* the procedures are proved correct for a family given as a filtered product; that a family is such a join is a
premise the caller supplies.

**Join trees.**  Relations placed at the nodes of a tree, neighbours required to agree on shared coordinates, form a
tree-structured family.  Under the running-intersection property every admissible assignment glues to a tuple of the
full join, the reduced relation at each node is the projection of the full join, and consistency on every tree edge is
global.  Running intersection is needed, and no tree on the schemas {0,1}, {1,2}, {2,0} has it.  *Prior art:* acyclic
database schemes [Beeri, Fagin, Maier, Yannakakis 1983] and semijoin reduction [Yannakakis 1981], adapted.

**Map.**  Middles: `Cascade.Relational.viaValue_iff`, `Cascade.Relational.comp_le_viaValue`,
`Cascade.Relational.MiddleExchange`, `Cascade.Relational.ExchangeInto`, `Cascade.Relational.me_of_rightSat`,
`Cascade.Relational.me_of_leftSat`, `Cascade.Relational.Separations.me_neither`, `Cascade.Relational.push_comp_exact_iff`,
`Cascade.Relational.push_comp_eq_of_back`, `Cascade.Relational.push_tc_exact_iff`,
`Cascade.Relational.Separations.closure_exact_without_ME`, `Cascade.Relational.zoom_exact_via_exchange`,
`Cascade.Relational.zoom_exact_iff`, `Cascade.Relational.spurious_not_exchange`,
`Cascade.Relational.recognizes_univ_iff_rightSat`.  Excursions: `Cascade.Excursion.Sealed`,
`Cascade.Excursion.steps_iff_summary`, `Cascade.Excursion.route_iff_summary`, `Cascade.Excursion.route_congr_summary`,
`Cascade.Excursion.Unsealed.steps_not_summary`, `Cascade.Excursion.sealed_enlarge`, `Cascade.Excursion.enlarge_least`,
`Cascade.Excursion.Detour.route_differs`, `Cascade.Excursion.Correlated.union_not_exact`,
`Cascade.Excursion.possible_iff_top`, `Cascade.Excursion.absent_iff_bot`.  Interfaces: `Cascade.Assembly.PreSurgery`,
`Cascade.Assembly.Amalg`, `Cascade.Assembly.FieldEq`, `Cascade.Assembly.fieldEq_iff_amalg`,
`Cascade.Assembly.field_of_amalg`, `Cascade.Assembly.diag_not_fieldEq`, `Cascade.Assembly.ProductGuard.guard_wrong`,
`Cascade.Assembly.EmptyJoin.no_admissible`, `Cascade.Assembly.CyclicMarginals.cyclic`,
`Cascade.Assembly.amalg_iff_exchange`, `Cascade.Assembly.Unsaturated.amalg_without_saturation`,
`Cascade.Assembly.eqRep_iff_difunctional`, `Cascade.Assembly.setRep_always`, `Cascade.Assembly.irect_iff`,
`Cascade.Assembly.rect_iff_product`, `Cascade.Assembly.assembleThen_le`, `Cascade.Assembly.order_exact_iff`, `Cascade.TreeFamily.Tree.amalg_cut`,
`Cascade.TreeFamily.Tree.fieldEq_cut`.  Routes: `Cascade.Assembly.route_agree`, `Cascade.Assembly.shareRoute_agree`,
`Cascade.Assembly.route_eq_shareRoute`, `Cascade.Assembly.shareMsg_loses_correlation`,
`Cascade.Assembly.single_evidence_single_valued`, `Cascade.Assembly.serves_points_iff_difunctional`,
`Cascade.Assembly.ifaceCost_le`.  Join trees: `Cascade.JoinTree.RelTree.toTree`,
`Cascade.JoinTree.RelTree.fullJoin_of_fits`, `Cascade.JoinTree.RelTree.extends_of_consistent`,
`Cascade.JoinTree.Gap.consistent_without_join`, `Cascade.JoinTree.Triangle.no_join_tree`.
Further declarations of this chapter, not cited above: `Cascade.Assembly.join_assoc`, `Cascade.Assembly.order_exact_iff_image`,
`Cascade.Assembly.shareCost_le`, `Cascade.Excursion.Correlated.no_top`, `Cascade.Excursion.Detour.excursion_differs`,
`Cascade.Excursion.Disjunctive.no_bot`, `Cascade.Excursion.Unsealed.enlarged_route`,
`Cascade.Excursion.route_iff_summary_enlarge`, `Cascade.Excursion.union_exact_of_top`,
`Cascade.JoinTree.RelTree.runningIntersection_two`, `Cascade.Relational.absorb_right`, `Cascade.Relational.back_tc`,
`Cascade.Relational.middleExchange_iff_via`, `Cascade.Relational.push_eq_zoomRel`, `Cascade.Relational.push_pull_gc`,
`Cascade.Relational.push_tc_eq_of_back`, `Cascade.Relational.push_tc_le`.
## 11. A general language of questions

The reference questions of Chapter 3 speak of descriptions, bearers, attributes and four structural relations.  None
of that vocabulary is part of what inquiry is.  This chapter states a language of questions with the vocabulary as a
parameter — so that the theorems of Chapters 2–10 apply to every vocabulary — and shows that reference questions are
questions of it.

### 11.1 Signatures, interpretations and polar questions

A language is fixed by a **signature**: sorts, relation symbols, and for each symbol the sorts of its arguments.  An
**interpretation** supplies, for each sort, the domain of existing elements; for each constant name, what it denotes,
if anything; and for each symbol, the tuples it holds of.  Domains, denotations and extents all belong to the
interpretation, so across a family a relation may hold of a tuple in some admissible interpretations and fail in
others, and an element may exist in some and not in others.  Existence (membership in a domain) and interpretation (what
a name denotes, what a symbol holds of) are kept apart.

**Formulas** are built from atoms and equalities by negation, conjunction, disjunction and quantifiers ranging over the
domain of their sort.  An atom about a name that denotes nothing is false: no fact is manufactured from a name.  A
**polar question** has a presupposition and a body and answers *yes*, *no* or *inapplicable* in one interpretation; its
three **answer conditions** are the sentences `pre ∧ body`, `pre ∧ ¬body` and `¬pre`.  Over a family its exact answer is
the answer field of Chapter 2, and its verdict records which conditions are possible.  Typing is a validation of
questions against the signature, not part of their meaning, and interpretations may be infinite.

### 11.2 Transport: what survives a map

What survives a map between interpretations depends on the formulas asked.

* **Isomorphisms preserve and reflect every formula**, so isomorphic interpretations give every question the same answer.
* **Homomorphisms carry the positive existential formulas forward**: atoms, equalities, the truth constants,
  conjunctions, disjunctions and existential quantifiers.  This is the easy direction of the classical preservation
  theorems; the converse — that a formula every homomorphism carries forward is equivalent to a positive existential
  one — is not proved here.
* **Homomorphic equivalence** — homomorphisms both ways — gives every positive existential question the same answer.
* **Isolated additions.**  Adding an element that stands in no relation to an inhabited sort is a homomorphic
  equivalence, so no positive existential question sees it; yet "there are two distinct elements" does.  Counting needs
  negation, which homomorphisms do not preserve.

So the identifications natural for one language are not identities: isomorphism is sameness for every question;
homomorphic equivalence is sameness for positive existential questions only.  This is §6.2 made exact for the general
language.

### 11.3 Reference questions are questions of this language

The reference language has a signature with two sorts, descriptions and bearers, and symbols for reference, existence,
attribute values and the four structural relations; a reference interpretation together with an atom supplier is an
interpretation of it.  Every reference formula, definitional laws included, has an exact translation: its meaning is the
satisfaction of the translation.  So the answer in one interpretation and the semantic verdict of a reference question
are those of the general language over the family of admissible interpretations, and the four structural relations
are vocabulary of one signature, not part of the definition of inquiry.

**Map.**  `Cascade.Language.Signature`, `Cascade.Language.Interp`, `Cascade.Language.Formula`,
`Cascade.Language.sat`, `Cascade.Language.not_sat_rel_of_none`, `Cascade.Language.Question`,
`Cascade.Language.Question.answer_yes_iff`, `Cascade.Language.Question.answer_no_iff`,
`Cascade.Language.Question.answer_inapplicable_iff`, `Cascade.Language.Question.field`,
`Cascade.Language.Question.verdict_noAdmissible_iff`, `Cascade.Language.Question.verdict_determined_iff`,
`Cascade.Language.Formula.wellTyped`.  Transport: `Cascade.Language.Iso.sat_iff`, `Cascade.Language.Iso.answer_eq`,
`Cascade.Language.Hom.sat_of_posEx`, `Cascade.Language.Formula.PosEx`, `Cascade.Language.Formula.isPosEx_iff`,
`Cascade.Language.posEx_sat_iff_of_homEquiv`, `Cascade.Language.posEx_answer_eq_of_homEquiv`,
`Cascade.Language.Interp.addIsolated_homEquiv`, `Cascade.Language.isolated_addition_counted`.  Reference:
`Cascade.Language.Referential.refSig`, `Cascade.Language.Referential.refInterp`, `Cascade.Language.Referential.tr`,
`Cascade.Language.Referential.tr_correct`, `Cascade.Language.Referential.fsemA_iff_sat`,
`Cascade.Language.Referential.refFamily`, `Cascade.Language.Referential.answerOfA_eq`,
`Cascade.Language.Referential.semanticAnswerA_eq`.
Further declarations of this chapter, not cited above: `Cascade.Language.Iso.homEquiv`, `Cascade.Language.bottoms_homLE_iff`,
`Cascade.Language.tops_homLE_iff`.
## 12. Two searches along homomorphisms and polarities

The two-search principle of Chapter 7 holds along any relation.  This chapter applies it to two orders on
interpretations — homomorphism, and the polarity order that raises some relations and lowers others — and states the
procedures that compute verdicts of the general language exactly, together with what a listed verdict rests on.  The
work is in constructing the extremes and in knowing which constraints keep them.

### 12.1 Extremal decision

Say `I` lies below `J` when `I` maps homomorphically into `J`; every positive existential sentence is monotone along this
preorder.

> **Extremal decision.**  If a family has a **bottom** member that maps homomorphically into every member and a **top**
> member into which every member maps, a positive existential sentence holds throughout the family iff it holds in the
> bottom, and somewhere iff it holds in the top; the verdict of a positive existential question without presupposition
> is computed from these two evaluations.  The family may be infinite.

This is the bracket theorem for the homomorphism preorder, and it gives at once that the bottom and the top
need not be members, only homomorphically equivalent to a least and a greatest member.  Whether that is also necessary
for positive existential sentences is a separate question, answered in §12.5.  The hull of Chapter 7 and
extremal decision are two instances of one theorem; neither is a case of the other.  There the order is inclusion and the
questions are all monotone ones (a monotone question such as "at least two" need not be positive existential); here the
order is homomorphism and the questions are the positive existential ones.

### 12.2 Interval supply and polarity

An **interval supply** fixes domains and constants and gives each symbol a set of tuples known to hold and a set of
tuples that may hold, the known tuples among the possible ones; every interpretation between them is admissible.  A tuple in the first set is a known fact, a tuple
outside the second is known not to hold, and the tuples between are open — missing supply is not known negation.  A
symbol occurs **positively** or **negatively** in a formula according to the parity of the negations above it; a formula
is **polarity-consistent** when no symbol occurs both ways, and it is then monotone along the order that enlarges its
positive symbols and shrinks its negative ones.  The interval contains its two extreme interpretations in that order, so
by the bracket theorem a polarity-consistent formula holds somewhere in the interval iff it holds at one extreme, and
everywhere iff at the opposite one; three evaluations — one possibility check per answer condition, each at its own
extreme — decide a question whose answer conditions are polarity-consistent.  The condition is needed: for
`R(a) ↔ R(b)` with both tuples open, both extremes make the formula true, yet the field has two values.  Open tuples vary
independently: an interval is a product family, and correlation needs constraints or a listed family.

### 12.3 Implications, and which half a constraint keeps

An **implication** `R(ā) → S(b̄)` between two ground tuples correlates them.  The family closed under a set of
implications has every member containing the **closure** of the known tuples (what they force) and lying inside the
**interior** of the possible tuples (the possible tuples none of whose consequences is impossible).  The family is
nonempty exactly when the closure stays among the possible tuples — the **guard**; when it fails, every question has *no
admissible situation*.  An **orientation** chooses, for each symbol, whether "upper" means more tuples or fewer.  For an orientation of the
symbols, an upper and a lower member are constructed from closure and
interior; every member lies between them, and they are themselves members when no implication leads against the
orientation.

> **Exact verdict under implications.**  Under the guard, a polar question each of whose answer conditions has an
> orientation along which no implication leads downward is decided by three evaluations, one at the upper member of each
> condition's orientation.

A question of this class sees a correlation only through the two constructed extremes: a correlation that forces no
tuple and excludes none is invisible to it, although the family is smaller.  The guard is global and needed: on an
empty family the three evaluations would answer *determined yes*.

More generally, a clause is **Horn** along an orientation when at most one of its literals rises; Horn constraints keep
the least member (and necessity is decided there), dual Horn constraints keep the greatest (and possibility), and the
implication family is the case in which the meet is constructed as closure and interior.  The other half fails, and not
only at a particular member: two oriented formulas each possible whose conjunction is not leave no interpretation at all
that decides possibility.  On two open tuples the boundary is exact:

| constraint on two open tuples | necessity decided at an extreme | possibility decided at an extreme |
|---|---|---|
| implication between symbols of opposite polarity | yes | no |
| "at most one" | yes | no |
| "exactly one" | no | no |
| Horn rule with two premises | yes, for positive formulas | no |

### 12.4 Certified evaluation on tables

A **table** is an interpretation over ℕ given by lists; evaluation on a table equals satisfaction.  Four procedures
compute the verdict of a polar question exactly:

| supply | procedure | class | headline cost |
|---|---|---|---|
| a listed family of tables with constraint sentences | evaluate every admitted table | every question | one evaluation per table |
| an interval with constraints | enumerate the subsets of the open tuples | every question; declines above an allowance | `2ⁿ` evaluations for `n` open tuples |
| an interval without constraints | three evaluations at extreme tables | polarity-consistent answer conditions | three evaluations |
| an interval whose constraints are implications between ground atoms | forced and excluded tuples by reachability along the implications, the guard, three evaluations at constructed tables | each answer condition has an orientation no implication chain crosses | at most `5k(k+1) + 2k` link examinations for `k` implications, plus building and reading the tables |

The implication procedure answers throughout its class, agrees with enumeration where both answer, and outside its class
refuses with the first constraint that is not such an implication, or the condition whose orientation a chain crosses.

**What a listed verdict rests on.**  Over a listed family the supports of Chapter 9 become a procedure.  The
explanation returns, with no further semantic search, what the verdict rests on in the form appropriate to it: for *no
admissible situation*, a set of constraints that no listed table satisfies, from which none can be dropped; for
*determined a*, such a minimal set under which every listed table answers *a*, together with a **witness** — a listed
table satisfying every constraint and answering *a*, which certifies that the support does not determine *a* through
emptiness; for *underdetermined*, a witness for every possible answer, together with a minimal set of constraints under
which every listed table gives one of the witnessed answers.  Possibility rests on witnesses, never on constraints;
exclusion rests on constraints.  The witnessed answers are exactly the possible ones, so the explanation fixes the
verdict; two witnesses alone would not.  The support returned is one minimal set among possibly several.

### 12.5 Canonical queries and the converse of extremal decision

A finite table is described up to homomorphism by one positive existential sentence, its **canonical query** — an
adaptation of the canonical database of Chandra and Merlin [1977] to this semantics, in which an element may lie in
several domains or in none, names are partial, and relations may hold of elements outside every domain.  Two
hypotheses are exact: the table must be **visible** (every element of every tuple lies in some domain or is named), and
the target's carrier must be nonempty.  A table whose only fact concerns an element in no domain and unnamed agrees with the empty table on
every sentence yet admits no homomorphism to it, so in this semantics homomorphic equivalence is strictly finer than agreement on positive existential
sentences.

> **Converse of extremal decision.**  For visible tables with finite vocabularies: a candidate decides "somewhere" for
> every positive existential sentence iff it is homomorphically equivalent to a greatest member, for any family of such
> tables; a candidate decides "everywhere" iff it is equivalent to a least member whenever some positive existential
> sentence defines the interpretations into which some member maps — in particular for finite listed families.  So a pair
> decides every positive existential sentence over a finite listed family iff it is equivalent to a least and a greatest
> member.

The asymmetry is genuine: over the one-element tables naming their element differently, and over the cycles of odd
length, a candidate maps into every member and decides "everywhere" while no member maps into it.  Infiniteness is not
the obstacle — the finite directed paths form an infinite family with a least member — and dually the candidate top must
be a table: the infinite ray decides "somewhere" over the finite paths and maps into none of them.

*Limit.*  Infinite domains have a semantics but no table.  No polynomial procedure is claimed for mixed polarity, and
enumeration is exponential in the number of open tuples.  Under Horn rules with several premises the least member decides
necessity, but no procedure here evaluates at it.  The canonical query is a sentence, not a procedure; deciding whether
one table maps into another is not addressed; the general homomorphism preservation theorem [Rossman 2008, for finite
structures] is not proved.

**Map.**  Extremal decision: `Cascade.Language.HomLE`, `Cascade.Language.posEx_mono`,
`Cascade.Language.extremal_decision`, `Cascade.Language.extremal_verdict`, `Cascade.Language.extremal_forall_iff`,
`Cascade.Language.extremal_exists_iff`.  Polarity: `Cascade.Language.interval`, `Cascade.Language.Formula.occ`,
`Cascade.Language.Formula.PolarityConsistent`, `Cascade.Language.sat_polarity`, `Cascade.Language.interval_exists_iff`,
`Cascade.Language.interval_forall_iff`, `Cascade.Language.interval_verdict`,
`Cascade.Language.MixedPolarity.mixed_polarity_counterexample`.  Implications: `Cascade.Language.Implication.family`,
`Cascade.Language.Implication.closure`, `Cascade.Language.Implication.interior`, `Cascade.Language.Implication.Guard`,
`Cascade.Language.Implication.guard_iff_nonempty`, `Cascade.Language.Implication.verdict_of_not_guard`,
`Cascade.Language.Implication.upper`, `Cascade.Language.Implication.lower`, `Cascade.Language.Implication.verdict_eq`,
`Cascade.Language.Implication.verdict_eq_interval`.  Horn: `Cascade.Language.Clause.Horn`,
`Cascade.Language.Clause.horn_forall_iff`, `Cascade.Language.Clause.dualHorn_exists_iff`,
`Cascade.Language.no_possibility_decider`, `Cascade.Language.no_necessity_decider`,
`Cascade.Language.Boundary.guard_needed`.  Tables: `Cascade.Language.Table`, `Cascade.Language.Formula.eval_iff`,
`Cascade.Language.Listed.verdict_eq`, `Cascade.Language.IntervalSpec.enumVerdict_eq`,
`Cascade.Language.IntervalSpec.extremalVerdict_eq`, `Cascade.Language.IntervalSpec.implicationVerdict_eq`,
`Cascade.Language.IntervalSpec.implicationWork_le`, `Cascade.Language.IntervalSpec.implicationVerdict_agrees_enum`.
Explanations: `Cascade.Language.Listed.explain`, `Cascade.Language.Listed.explain_sound`,
`Cascade.Language.Examples.Correlation.explained`.  Canonical queries: `Cascade.Language.Table.canon`,
`Cascade.Language.Table.sat_canon_iff`, `Cascade.Language.Interp.Visible`, `Cascade.Language.Ghost.no_hom`,
`Cascade.Language.Table.canon_defines_iff`, `Cascade.Language.tops_iff_posEx`, `Cascade.Language.bottoms_iff_posEx`,
`Cascade.Language.extremal_exact_iff`, `Cascade.Language.OddCycle.infinite_family_counterexample`,
`Cascade.Language.Ray.infinite_candidate_counterexample`.
Further declarations of this chapter, not cited above: `Cascade.Language.Examples.Implication.Invisible.mixed_sees`,
`Cascade.Language.Ghost.not_homEquiv`, `Cascade.Language.Implication.family_eq_clauses`,
`Cascade.Language.Implication.guard_iff_closure_le_interior`, `Cascade.Language.Implication.lower_le_upper`,
`Cascade.Language.Implication.polSup_mem`, `Cascade.Language.Implication.upper_eq_meet`,
`Cascade.Language.Implication.verdict_eq_of_homogeneous`, `Cascade.Language.Interp.visible_of_typed`,
`Cascade.Language.MixedPolarity.not_consistent`, `Cascade.Language.Table.homEquiv_iff_posEx`.
## 13. Partial presentations

"The return duct seems to connect to the supply plenum somewhere behind the panel" is a statement about structure that
has not been decomposed: how many parts lie behind the panel, and how they are joined, is not known.  A **partial
presentation** declares what is known about such a structure without fixing a universe of parts or connections, and its
family of completions is infinite whenever anything is open.  This chapter states how route questions over it are
nonetheless answered exactly, when two completions are "the same", and how presentations are glued.

### 13.1 Presentations and completions

A presentation declares **referents**; whole/part pairs among them; referents with **open interiors**, which may own
unboundedly many undeclared leaves; referents whose **boundary is claimed closed**, so that a connection crossing it
needs an authorizing declaration; referents whose existence is **unsettled**; and connections between referents in three
roles — the declared **scope** (`possible`), **evidence** that a connection exists (`known`), and evidence that none does
(`excluded`).  A referent that is not open and has no part is a **point**; one that is not open and has parts is a
**closed whole**.  *Unknown* (open) and *atomic* (point) are different declarations; an undecomposed interior is open, not
empty.

A **completion** is a fully specified graph of anonymous leaves, each owned by at most one declared holder (a referent that owns
leaves directly: an open referent or a point), with directed connections.  It completes the presentation when every
settled referent has a leaf, every connection is **licensed** — not excluded, and every closed boundary it crosses is
crossed under a `possible` declaration — and every known connection is realized.  A known connection between referents
means that *some* leaf of one connects to *some* leaf of the other; it is never attached to every part.  Scope is not
evidence, and evidence grants no permission: a known connection whose realization would cross a closed boundary that no
`possible` declaration covers empties the family.  (A known connection that crosses no closed boundary needs no scope.)

The presentation is **consistent** and its known connections **realizable** exactly when some completion exists.  The
known connections are **resolved** when each is attached directly to two settled holders and licensed, and every settled
referent has a settled holder at or below it; otherwise a known
connection attached to a whole is a genuine disjunction over the whole's parts.  The **route question** asks whether some
leaf of a referent in one list reaches some leaf of a referent in another by `1 … ℓ` connections.

### 13.2 The sandwich

A completion is an interpretation of a one-sorted signature of leaves, with a connection symbol and a unary symbol per
referent; the route question is a positive existential sentence over it, so homomorphically equivalent completions answer
every route question alike (§11.2).  Every completion maps homomorphically into a **top** completion — one leaf per
holder, an exterior hub (one leaf standing for everything outside the declared holders), every licensed connection.  When the known connections are resolved, a **bottom** completion —
the settled points, a core leaf for each settled holder, and the attachment leaves of the known connections — is itself a completion,
and, when the declared containment is sound, it maps into every completion.  By extremal decision (§12.1):

> **Sandwich theorem.**  For a consistent presentation whose known connections can be realized, *yes* is possible iff the
> route holds in the top.  For a presentation with sound containment and resolved known connections, *no* is possible iff
> the route fails in the bottom, and the verdict over all completions is computed from the two evaluations.  Nothing is
> enumerated, and no bound on undeclared leaves is assumed.

The two hypotheses of the lower half are of different kinds.  Sound containment is well-formedness of the declarations,
met by every presentation that mentions only declared referents; resolution makes the bottom itself a completion.  When a
chain of declared wholes passes through undeclared referents, the computed containment is not transitive and the lower
half fails; such declarations are refused as malformed.  The executable route question is proved correct and declines,
with a stated reason, outside its class.

### 13.3 Identity of completions

Leaves are anonymous, so "the same completion" must be relative to a question language (§6.2).  Two identifications are
natural, and different: an admissible **renaming** of leaves, and **identification up to isolated leaves** (same
connections, same owners at connection endpoints, same referents present).  Both preserve every route answer, and they
are incomparable.  The equivalence they generate lies inside homomorphic equivalence (given a settled referent and sound
containment), which lies inside **route agreement**, and each inclusion is strict.  Route agreement is exactly agreement
of the **distance profile** — for each pair of declared referents, the least number of connections of a walk between their
leaves — which is computed by bounded search, so route agreement of two given completions is decided.  Counting lies off
the chain: whether a referent has two leaves separates completions that agree on every route question.  Route agreement
sees distances; homomorphic equivalence sees, in addition, which roles one leaf carries at once.  No single identity
policy is adopted.

### 13.4 Boolean questions, exposure, and claims about unnamed leaves

A Boolean combination of route questions, existence questions and free atoms is decided over all completions without
enumerating them: the procedure ranges over finitely many choices — resolutions, a witness shape per positive atom, truth
values of the atoms the extremes leave undecided — and adds to the bottom one canonical witness walk per positive atom.
On a well-declared presentation it returns the verdict over all completions and never fails to return one; the choices can
be exponentially many.

**Exposure.**  Exposing a whole's declared parts can only narrow the answer field of a route question between declared
referents, and leaves every such field unchanged when the parts' existence is left unsettled; asserting their existence
restricts the fields.  The other operations on presentations — attach, individuate, frame, revise, decompose, split into
alternatives — and their guarantees are listed in the technical references.

**Claims about unnamed leaves.**  A claim may quantify over the leaves of a declared holder, none of them named.  "Some
leaf of the run reaches the drain and the furnace" uses one **common leaf**; "some leaf reaches the drain and some leaf
reaches the furnace" uses two **independent witnesses**; the first implies the second, not conversely.  The existence of
the quantified holders is the question's presupposition, so a vacuous *yes* and an absent *no* are both *inapplicable*.
Every such claim translates exactly into the completion signature, so its possible *yes* is decided at the top and, on
resolved presentations, its possible *no* at the bottom.  Universal claims are decided by neither extreme: possible *yes*
at the top restricted to the largest self-consistent set of holders, possible *no* at bottoms with one idle leaf added for
one holder at a time.  *Limit:* claims with negation (counting leaves needs it), alternating quantifiers, or Boolean
combinations of universal claims have a semantics and an exact translation but no procedure — the one named gap of the
execution layer.

### 13.5 Gluing presentations

`glue P Q` concatenates the declarations of two pieces; nothing is renamed and no identity is inferred — identity is the
declared interface over one shared numbering (*convention*).

* **Fully specified pieces along an explicit interface** sharing no other node: a summary of walk lengths between interface leaves
  through a piece's interior answers every interface question over the glue, and a piece with the same summary changes no
  interface answer.
* **Sealed gluing.**  When interface referents are settled top-level points claimed closed in both pieces and every other
  holder lies inside a closed referent, a route question between endpoints of a cut set is answered from four local
  summaries — top and bottom of each piece.  A stored *answer* is reused only when, in addition, the global consistency,
  realizability and resolution checks are unchanged: with all summaries unchanged, a new observation can still turn a
  determined answer into *no admissible situation*.
* **Gluing through an open, unsettled interface.**  Here the interface holder may own unboundedly many anonymous leaves, and
  amalgamation (§10.3) can be **derived** from the constructors of admissibility for a precise class: a **sealed cut**, whose
  inside admits no licensed connection to the outside except through the interface.  Inside and outside parts of two
  disciplined completions with equal interface values recombine into a completion, so the family is the fibre product of
  its parts over interface values, and every inside question — a question that reads only the inside part — is local at the interface.
A route between inside leaves is not such a question, and inside *route* questions need
  more: a walk can leave through an interface leaf and come back, so the inside answer depends on the outside's
  **excursion summary** (§10.2), and the field keeps each outside part's pair (interface value, excursion summary) together.
* **Extremal excursion summaries.**  With no evidence beyond the presentation, a sealed cut, endpoints on the inside, and
  a presentation with sound containment and resolved known connections, the verdict of an inside route question is
  decided by two pairs, each taken from a single completion — the top and the bottom.  Without resolution there may be no
  bottom pair: a known connection attached to a closed whole can leave no completion whose excursion summary is least.
* **Answering through a split.**  A route question can be answered with one piece summarized; the split procedure is sound,
  agrees with the whole-presentation procedure where both answer, and declines only for unresolved presentations where
  *yes* is possible and for endpoints of unsettled existence.  Along a split with a whole that straddles it, a known
  connection realized inside in one completion and outside in another does **not** recombine: splits are not an instance of
  amalgamation.

*Limit.*  Amalgamation is derived for sealed cuts only; unsealed insides, interface referents with parts, and literal leaf
identity without a naming discipline are outside that class.

**Map.**  Presentations: `Form.Pres`, `Form.Comp`, `Form.Pres.lic_iff`, `Form.Pres.completesB_iff`,
`Form.Pres.nonempty_iff`, `Form.Pres.resolved`.  Sandwich: `Cascade.Language.Completions.routeFml_posEx`,
`Form.Pres.top_completes`, `Form.Pres.bot_completes`, `Cascade.Language.Completions.botHom`, `Form.Pres.possYes_iff`,
`Form.Pres.possNo_iff`, `Form.Pres.bot_ans` and a second proof of it by extremal decision, `Cascade.Language.Completions.ans_of_ans_bot`, `Cascade.Language.Completions.sandwich`, `Cascade.Language.Completions.route_verdict`,
`Form.Pres.struct_of_mentionsOK`, `Cascade.Language.Completions.NonTransitive.possNo_fails`, `Form.Pres.ask_determined`,
`Form.Pres.ask_underdetermined`, `Form.Pres.ask_noAdmissible`.  Identity: `Form.Pres.ans_rename`,
`Form.Pres.ans_of_isoLeafEquiv`, `Form.Pres.OneHolder.rename_not_isoLeaf`, `Form.Pres.agree_route_iff_dist`,
`Form.Pres.routeAgree?_eq_some`, `Cascade.Language.Completions.homEq_of_generated`,
`Cascade.Language.Completions.agree_route_of_homEq`, `Cascade.Language.Completions.TwoLoops.homEq_not_generated`,
`Cascade.Language.Completions.Middle.route_agree_not_homEq`, `Form.Pres.OneHolder.counting_separates`,
`Cascade.Language.Completions.identification_map`.  Boolean questions and exposure: `Form.Pres.askQ_eq`,
`Form.Pres.askQ_isSome`, `Form.Pres.fieldA_expose_sub`, `Form.Pres.fieldA_expose_eq`.  Leaf claims:
`Form.LeafClaim.holds_shared_imp_independent`, `Form.LeafClaimCases.Supply.witnesses_separate`,
`Form.LeafClaim.presupposing_inapplicable_iff`, `Cascade.Language.Completions.tr_correct`,
`Form.LeafClaim.Claim.ask_eq`, `Form.LeafClaim.Claim.ask_refuses_unsupported`.  Gluing: `Form.route_iff_summary`,
`Form.glue_exact`, `Form.reuse_of_summary`, `Form.Pres.ask_glue`, `Form.Pres.ask_glue_reuse`,
`Form.Pres.Open.Cut.recomb_completes`, `Form.Pres.Open.Cut.amalg`, `Form.Pres.Open.Cut.field_local`,
`Form.Pres.Open.Cut.fibre_product`, `Form.Pres.Open.Reentry.inside_route_not_inside_question`,
`Form.Pres.Open.Cut.field_inside_route`, `Form.Pres.Open.Cut.qVerdict_extremal`, `Form.Pres.Open.Cut.qVerdict_extremal_resolved`, `Form.Pres.Open.Split.askLocal_sound`,
`Form.Pres.Open.Split.askLocal_eq_ask`, `Form.Pres.Open.Straddle.no_recombination`.
Further declarations of this chapter, not cited above: `Cascade.Language.Completions.possNo_iff_of_hom`,
`Cascade.Language.Completions.possYes_iff_of_hom`, `Form.LeafClaim.Claim.possNo_bot`,
`Form.LeafClaim.holds_all_of_none`, `Form.LeafClaim.holds_ex_shadow`, `Form.Pres.IsoLeafEquiv.refl`,
`Form.Pres.IsoLeafEquiv.trans`, `Form.Pres.Open.Cut.ans_inside_congr`, `Form.Pres.Open.Cut.ans_of_parts`,
`Form.Pres.Open.Cut.face_const_of_points`, `Form.Pres.Open.Cut.routes_of_disc`, `Form.Pres.Open.Cut.separated_parts`,
`Form.Pres.Open.Reentry.no_inside_factorization`, `Form.glueAsk_iff`.
## 14. The information a question needs

A question may be unanswerable for two quite different reasons.  The family may genuinely leave it open: its meaning is
fully supplied and the admissible situations disagree.  Or the question may lack meaning: it uses a word no one has
interpreted, a law no one has supplied, a description no one has declared.  The first is underdetermination, an answer.
The second is a missing supply, a refusal.  This chapter says exactly what a question needs in order to receive an
answer, and when a supplied meaning is adequate.

### 14.1 Joint questions

Incompleteness is not forced into one representation.  A **joint situation** fixes a reference interpretation, a
completion of a partial presentation, and values for attributes, memberships in interpreted types and **domain slots**.
Admissibility correlates them — denotation implies existence *in that completion* — and reports, constraints and supplied
type content restrict the joint family as a whole; correlation lives in the joint family, as in Chapter 5.

*Example (the leaking pipe).*  Pipe A may connect only to the drain; pipe B, of unsettled existence, may connect to the
drain or elsewhere; the furnace has an open interior.  "The leaking pipe" is A or B.  A supplied constraint says B does not
both drain within one connection and reach the furnace within two; a strict source reports that the leaking pipe drains
within one connection.  In the joint family the leaking pipe may be B, and B may reach the furnace, but no admissible
situation has both.  So "does the leaking pipe reach the furnace within two connections?" is **determined no**, where pairing possible reference with possible structure would admit *yes*.  Recorded
instead of strict, the report imposes nothing, and the answer is underdetermined.

### 14.2 Supplied meanings and their contracts

A domain word — "vents outdoors" — enters a question or a constraint as a **slot** applied to arguments; each application
is a **slot instance**.  A **meaning** interprets the slot as a formula; a **contract** gives a lower and an upper bound that
any faithful meaning must lie between.  The supplied meaning is one reading among those the contract allows, and the
question is when the verdict it gives deserves to be called the answer.  Two standards are separated.

* **Global fidelity**: the supplied meaning lies within its contract at every contracted instance, at every potentially
  admitted situation, whether or not the instance matters.  That is a property of the data.
* **Question-relative fidelity**: it lies within its contract wherever the instance matters *for this question*.  That is
  the property an answer needs.

Global fidelity implies question-relative fidelity for every question; the converse fails.  Answers are given under the
question-relative standard; the global one is a separate, stricter audit with no executable procedure.

### 14.3 Where a reading matters: the stratum and essential instances

A joint situation is **potentially admitted** when it meets every condition of admissibility other than the constraints,
and *some* reading of the slot instances satisfies every constraint there.  The potential stratum mentions no meaning and
no contract, and it contains what the supplied meaning admits — so faithfulness is never judged on a family the supplied
meaning has itself filtered, the circular test of §8.2.

An instance is **essential** at a situation when two readings that differ only there give the situation different
contributions — one admits it and the other does not, or both admit it with different answers.  Readings that agree at
every essential instance give the same contribution, and an essential instance is read by the question or by a
constraint.  A reading is **within the contracts** at a situation when it lies between its contract's bounds at every
instance essential there.  That defines the **reading space** of the question: the potential stratum, within-the-contracts
at the essential instances, the constraints, the answer; a completion-relative reading (§8.2) chooses, at each member of
the stratum, a reading within the contracts there.  (An *essential* instance is the analogue, for slot readings, of an
essential premise in §9.4: changing it alone changes the outcome.)  The supplied reading is **relative** when it is within the contracts wherever it matters on the stratum; a
verdict is **adequate** when every completion-relative reading gives it.

> **Adequacy theorem.**  When the supplied reading is relative, some verdict is adequate iff the reading space is invariant
> (the criterion of §8.2), and the adequate verdict is the supplied verdict.  Any stratum between the potential stratum
> and the situations meeting the other conditions gives the same result.

*Example (two slots).*  One pipe, one attribute (leaking); the question "is it leaking?".  `S` is open — its contract runs
from false to true — and supplied as the attribute; `T` is fixed true by its contract; the constraint is `S ∨ T`.  `T` is
essential at every member of the stratum: whatever the pipe does, some reading makes `S` false there, and then `T` decides
admission.  Supplied false, `T`'s meaning leaves its contract, and the input is refused as unfaithful — naming `T`, and only
`T`, as the culprit — although its supplied verdict is determined *yes*; every faithful reading, which keeps `T` true, gives
underdetermined.  Supplied true, the input is adequate and underdetermined.  Written instead as `S ∨ (T ∨ ¬T)`, neither slot
affects admissibility, nothing is essential, and the input is adequate whatever well-formed meaning `T` is given.

### 14.4 Representation independence

Two constraint lists are **equivalent** when they hold together under every reading of the slot instances at every
situation meeting the other conditions of admissibility.  Every ingredient of the reading space is defined from the
meaning of the constraint list, not from its syntax, so equivalent lists have reading spaces that agree on their stratum,
hence the same supplied verdict, the same faithfulness, the same invariance and the same adequate verdicts.  For the
*procedure's response* two further hypotheses are necessary — the lists must be equally well formed, and they must agree on
the needs that come from no slot (an idle conjunct naming an undeclared description is a defect of the declarations) —
and within them equivalent lists receive responses of the same kind.

### 14.5 The supply a question needs

An instance is **needed** when it is essential at some member of the stratum.  Being needed is decided without consulting
any supplied meaning or contract, and equivalent lists need the same instances.  A question's **needed supplies** are:
well-formed declarations and question; the needs that come from no domain slot — *type content* (the supplied necessary
and sufficient conditions, incompatibilities and generalizations of interpreted types), *typing entries* (a bearer declared
to be read against an interpreted type) and their *role bindings* (the referents that fill the type's roles), as read by
the question, the constraints, the reports and the type content, judged as written; and, at every needed instance, a
meaning and a contract that *instantiate* — that are defined for the instance's arguments — with type content for every
membership they read.  Three facts make this the right standard.

* **It is implied by the written one**: supplying every mentioned slot implies supplying every needed one.
* **Supplies off the needed instances are immaterial**: changing or removing them changes neither the reading space, nor
  the verdict, nor faithfulness, nor adequacy.
* **A missing needed supply is refused, never answered around.**

*Example (an idle unsupplied slot).*  One pipe, one attribute (leaking), one slot `S` whose contract fixes it true, supplied
as "the pipe leaks"; the constraint "leaking and `S`"; the question "is it leaking?".  The answer is determined *yes*.  Add
the conjunct `T ∨ ¬T` for a second slot `T` that has a contract and no meaning.  The two constraint lists are equivalent,
and `T` is needed at no instance, so both inputs are answered *yes*.  A gate that demanded a meaning for every slot the
constraints mention would refuse the second and answer the first: equivalent inputs would receive different responses.
The same holds when `T` has a meaning that violates its contract: the question is entitled to its answer, while the data
is provably not globally faithful.

Like the stratum, essentiality lets the readings of the *other* instances range over all valuations, so "needed" is
semantic but not contract-relative: an instance can be needed although no reading respecting the other contracts lets it
matter, and a meaning outside its contract there is refused although the supplied verdict is the verdict of every
completion-relative reading.  Some refusals are therefore conservative; a contract-relative notion of essentiality is not
defined here.

**Diagnostics and cost.**  A refusal for unfaithfulness names exactly the culprits; a refusal for unresolved meaning names the
contested answers and the **latitude** — the needed instances whose contract leaves the reading open where they matter.
The adequacy procedure decides the analysis; it expands, per reference interpretation, the readings of the slot instances
read, which is exponential in their number.  There is no allowance and no bound on total work.  Claims about unnamed leaves
(§13.4) may appear in joint questions, but no procedure answers them there: constraints remove the top and the bottom from
the family.

**Map.**  `Form.Joint.JInput`, `Form.Joint.JInput.JAdm`, `Form.JointDemo.leak_may_be_B`, `Form.JointDemo.B_may_reach_furnace`,
`Form.JointDemo.not_jointly`, `Form.JointDemo.reach_determined_no`.  Fidelity: `Form.Joint.JInput.GloballyFaithful`,
`Form.Joint.JInput.suppliedRelative_of_globallyFaithful`, `Form.JointPotentialDemo.idle_rival_refuses`.  Stratum and adequacy:
`Form.Joint.JInput.Potential`, `Form.Joint.JInput.potential_supply`, `Form.Joint.JInput.jAdm_potential`,
`Form.Joint.JInput.Essential`, `Form.Joint.JInput.sameOut_of_agree_essential`, `Form.Joint.JInput.essential_mem`,
`Form.Joint.JInput.WithinEss`, `Form.Joint.JInput.SuppliedRelative`, `Form.Joint.JInput.crSpace`,
`Form.Joint.JInput.CRAdequate`, `Form.Joint.JInput.exists_adequate_iff`, `Form.Joint.JInput.jVerdict_of_adequate`,
`Form.Joint.JInput.stratum_insensitive`; the two-slot and idle-slot examples are declared
in a cases module that imports material outside this book, and are checked in the case atlas (`CASES.md`).  Equivalence: `Form.Joint.JInput.ConsEquiv`,
`Form.Joint.JInput.crSpace_agreeOn`, `Form.Joint.JInput.slotAdequacy_repackage`,
`Form.JointPotentialDemo.malformed_written_form`, `Form.JointPotentialDemo.membership_written_form`,
`Form.JointPotentialDemo.role_written_form`.  Needed supply: `Form.Joint.JInput.Needed`, `Form.Joint.JInput.needed_supply`,
`Form.Joint.JInput.needed_repackage`, `Form.Joint.JInput.NeededSupplied`, `Form.Joint.JInput.nonSlotNeeds`,
`Form.Joint.JInput.neededSupplied_of_supplied`, `Form.Joint.JInput.supply_congr`,
`Form.Joint.JInput.slotAdequacy_supply_congr`, `Form.Joint.JInput.slotAdequacy_needs_supply`,
`Form.JointPotentialDemo.needed_not_contract_relative`,
`Form.JointPotentialDemo.conservative_unfaithful`.  The procedure: `Form.Joint.JInput.slotAdequacy`,
`Form.Joint.JInput.slotAdequacy_decides`, `Form.Joint.JInput.slotAdequacy_sound`, `Form.Joint.JInput.slotAdequacy_unfaithful`,
`Form.Joint.JInput.slotAdequacy_unresolved`; leaf claims `Form.LeafClaim.JLeafClaim.jpVerdict_ofJF`.
Further declarations of this chapter, not cited above: `Form.LeafClaim.JLeafClaim.std_inapplicable_iff_not_denotes`.
## 15. Exact answers and executable reasoning

The answer field is defined declaratively, over families that are not given by enumeration: interpretations are
arbitrary functions, so a nonempty admissible family is infinite.  This chapter states how answers are nonetheless
computed exactly, how procedures are made answerable through one entry without ever confusing a refusal with an answer,
and how a reply says what it rests on.  Algorithms, counted costs and refusal reasons are the subject of the technical
references; here only the principles.

### 15.1 Finite witnesses for an infinite family

The family is not enumerated.  Its field can be computed from any finite list of admissible situations that is
**answer-exact** — every admissible situation gives the answer of some listed one — and the book has two general sources of
such lists.  **Locality** (§3.3–3.4): a formula's meaning depends on an interpretation only through the references of descriptions,
existence and the attributes of referents, and on the supplier only at the keys it reads; an attribute of a bearer no
description refers to is invisible to every question.  **Extremes** (Chapters 7 and 12): where a family has a bottom and a
top in an order along which the question is monotone, two evaluations replace the family.

### 15.2 Evaluation over a certified supplier

A supplier of the structural relations is determined by what it says at each key and bearer.  A **decider** declares a
number of wholes and a Boolean test at every key and bearer; it *decides* a supplier when the test is true exactly where
the supplier holds, and then that is the only supplier it decides.  The plainest decider is an **atom table**, a
closed-world list of (key, bearer) entries; a table is admitted only when every entry names a declared whole, and
admission lists every entry that does not — a bad entry is reported, never dropped.

Given a decider, a reference input and a polar question are compiled into a finite problem over the descriptions'
candidates and the existence of their bearers, and solved by a frontier search.  If the decider decides a supplier and the
input passes the well-formedness and scope checks, the unbudgeted run returns exactly the semantic verdict; under any
budget, a returned verdict is that verdict, and otherwise the run reports exhaustion.  Malformed inputs, out-of-scope
questions and `which` questions are refused, each with its own reason.  The search covers the whole admissible family,
whatever the question looks at, so its cost can grow with distinctions the question cannot see; this is the **reference evaluator**, the standard against
which question-directed procedures, defined over particular suppliers, are checked.

**Suppliers that vary.**  The structural relations may differ between members of the family.  Over a set of suppliers
the admissible situations are the pairs (supplier, interpretation admissible under it), and the possible answers are the
union of the members'.  One supplier gives back the fixed semantics; no supplier gives *no admissible situation*.  A
family of suppliers is declared as one table, a **listed** family of tables, or an **interval** of entries known to hold
and entries possibly holding.  An empty interval is a contradictory declaration of what the relations mean, and is
refused, never answered — unlike contradictory *evidence* about a situation, which empties the family and is answered *no
admissible situation*.  For one question, an interval may be replaced by its tables over the relevant open entries, and
the evaluator runs one search per member or per such table, stopping rather than answering when an interval has more
relevant open entries than its allowance.  A family's verdict is not the verdict of any one supplier: over two listed
tables a question can be underdetermined while their union answers *yes*, their intersection *no*, and no fixed supplier
gives the family's verdict; nor do the two ends of an interval decide a question that reads one key positively and
another negatively.

### 15.3 Certified routes and the dispatcher

A **route** carries an executable class test, a procedure, and two proofs: that a passing class test establishes the
route's preconditions, and that under them every answer of the procedure is correct for its setting.  A route may
**decline**, with a reason; a refusal is a different constructor from an answer.  The **dispatcher** validates the question,
tries the registered routes in order, and returns the first answer with the identifier of its route, or refuses, listing
every route with its own reason.  Its theorems hold for every registry and every order: an answer always comes from a
registered route whose class test passed; appending routes never changes an answer already given; and where the setting
admits one answer per question, any two registries in any orders that both answer agree.  Order changes which route
answers, the order in which a refusal lists its reasons, and the cost — never the answer where the setting admits one answer per question,
and never whether some answer is given; changing the registry can change that.  Stopping at an allowance is a refusal, and the
same question may be answered under a larger allowance.

What the fields of a route give is soundness and nothing more: they are only as strong as the setting's correctness
relation, which is stated apart from the procedure and must be checked independently — a relation that ignored part of an
answer would certify any value of that part.  Neither field says that a route ever answers; that is a claim of the
setting's account.

### 15.4 Settings as values, and coverage

A **setting** is a value carrying its question type, answer type, correctness relation, its own type of route identifiers
with what is documented of each, its own resource policy with a default, its validation, and its registries — in which no
two routes share an identifier.  Route identifiers are typed by their setting, so a reply never names a route of another
setting.  The **generic entry** `Cascade.askIn` asks a question of any setting value; every answer is correct, only
registered routes are reported, and where the correctness relation is functional two policies that both answer agree.

**Coverage is a theorem about the dispatcher.**  A route **answers** a question when the question passes validation and the
route is registered, accepts it and never declines it; a route **covers** a question when it may also decline it, but only
at an allowance or for a missing or defective supply — then the dispatcher answers, or refuses with that reason, never
because no route applies.  Covering promises no answer: a route that declines every question at an allowance covers every
question.  A setting states its classes of questions in an **account** — a total classification and, for each class, a
claim proved from the registry under every policy: answered by a named route, covered by a named route, refused by
validation, or a named gap.  **Coverage is not tractability.**

Seven settings of questions are defined in this book:

| setting | questions | correct when | what its account proves |
|---|---|---|---|
| presentation | Boolean questions over every completion of a presentation (§13.4) | the verdict over all completions | every validated question answered |
| leaf claims | claims about unnamed leaves (§13.4) | the presupposing verdict | answered for positive existential bodies and universal bodies over them; every other body refused — the one named gap |
| split | route questions through a split (§13.5) | the verdict of the route atom over all completions | every validated question answered; the split changes which route answers, never the answer |
| joint | joint questions (§14) | the verdict is adequate | answered exactly when the needed supplies are in place and some verdict is adequate with the supplied reading relative; equivalent constraint lists answered alike, within the two hypotheses of §14.4 (proved of the joint routes; the account claims coverage) |
| relational | questions of the general language over listed or interval supply (§12.4) | the semantic verdict over the family | each route answers throughout its class; enumeration declines only at its allowance |
| supplied | reference questions over declared suppliers (§15.2) | the verdict over (supplier, interpretation) pairs | declines only at its allowances; answers above a budget that exists for every question |
| tree | the value at one node of a tree-structured family (§5.4) | the same possible answers as the explicit joint family | every validated question answered; the joint family is never listed |

The tree setting's correctness relation compares the possible answers themselves, since a relation comparing only the
kind of verdict would certify any list.  Only relational enumeration and the supplied route take allowances.

### 15.5 What a reply rests on

A correct answer over a declared family can rest on premises that a reader of the record does not accept: a modelling
convention, a hypothesis added to make the question answerable, a closure the record does not state.  The reply of a
setting does not say so.  The **scope report** does, beside the unchanged reply.  ("Scope" here means what the reply rests on; it is unrelated
to a refusal as *out of scope* and to the declared scope of a presentation in Chapter 13.)

**Statuses are supplied.**  Each premise of a question is tagged `recorded`, `justified` (independently of the record),
`convention`, `hypothetical`, or left **untagged** (the library's `unknown`).  A tag is information given to the procedure, not something
it establishes: `recorded` does not make the record true, and no tag makes the model exhaustive.  Recorded and justified
premises are **warranted**; conventions and hypotheses are **added**; the unadded premises of §9.5 are the warranted and
the untagged ones.  A setting is analysed through a **catalogue**: every
question has finitely many numbered premises and can be asked again with only some of them.  For relational questions the
premises are the constraint sentences; for reference questions over suppliers, the constraints and then the reports.  The
question with only the kept premises is exactly the question over the family those premises admit — the family `Γ_S` of
Chapter 9.

**The report.**  The reply is exactly the setting's reply.  When it is an answer `a`, its scope is one of:

* **all premises warranted** — every premise is warranted;
* **warranted premises suffice** — the question with only its warranted premises receives the same answer;
* **rests on added supply** — with every added premise removed (untagged ones kept) the question receives a different
  answer `b`; where answers are unique, `a` is then *not* the answer without the added premises;
* **depends on untagged premises** — the warranted premises alone give a different answer, the warranted and the
  untagged ones together give `a`: the dependence turns on statuses that were not supplied;
* **not analysed** — a comparison run was refused (for instance at an allowance), and no dependence is claimed.

A refused reply has no scope to report.  For each premise that is not warranted — added or untagged — the report also
says what removing it **alone** does: the answer changes, it stays, or the run was refused.  The scope is decided first,
so an answer that rests on added supply may also need an untagged premise; the single removals show whether any one untagged
premise is needed.  Recorded and
justified premises are never removed.  Single removals and the joint removal answer different questions, as
in §9.4: two added premises that each exclude the same answers are each dispensable alone and jointly needed, so "rests on
added supply" with every single removal dispensable is consistent, and is reported as such.  Where the added premises
empty the family, the reply is *no admissible situation*, never a confident substantive answer, and, when the comparison runs
answer, the report says that the emptiness rests on added supply.  Over a listed relational family, removing premises can only widen the field, so
"rests on added supply" means that some answer the reply excludes is no longer excluded; by the theorem of §9.5, no
support of that exclusion lies inside the premises that were not added — a corollary of the two theorems, not a separate
declaration.  The listed explanation of §12.4 returns one
support with its witness; the report itself returns none.

**What the report does not claim.**  It compares the setting's own answers under fewer premises.  Every statement is
relative to the declared model — candidate lists, the structure supplied, the definitional laws, and whatever the catalogue does not
number; a closure that should be analysed must be written as a premise ("this description denotes none of the other
candidates").  *Warranted premises suffice* is not a claim that the answer is true of the world, and *rests on added supply* is
not a claim that any one added premise is essential.  The theorems hold for every setting with a lawful catalogue and are
proved once, from the soundness of the generic entry.

### 15.6 Extension without editing this book

A new setting is a new value: it is asked with `Cascade.askIn`, sound by the generic theorem, and covered as its account
says, without any edit to this book; with a catalogue, it receives scope reports by the same theorems.  Two tests build
such settings outside the books (`tests/ParitySetting.lean`, `tests/ExtensionProbe.lean`): one with its own semantics, and
one that adds vocabulary to reference questions, lets its interpretation vary over alternatives, and proves that every
question in the old vocabulary keeps its verdict when the list of alternatives is nonempty — and may change it when the
list is empty, the coverage premise of §4.4.  A new route is a constructor of its setting's identifier type, its documented
information and its place in the registry, all in the setting's own module.  *Limit.*  The library's convenience entry
enumerates the library's own settings; a new setting is asked through `Cascade.askIn`, not through that enumeration.

**Map.**  Joint routes: `Cascade.Answer.jointRoutes_answers_iff`, `Cascade.Answer.jointRoutes_repackage`.  Route order: `Cascade.Answer.tryRoutes_answered_iff`, `Cascade.Answer.dispatch_answered_perm`.  Evaluation over
suppliers: `Cascade.Reference.Decider`, `Cascade.Reference.Decider.Decides`,
`Cascade.Reference.Decider.Decides.eq_toAtoms`, `Cascade.Reference.AtomTable`, `Cascade.Reference.AtomTable.decides`,
`Cascade.Reference.AtomTable.problems_eq_nil_iff`, `Cascade.Supplied.run`, `Cascade.Supplied.run_eq_semanticAnswerA`,
`Cascade.Supplied.run_sound`, `Cascade.Supplied.run_budget_cases`, `Cascade.Supplied.run_malformed_reason`,
`Cascade.Supplied.runTable_eq_semanticAnswerA`.  Varying suppliers: `Cascade.Reference.PossibleAnsOver`,
`Cascade.Reference.semanticAnswerOver`, `Cascade.Reference.semanticAnswerOver_eq`, `Cascade.Reference.SupplierFamily`,
`Cascade.Reference.AtomInterval.family_nonempty_iff`, `Cascade.Reference.AtomInterval.possibleAnsOver_iff_members`,
`Cascade.Supplied.runFamily`, `Cascade.Supplied.runFamily_eq_semanticAnswerOver`, `Cascade.Supplied.runFamily_cases`,
`Cascade.Examples.Supplied.varying_family`, `Cascade.Examples.Supplied.interval_mixed`.  Routes:
`Cascade.Answer.Route`, `Cascade.Answer.Route.sound`, `Cascade.Answer.Decline`, `Cascade.Answer.Out.refused_ne_answered`,
`Cascade.Answer.dispatch`, `Cascade.Answer.dispatch_sound`, `Cascade.Answer.dispatch_append`,
`Cascade.Answer.dispatch_refused_reasons`, `Cascade.Answer.answers_agree`.  Settings: `Cascade.Answer.Setting`,
`Cascade.askIn`, `Cascade.askIn_sound`, `Cascade.Answer.Setting.askWith_registered`,
`Cascade.Answer.Setting.answers_agree`, `Cascade.Answer.Setting.AnswersAt`, `Cascade.Answer.Setting.CoversAt`,
`Cascade.Answer.Setting.Account`, `Cascade.Answer.Setting.Claim`, `Cascade.Answer.Setting.presentation`,
`Cascade.Answer.Setting.leafClaim`, `Cascade.Answer.Setting.split`, `Cascade.Answer.Setting.joint`,
`Cascade.Answer.Setting.relational`, `Cascade.Answer.Setting.supplied`, `Cascade.Answer.Setting.tree`,
`Cascade.Answer.treeLocal_possible_answers_matter`.  Scope: `Cascade.Answer.Status`, `Cascade.Answer.Catalogue`,
`Cascade.Answer.Scope`, `Cascade.Answer.ScopeReport`, `Cascade.Answer.Setting.askScoped`,
`Cascade.Answer.Setting.askScoped_reply`, `Cascade.Answer.Setting.scope_onlyWarranted`,
`Cascade.Answer.Setting.scope_warranted`, `Cascade.Answer.Setting.scope_restsOnAdded`,
`Cascade.Answer.Setting.scope_restsOnAdded_not`, `Cascade.Answer.Setting.scope_dependsOnUnclassified`,
`Cascade.Answer.Setting.scope_notAnalysed`, `Cascade.Answer.Setting.scope_noAnswer_iff`,
`Cascade.Answer.Setting.ablation_needed`, `Cascade.Answer.Setting.ablation_dispensable`,
`Cascade.Answer.relationalCatalogue`, `Cascade.Answer.mem_keepConstraints_denote`, `Cascade.Answer.suppliedCatalogue`,
`Cascade.Answer.admissibleA_keepPremises_iff`; adverse cases `tests/ReplyScope.lean`.
Further declarations of this chapter, not cited above: `Cascade.Examples.Supplied.old_vocabulary_agree`,
`Cascade.Reference.AtomInterval.length_members`, `Cascade.Supplied.run_outOfScope_reason`,
`Cascade.Supplied.run_which_reason`.
## 16. What Book I establishes, and what it hands forward

### 16.1 The common grammar

1. **Interpretations** keep descriptions, bearers and attributions apart: a description may fail to denote; a bearer
   carries attributes; a report constrains whatever its description denotes, to the extent its policy says.  Structure is
   read through supplied relations, and a supplier is one among others.
2. **Families** are the objects of inference.  Correlation lives in the family and is lost by products of marginals.
3. **Answer fields** are what questions receive: empty exactly on an empty family, a single answer, or several.
   *Inapplicable* is an answer; a refusal is not.
4. **Operations** on families either change which situations are allowed — with exact monotonicity — or change their
   representation, with an exact statement of what is preserved, for which questions, under which premises.
   Restriction, widening, splitting, expansion, projection, view, hull, reading and summary each have a theorem and,
   where it matters, a counterexample to the converse; four laws of the answer field explain the first four at once.
5. **Two evaluations** decide every monotone question exactly when they bracket the family (in the reflexive–transitive
   closure of the order); for one question, bracketing is sufficient but not necessary; inner and outer families settle
   exactly what lies between their fields.
6. **What an answer rests on** is a matter of supports within a stated catalogue; a reply can say whether its answer is
   warranted by the record or rests on added supply, relative to supplied statuses.
7. **Necessary information** is semantic: a question needs a supply where it is essential under some reading, fidelity is
   judged where readings matter, and the kind of response does not depend on how the constraints are written, within two
   stated hypotheses.
8. **Execution** is certified: a procedure answers only within a proved contract, sets aside only what it shows
   consistent, and reports every refusal as a refusal.

### 16.2 Conditions of use

Everything here is relative to what is supplied: candidate lists, structures, policies, constraints, definitional laws,
type content, meanings and contracts, and the statuses of premises.  Nothing in Book I warrants that any supplied
item is true of a building.  A determined answer says that, given the input, no admissible situation answers otherwise;
it does not say that the input describes the world.  Which family a record warrants — that an inner family is admissible,
that an outer family excludes nothing admissible — is supply, and the bounds of Chapter 7 are conditional on it.  An
approximate indication is an exact answer about bounds, not about the target.

### 16.3 What is not established

* No theory of **state and change**: families can be paired with successors under a supplied transition contract; nothing
  more is claimed about time.
* No **identity over time**; identity of completions is relative to a question language, and no single identity policy is
  adopted.
* No theory of **types** beyond supplied type content and membership as an interpreted coordinate of joint situations.
* No **graded evidence**, quantities, units, tolerances or probabilities.
* No **efficiency theorem** for the general evaluators or joint adequacy beyond the stated counts; cost statements count
  named operations and are not bounds on running time; coverage is not tractability.
* No inference of **domain meaning** from words.
* No procedure for claims about unnamed leaves with negation, alternating quantifiers or Boolean combinations of universal
  claims — the one named gap; no executable audit of global fidelity; neededness is semantic but not contract-relative, so
  some refusals are conservative.
* The converse of extremal decision is proved for finite families of visible tables, and its "everywhere" half fails for
  some infinite families; the general homomorphism preservation theorem is not proved.
* Amalgamation is characterized in general and derived for sealed cuts of presentations only.
* A scope report is relative to the catalogue and the supplied statuses; candidate-list closure, the supplied structure and
  the laws are part of the model it analyses, not premises it removes.

### 16.4 What is handed forward

The family algebra of Chapters 2 and 4–9 is stated for arbitrary situations and answers and imported alone by
`BookI.Families`.  Later work defines its own situations and questions and inherits restriction, expansion, projection,
views, the bracket theorem, bounds, readings and supports with their exact preservation theorems, without re-proving them.
It states its settings as values and asks them through `Cascade.askIn`; it proves the conservativity of its added
vocabulary over the questions it does not read; and it supplies whatever meanings — structure, definitional laws and constraints, types, time — its
questions need.  The boundary it starts from is the set of negative results above.

---

## Notation

| symbol | meaning |
|---|---|
| `Γ` | a family of situations |
| `q : M → A` | a question: a map from situations to answers of any type |
| Field(Γ, q) | the answer field { q(m) \| m ∈ Γ } |
| `Γ\|e` | the restriction of `Γ` by the condition `e` |
| τ(Γ') | the trace image: the old situations that the new situations of `Γ'` describe |
| `L ⊆ Γ ⊆ U` | an inner and an outer family of `Γ` |
| `Γ_S` | the family a premise set `S` admits |
| *yes*, *no*, *inapplicable* | the answers of a polar question |
| `R ; S`, `ker h` | relational composition; the kernel of a map |
