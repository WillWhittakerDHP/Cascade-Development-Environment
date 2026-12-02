# Prepared Book III opening

Source excerpt from `BOOK_III.md`, §§0–6 of the prepared formalization. Its labels report the standing on the historical basis. [Source context and scope](../SOURCES.md).

## 0. The question

Book I is the mathematics of inquiry: a family of admissible cases, a question, and the set of answers the question takes over the family. Book II is the mathematics of organization: participants, wholes, hierarchy, perspectives, relations and their redescription. Book III asks what a *condition of an organized whole* is, at a time or over a time, and what an observation warrants about it. Three questions follow.

1. **Meaning.** What must be supplied about an organized subject, its possible internal configurations and their compatibility over time, for a whole-level condition to have a meaning at all?
2. **Warrant.** What must be supplied about an observation before it warrants an answer about that whole?
3. **Comparison.** How can one ask the same question across differently organized candidates?

There is a dependency here. The possible configurations of a subject, and their histories, are supplied on their own terms. What the subject does in response to an action, and the role a part actually exercises, are later questions that presuppose them (§6).

---

## 1. What an inquiry about an organized whole starts with

**1.1 A description and its candidate referents.** The inquiry starts from a description *d*, the words by which the subject is picked out. A description has a declared list of candidate referents, `Cand(d)`, possibly including "nothing". Two descriptions may certainly denote the same thing while which thing is still open. **[Book I]**

**1.2 Candidate organizations.** Each candidate referent *r* comes with a set `Org(r)` of candidate organizations. An organization says which participants, groupings, interfaces and connections the subject has, and it may leave an open remainder of portions it does not name. **[Book II; open presentations are Book I]** Two organizations of one subject may differ in which coordinates exist. A coordinate that an organization does not have is not a coordinate with a null value: the two are different carriers. **[Proposed; PA-B01]**

**1.3 Cases.** For an organization *o*, write `Case(o)` for the set of its admissible *cases*. Depending on the question a case is a joint configuration (an assignment of a value to every coordinate of *o*) or a history (configurations over a time structure, §3.3). Admissibility is a condition on the joint assignment. It is a relation among the coordinates and in general not a product of the values each coordinate may take. **[Book III: separations]**

**1.4 The case family.** The cases of the inquiry are triples: a referent, one of its organizations, and one of that organization's cases. Formally the carrier is the sum

  M = Σ (r ∈ Cand(d), o ∈ Org(r)), Case(o)

and the *case family* Γ ⊆ M is the set of triples that are jointly admissible: the supplied laws, and every admitted report, may exclude a triple because of its referent, its organization, its case, or their combination. Book I's definitions apply to Γ as they stand, since a Book I family is a set of situations of any type. **[Book I: definition]** A family whose members carry their own organization has a precedent in Book I's joint situations, which fix reference, structure and values together, and in its general language, where domains may vary across a family. This particular sum over varying coordinates remains a proposed construction. **[Open; PA-B01]**

A description can also fail to denote. Preserve that possibility explicitly when the reference policy admits it. The displayed sum describes the denoting branch. On a no-referent branch, state the rule for interpreting the question, including possible inapplicability (PA-A01, PA-A03). Silence about a referent gives no licence to discard that branch. **[Proposed]**

Everything that follows is said of Γ. An organization alternative is never held apart from the configurations and histories it licenses: the unit of possibility is the triple.

---

## 2. One question across differently organized candidates

**2.1 A common answer vocabulary, interpreted per organization.** A whole-level question is given by an answer set *A* and, for each organization *o* in play, an interpretation `q_o : Case(o) → A`. On Γ the question is `q(r, o, x) = q_o(x)`. Each organization reads the question through its own coordinates. One may read it off a designated coordinate, another off all of several, another off a quantity at an interface, another off a whole-level coordinate that its parts do not fix. **[Proposed; PA-A02]**

The interpretations are supply. A shared answer type lets the answers be collected. A common scale, criterion or interpretation must also explain what a comparison of them means. Two yes/no questions can have different subject matter (PA-A02, PA-B02). Three situations must not be confused:

- `q_o` is supplied and defined on the case: the case has an answer.
- `q_o` is supplied and the question presupposes something this organization lacks: under a supplied reading with an *inapplicable* value, those cases realize that value. **[Book I]**
- `q_o` is not supplied: the question is not yet a function on Γ. Reading the missing interpretation as "any of its possible meanings" manufactures an underdetermined field that no supplied meaning would give. **[Book I: separation]**

**2.2 Licence for comparison, first kind: two presentations of one subject.** Suppose two organizations *o*, *o′* are offered as descriptions of one subject. To ask one question of both, a correspondence must be supplied: a relation `R ⊆ Case(o) × Case(o′)` saying which cases describe the same state of affairs. It has to cover the subject, the time and the quantities the question reads. **[Book II supplies maps and correspondences between descriptions and proves what they preserve for route, existence and constituency questions.]**

*Invariance.* **[Derived here.]** Let Γ₁ ⊆ Case(o) and Γ₂ ⊆ Case(o′) be the admissible cases. Assume (a) every case of Γ₁ is R-related to some case of Γ₂ and conversely, and (b) `q_o(x) = q_o′(x′)` whenever `R x x′`. Then the two answer fields are equal. *Proof.* An answer in the first field has a witness *x*; by (a) some *x′* in Γ₂ is related to it; by (b) it gives the same answer; and symmetrically. *Status:* elementary; not formalized. When R is the graph of a map from the finer cases to the coarser, this is Book I's trace law, and the change of presentation is conservative for every old question exactly when the image of the finer family is the coarser one. **[Book I]**

*When invariance fails.* If the coarser presentation identifies two cases on which the question differs, hypothesis (b) cannot hold, and the whole-level answer needs an internal distinction that only the finer presentation has. Book II proves the corresponding statement for route questions: a new-grain question is not determined by the coarse description. **[Book II: scoped]** For condition questions the criterion is open. **[Open; PA-B02]**

**2.3 Licence for comparison, second kind: systems present together.** If the question concerns two connected systems, the cases are joint: a set `J ⊆ Case(o₁) × Case(o₂)` cut out by interface conditions. Three things are known in general. The joint answer field of two questions lies inside the product of their separate fields and can be strictly smaller. Two systems each with admissible cases can have no admissible joint case. Pieces that are consistent in pairs can have no joint assignment. **[Book I]** So independently possible states of each system can describe an impossible combination, and a question about both sides must be read on *J*.

For an interface condition that requires simultaneity, histories need a common time or an alignment that defines simultaneity. Other interface questions may require only a precedence or an alignment of stages. State the temporal relation each question reads. Agreement at the ends of an interval is not enough in the one model where this was examined; the condition was needed at every instant. **[Book III: instance]** A general statement for interacting histories remains open. **[Open; PA-B03, PA-C05]**

**2.4 What a reading warrants while the organization is open.** **[Derived here, from the proposed family in §1.4. The argument is on paper.]** Fix a reading *y*. In each admissible referent–organization alternative, collect the answers from its cases compatible with *y*. The answer field given *y* is the union of those local fields. Each witness to a local answer is a witness in the joint family, and each witness in the joint family belongs to one of the alternatives. This argument requires a defined question with comparable answers, a specified interpretation of the reading on each alternative and explicit treatment of any live no-referent branch.

The reading warrants *a* precisely when at least one compatible case exists and every inhabited alternative gives only *a*. Even if each organization settles the question internally, their answers can differ. Conversely, an observation can settle a question about the whole while leaving its organization and many internal conditions open. An outside observer needs access to a further internal distinction only if the alternatives the observer still admits disagree on the answer and the distinction helps distinguish those alternatives (PA-B06, PA-D01, PA-D02).

---

## 3. Values, criteria and temporal scope

**3.1 Values.** A coordinate takes values in a type that the organization declares: two values, a finite set of named modes, an ordered grade, a quantity with a unit, a tuple, or a constrained range. Book I places no restriction on answer or value types, and nothing in this opening assumes a universal type of whole-level state. **[Book I: definition]** Units, grade orders and ranges-as-values need their own statements. **[Open; PA-C01]**

**3.2 A criterion is a second question.** Separate three things: a *value* `v : Γ → V`; a *criterion* `c : V → A` applied to it (equality with a nominal value, an order comparison, a threshold, membership of a supplied band); and the *evidence* that settles the criterion. **[Derived here.]** The answer field of the criterion is the image of the value's field, `Field Γ (c ∘ v) = c″(Field Γ v)`. Hence the criterion is determined exactly when Γ is non-empty and *c* is constant on the values that survive. *Status:* an instance of Book I's view theorem with *v* as the view. Evidence can therefore settle "inside the band" while leaving the value open, and a supplied range of acceptable values is a different thing from uncertainty about the value.

A comparison across two dates is a criterion on a pair of values. It needs three further supplies: that the two values are of one subject (PA-A04), on one scale (PA-C01), under comparable conditions (PA-C04). **[Open; PA-C02]**

**3.3 Temporal scope is part of the question.** A condition word does not name a question until its scope is given. The scopes to distinguish:

| Scope | The question reads | Note |
|---|---|---|
| instant | the configuration at one time | where occurrences share an instant, also on which side of them **[Book III: scoped]** |
| interval | the configurations over a stretch of time | a positive reading at a time in the window entails “at some time in.” It does not generally entail “throughout.” An existential reading leaves the particular instant open **[Book III: implication and separation]** |
| regime | the times or occasions on which a stated condition holds | the set scoped over may itself be unknown **[Open; PA-C04]** |
| transition | an occurrence, or the configurations just before and after it | ordering two observations does not establish a change **[Book III: separation]** |
| comparison across dates | values at two scope points | §3.2 |

A history must supply enough for each scope used: an order of times for "before" and "after"; a measure of elapsed time for durations; a clock, or an alignment of clocks, for dates. Which results need which is not yet sorted. **[Open; PA-C05, PA-C09]**

**3.4 Laws, evidence and silence.** Three things change which histories are admitted and they are kept apart: a *law* (it defines which histories the family contains), a *report* (it restricts the family when admitted, §4.3), and the *absence* of a report (it restricts nothing unless a completeness claim is admitted). The same report can determine a question on a family whose law holds a condition fixed between observations and leave it open on the family without that law. **[Book III: scoped monotonicity; separation]**

---

## 4. The two partitions, and what a report does

**4.1 The answer partition.** Let *q* be defined and single-valued on Γ. Two cases are in the same *answer class* when *q* gives them the same value. These classes partition Γ, one class for each element of the answer field. No observation need have been made. Exactly one of three things holds: Γ is empty and there are no classes; there is one class and the answer is determined; there are at least two and the answer is underdetermined. **[Book I]**

The hypothesis matters. If some live organization has no supplied interpretation, *q* is not defined on Γ and there is no answer partition to speak of.

**4.2 The observation partition of a deterministic view.** An observation that returns exactly one reading in each case is a function `ω : Γ → Ω`. It depends on where the observer was, when, and through which channel; those are part of its supply. Two cases are in the same *observation class* when ω gives them the same reading. **[Book I]**

- *The view settles the question on Γ* exactly when the question is a function of the reading there; equivalently, when every observation class lies inside one answer class. **[Book I; Book III]**
- *One reported reading y warrants the answer a* exactly when the class of *y* is inhabited and every case in it answers *a*. An empty class warrants nothing. **[Book I]**
- If two cases agree on every available observation and differ in answer, no function of the observations gives the answer on both. **[Book I]**

**4.3 Reports that are not a view.** A source may issue the same report in several situations, different reports in one situation, or none. Such a report is given by its *compatibility relation* `K(ρ, γ)`: case γ is compatible with the source having issued report ρ, under the source's policy. **[Proposed, extending Book I's recorded and admitted reports]**

- *Admitting* ρ restricts Γ to the cases compatible with it. The answer field is then the set of *q*-values on the survivors. *Filing* ρ updates the inquiry log and preserves this family and its physical answer field. **[Book I]**
- Compatible sets of different reports may overlap, and their union need not be Γ.
- **[Derived here.]** Keep the nonempty supports indexed by their distinct report labels. They form a partition of Γ exactly when every case has exactly one compatible label. Coverage makes the partition exhaustive. For a particular pair of labels, disjoint supports alone license excluding one given the other, even if some cases support neither. Here exclusion is about compatibility under the specified policy. A fresh observation made on another occasion is a different question.
- **[Book I]** Fixed predicates on the same complete cases combine by intersection. **[Book III]** When clauses name the same occurrence, a history must satisfy both with a common assignment. Intersect their constraints on (history, assignment), then project to histories. Intersecting separately projected sets can admit a history whose two witnesses disagree. Disjoint sets of names suffice for combining separate satisfaction tests in the stamped model (§8).
- **[Book III: separation. Open; PA-E01–PA-E09.]** A standing policy with retraction can reopen a family even when the physical interval under inquiry stays fixed. Withdrawal, correction and objection raise distinct questions. A filed objection, for example, can leave the active evidence in force under one policy and defeat it under another. The policy, the entry it targets and any independent support all matter.

---

## 5. What is missing, and what it is called

| Situation | What it is | What is missing |
|---|---|---|
| A supply needed to define this question is missing | the proposed question has no answer partition on its full domain | identify the missing interpretation, criterion or scope. If only a correspondence is missing, the separate local questions can still have fields. The cross-presentation inference that uses the correspondence lacks warrant |
| The question presupposes something an organization lacks | the value *inapplicable* on those cases | nothing: this is an answer |
| No admissible case remains | an empty family; nothing is certified, neither an answer nor its negation | consistency: some law, report or supplied meaning must give way, and which one is a revision question (register group E) |
| Several answers survive | an underdetermined field | the present evidence admits cases with different answers. Further evidence or a justified law could resolve them if such a distinction is available |
| A procedure declined | a fact about the procedure | says nothing about the family |

**[Book I for rows 2 to 5; row 1 is Book I's separation applied to this setting; PA-A03]**

---

## 6. What comes later

Two families of questions presuppose everything above and are not used to define it: what role a participant actually exercises under a load or an operating condition, as opposed to what the organization equips it to do; and how the whole responds to an action. A response law may *test* an account of configurations once the account stands. A measured response can be evidence for a separately defined condition under a warranted connection. Defining state through a role whose exercise already presupposes that state would be circular. **[Dependency under investigation, PA-G01]**
