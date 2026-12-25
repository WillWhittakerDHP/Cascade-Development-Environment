/* Book II: Organization. Full chapter-by-chapter treatment. */
(function () {
'use strict';
const App = window.App, S = App.slide, P = App.predict, c = App.c, src = App.src, claim = App.claim, chip = App.chip;
const { W, WD, proof } = App.H;
const act = (id, t, s) => { App.act(id, t); App.acts[App.acts.length - 1].short = s; };
act('w', 'II · Incidence and hierarchy', 'II · Wholes');
act('cl', 'II · Perspectives, cells and possibility', 'II · Cells');
act('rl', 'II · Relations and occurrences', 'II · Relate');
act('rd', 'II · Redescription', 'II · Redraw');
act('as', 'II · Assembly and the landing case', 'II · Land');
act('iq', 'II · Inquiry over organizations', 'II · Ask');

/* =============== WHOLES AND HIERARCHY =============== */
S({ id: 'book2', act: 'w', title: 'Book II: what does “in” need?', kicker: 'Book II · the question Book I could not close',
  html: `<p class="lede">The report says the leak is <i>in the furnace</i>. Someone asks: <b>is it in the utility room?</b></p>
  ${P('b2a', 'Is the answer just “yes”, since a furnace sits in a room?', [
    { t: 'Yes. The furnace is in the room, so anything in the furnace is too.', why: 'That slides over three separate things: that the furnace is <i>placed</i> in the room, that “in” means nesting rather than overlap or contact, and that the leak is a constituent of the furnace and not merely adjacent to it. None of these is in the record.' },
    { t: 'It depends on an organization someone supplies: what is placed where, and what “in” means.', ok: 1, why: 'Book II makes that supply exact. It gives you structures for grouping, nesting, classifying and relating, and it says precisely what each structure does and does not carry.' },
    { t: 'No. The record says furnace, not room.', why: 'Silence is not exclusion, as in Book I. The record leaves the room question open, not closed.' }])}
  <div class="hide" data-after="b2a"><p>Book I’s reference questions read four <b>structural relations</b>. An interpreted organization is one supplier of them (§2.3). That is the hand-off: Book I asks, Book II supplies.</p>
  <table class="tbl"><tr><th>structural relation</th><th>what it asks</th><th>supplied by</th></tr>
  <tr><td>constituent</td><td>is the bearer placed at some atomic blob at or below this blob?</td><td>nesting σ and placement μ</td></tr>
  <tr><td>member</td><td>is the bearer an element of this blob’s <i>meaning</i>?</td><td>the above, plus the partition π</td></tr>
  <tr><td>constituent of a component</td><td>is it below one orthogonal component of the blob?</td><td>π</td></tr>
  <tr><td>reaches</td><td>is there a bounded path of edges between blobs?</td><td>the edges E</td></tr></table></div>
  ${claim('p', 'An interpreted organization supplies exactly those four relations to Book I’s reference questions; Harel’s higraphs are one precise construction of such a supplier (§2.3).')}
  ${claim('s', 'Whether an organization is faithful to a building is the supplier’s premise. Nothing in the book derives it from the record (§2.4).')}
  ${claim('o', 'No physical ontology: membership is not adjacency, overlap is not contact, and sharing a class is not sharing a place (How to read this book).')}`,
  deeper: src(['Book II How to read this book', '§2.3 Organizations supply the structural relations', '§2.4 What an organization does and does not say', 'Book I §3.3 Structure is supplied']) });

S({ id: 'incidence', act: 'w', title: 'Four things “share” runs together', kicker: '§1.1',
  html: `<p>The most primitive organizational datum is an <b>incidence</b>: which participants take part in which wholes. Draw one, and see how many different things “share” could mean.</p>${W('incidence')}
  ${P('n0', 'W1 overlaps W2, and W2 overlaps W3. Do W1 and W3 overlap?', [
    { t: 'Yes: overlap chains.', why: 'Overlap is <i>not</i> transitive. W1 = {a, b}, W2 = {b, c}, W3 = {c, d}: each neighbouring pair shares a participant, and W1 and W3 share none.' },
    { t: 'Not necessarily. They are connected, not overlapping.', ok: 1, why: 'That is the third relation in the list: <b>connected</b> through a chain of overlaps. Its closure is an equivalence on inhabited wholes.' }])}
  ${proof('Overlap, connected, same contents, same whole: four different relations', [['I', 'incidence', 'a relation between participants and wholes'], ['E', 'extensional', 'no two distinct wholes have the same contents']], [['I', 'Overlap is symmetric, and holds of a whole with itself exactly when that whole is inhabited.'], ['I', 'It is not transitive; its transitive closure adds pairs, and that closure is an equivalence on inhabited wholes (“connected”).'], ['I', 'Two wholes with no participant have the same contents and are different wholes.']], 'Overlap, connectedness, same contents and same whole are four relations, and “same whole” is read from contents only if the incidence is extensional.', 'It tells you which of your own words are doing the work when a report says two things “share” something.')}
  ${claim('p', 'Participation is a relation within each situation, never a restriction of the family. Wholes and participants are dual (§1.1).')}`,
  deeper: src(['§1.1 Four things the word “share” runs together']) });

S({ id: 'suffice', act: 'w', title: 'When contents are enough', kicker: '§1.2',
  html: `<p>Which questions about wholes can be answered by looking only at what is <i>in</i> them?</p>
  ${P('su1', '“Do these two wholes overlap?” and “Are these the same whole?” Which can always be answered from contents?', [
    { t: 'Both.', why: 'Two empty wholes have the same contents and are different wholes. Contents cannot see that.' },
    { t: 'Overlap, but not “same whole” unless the incidence is extensional.', ok: 1, why: 'Overlap reads only whether some participant is in both. “Same whole” can fail to be a function of contents.' },
    { t: 'Neither: they need the whole’s identity.', why: 'Overlap is a function of the contents alone.' }])}
  ${proof('A question is answerable from contents exactly when it never splits equal contents', [['V', 'a view', 'the contents map, sending a whole to its set of participants'], ['Q', 'a question language', 'the observations “is p incident to w?”, one per participant']], [['V', 'A question is sufficient on the view when it never distinguishes two wholes with the same contents (Book I §6.1).'], ['Q', 'The one-per-participant observations form a question language on wholes; two wholes agree on all of them exactly when their contents are equal (Book I §6.2).'], ['V', 'Overlap is a function of contents, so it passes. “Same whole?” can distinguish equal-contents wholes, so it fails on a non-extensional incidence.']], 'A question can be answered from contents exactly when it never distinguishes two wholes with the same contents.', 'It is the template for every later “is this question blind to this detail?” argument in the book.')}
  <p class="small muted">Next slide: the grouping that an incidence determines.</p>`,
  deeper: src(['§1.2 When contents suffice', 'Book I §6.1 Views and abstraction', 'Book I §6.2 Sameness relative to a question language']) });

S({ id: 'groupings', act: 'w', title: 'Groupings and nesting', kicker: '§1.2',
  html: `<p>Every incidence determines a <b>grouping</b>: given a set of participants, the participants that <i>every</i> whole containing them also contains. Choose a set and see whether the incidence can separate it from anything bigger.</p>${W('closure')}
  ${claim('p', 'The closure is the intersection of the contents of the wholes containing the set, through a Galois connection between participants and wholes (Birkhoff’s polarities; formal concept analysis).')}
  ${P('gr1', 'In a nesting of wholes, is “is a member of an inner whole” the same as “is a member of the outer one”?', [
    { t: 'Yes: inherited membership is immediate membership.', why: 'Only when membership is already closed upward. Otherwise a member of an inner whole may not be listed in the outer one.' },
    { t: 'Only when membership is closed upward.', ok: 1, why: 'That is the exact condition. Likewise a shared part gives a shared member only if the part is <i>inhabited</i>.' }])}
  ${claim('p', 'Wholes can overlap without containing one another and without sharing any inhabited part (§1.2).')}`,
  deeper: src(['§1.2 Groupings, and Nesting without confusing levels']) });

S({ id: 'interp', act: 'w', title: 'An empty whole changes nothing you can ask by overlap', kicker: '§1.3',
  html: `<p>Overlap is a positive existential question: <i>there is a participant in both</i>. Extensionality is not. Add another empty whole and see which moves.</p>${W('emptywhole')}
  ${proof('Why overlap cannot see an empty whole', [['H', 'homomorphism', 'a map of incidences preserving incidence'], ['PE', 'positive existential', 'a sentence built from ∃ and ∧ over incidence, like overlap']], [['PE', 'Overlap is ∃p. inc(p, w) ∧ inc(p, w′): a positive existential formula.'], ['H', 'A homomorphism carries every positive existential sentence forward (Book I §11.2).'], ['H', 'Adding a whole with no participant, when some whole exists, is a homomorphic equivalence: each structure maps into the other.']], 'No overlap question distinguishes the two structures. Extensionality needs negation and a universal quantifier, so it does.', 'It is the model for every “this question cannot tell those apart, but that one can” argument in Book II: it will return for parallel occurrences and for at-most-one connections.')}
  ${claim('p', 'Bearer identity is not whole equality and not membership. A bearer is a participant; a whole is a whole; placement is a supplied relation between them (§1.3, Remark).')}`,
  deeper: src(['§1.3 Incidences are interpretations', 'Book I §11.2 Transport: what survives a map']) });

S({ id: 'hierarchy', act: 'w', title: 'Constituency is not membership', kicker: '§2.1 · §2.2',
  html: `<p>A <b>higraph</b> nests blobs, and a blob’s subblobs can be split into <b>orthogonal components</b>. A model gives each atomic blob some elements: a blob with one component means the <i>union</i> of its subblobs’ meanings; a blob with several means the <i>product</i> of its components.</p>
  <p>An <b>interpreted organization</b> adds a placement: which bearers sit at which atomic blobs. Two relations then look alike and are not.</p>
  ${P('m1', 'The heater has two orthogonal components, Fuel = {Gas, Electric} and Vent = {Atmospheric, Power-vented}. Is the bearer at Gas an <i>element</i> of the heater’s meaning?', [
    { t: 'Yes: Gas is placed inside the heater.', why: 'That is constituency, and it is true. But the heater’s meaning is a set of (fuel, vent) configurations, and no bearer is a tuple.' },
    { t: 'No: it is a constituent, but the meaning is pairs.', ok: 1, why: 'Constituency reads nesting and placement only and is blind to the partition. Meaning-membership is not.' }])}
  <div class="hide" data-after="m1">${W('heater')}</div>
  ${proof('Where constituency and membership part ways', [['σμ', 'nesting and placement', 'constituency reads σ and μ only'], ['π', 'the partition', 'a partitioned blob means tuples, one entry per component'], ['atom', 'placement at atoms', 'μ is read only at atomic blobs']], [['σμ', 'A bearer is a constituent of a blob when μ places it at an atomic blob at or below it: independent of π.'], ['π', 'At a partitioned blob the meaning is the tuples with one entry per orthogonal component; no element of a tuple-set is a tuple of the bearer.'], ['atom', 'At atomic blobs and unions the meaning is the bearer’s own elements, so membership agrees with constituency there.']], 'Membership coincides with constituency in a region with no partitioned blob, and fails at every partitioned blob.', 'It tells you which reading of “the furnace is part of the heater” you have licensed before you reason with it. It is also why an empty component empties the whole product (annihilation).')}
  ${claim('p', 'An organization is the same in every interpretation. Whether a bearer exists or is denoted is a separate question (§2.2).')}`,
  deeper: src(['§2.1 Harel’s higraphs', '§2.2 Interpreted organizations: constituency and membership']) + '<p>Cascade checks a finite presentation of a higraph: cycle-freeness, Harel’s printed disjointness clause, and the stronger reflexive clause (different components have disjoint <i>reflexive</i> descendants), and proves that the checks decide what they test. The two clauses differ.</p>' });

S({ id: 'supplies', act: 'w', title: 'Descriptions are not blobs; edges are between blobs', kicker: '§2.3 · §2.4',
  html: `<p>Two temptations. <b>First:</b> give each description its own atomic blob holding what it denotes. <b>Second:</b> read an edge between blobs as a connection between everything inside them.</p>
  ${P('sp1', 'Encode “the supply line” and “the line that feeds the heater” as two atomic blobs, each holding the pipe it denotes. Can the two descriptions co-refer?', [
    { t: 'Yes: both blobs can hold the same pipe.', why: 'Harel’s models place <i>disjoint</i> sets at distinct atomic blobs. Two blobs can never hold one bearer.' },
    { t: 'No: the encoding forbids it, although the reference layer permits it.', ok: 1, why: 'That is the exact cost. So bearers are related to blobs only through placement: a bearer is <i>placed at</i> atomic blobs; it is not a place.' }])}
  <div class="hide" data-after="sp1"><p>Now the edge. The organization says Furnace → Duct system. Ask about particular parts:</p>${W('edges')}</div>
  ${claim('p', 'Edges join blobs, not constituents. Cascade reads them as relations between blobs; what a connection means for the things connected is supplied as a link meaning or a domain slot (§2.4).')}
  ${claim('p', 'Meanings are ordered and nested: the label-ordered meaning refines Harel’s set-of-entries reading, and flattening is not injective. “Which component did this come from?” is a meaningful question.')}
  ${claim('s', 'The organization itself is supplied. Its faithfulness to a building is the supplier’s premise.')}`,
  deeper: src(['§2.3 Organizations supply the structural relations', '§2.4 What an organization does and does not say', 'Book I §14 joint questions and domain slots']) });

S({ id: 'round5', act: 'w', title: 'Round 5', kicker: 'Quiz',
  html: App.round('r5', { title: 'Wholes and hierarchy', intro: 'Four connected questions: the same building, read through different structures.', qs: [
    { kind: 'predict', prompt: 'A heater has Fuel and Vent components. The Vent component’s meaning is <b>empty</b>. Is Gas still a <i>constituent</i> of the heater, and does the heater have configurations?',
      options: [
        { t: 'Gas is not a constituent; the heater has no configurations.', why: 'Constituency reads placement and nesting only. Emptying a component’s meaning does not move any placement.' },
        { t: 'Gas is still a constituent; the heater has no configurations.', ok: 1, why: 'Annihilation: a product with an empty factor is empty, however unrelated the other components are.' },
        { t: 'Gas is a constituent and the heater still has Gas configurations.', why: 'A configuration needs an entry for every component, including the empty one.' }],
      explain: 'Constituency is blind to the partition; meaning is not.', revisit: 'Constituency reads σ and μ, not π; an empty component annihilates the product (§2.2).' },
    { kind: 'which premise', prompt: 'You collapse the partition so the heater has <i>one</i> component. Gas becomes a member of the heater’s meaning. Which premise changed?',
      options: [
        { t: 'The placement of Gas.', why: 'Placement did not move. Gas was a constituent before and after.' },
        { t: 'The partition π: meaning is now a union, not a product.', ok: 1, why: 'The element at Gas is now an element of a union of the subblobs’ meanings.' },
        { t: 'The edges.', why: 'Edges play no part in membership.' }],
      explain: 'The difference between constituency and membership is exactly π.', revisit: 'Membership = constituency when no blob is partitioned (§2.2).' },
    { kind: 'transfer to new ground', prompt: 'The record has an edge from “furnace” to “duct system”. A reader concludes that the blower is connected to the trunk duct. What did they assume?',
      options: [
        { t: 'Nothing: edges connect what is inside the blobs.', why: 'That is the assumption. Edges are between blobs.' },
        { t: 'That the connection means “every constituent to every constituent”, a link meaning nobody supplied.', ok: 1, why: 'The edge is a fact about blobs. For constituents a meaning has to be supplied, or the procedure refuses.' }],
      explain: 'A refusal here is honest: no link meaning, no answer about the pair.', revisit: 'Edges are between blobs; link meanings are supplied (§2.4).' },
    { kind: 'transfer to new ground', prompt: 'Two wholes both have no participants. A reader says “same contents, so same whole.” Which relation did they assume was extensional?',
      options: [
        { t: 'Overlap.', why: 'Overlap is positive existential and cannot see empty wholes at all.' },
        { t: 'The incidence: no two distinct wholes with equal contents.', ok: 1, why: 'Extensionality needs negation and a universal. It fails with two empty wholes.' }],
      explain: 'This is the slide-5 point again, in a new setting.', revisit: 'Overlap cannot see an empty whole; extensionality can (§1.3).' }] }) });

/* =============== PERSPECTIVES, CELLS, POSSIBILITY =============== */
S({ id: 'perspectives', act: 'cl', title: 'Perspectives are not orthogonal components', kicker: '§3.1',
  html: `<p>A heater is classified by fuel and by venting. Both classify the <i>same</i> heaters. Could we simply make Fuel and Vent the two orthogonal components of one blob?</p>
  ${P('pe1', 'Try it: bearer 3 is both Gas and Power-vented. Where does it go?', [
    { t: 'Below Gas in the Fuel component and below Power-vented in the Vent component.', why: 'That is the proposal that fails: a bearer beneath both components violates Harel’s clause that different components have disjoint descendants.' },
    { t: 'Nowhere: orthogonal components cannot share bearers.', ok: 1, why: 'Under the printed clause no bearer lies strictly below two orthogonal components, and under the reflexive clause no bearer is in both at all. Components are independent <i>parts</i>; perspectives are different <i>classifications</i> of the same bearers.' }])}
  <div class="hide" data-after="pe1">${W('orthofail')}</div>
  ${claim('p', 'The printed clause admits exactly one remaining case: a bearer placed at an atomic subblob that is itself one component’s subblob and lies strictly below the other’s (§3.1).')}`,
  deeper: src(['§3.1 Perspectives are not orthogonal components', '§2.1 Harel’s higraphs (the two disjointness clauses)']) });

S({ id: 'cells', act: 'cl', title: 'Cells: no combination invented', kicker: '§3.2',
  html: `<p>The fix: put the perspectives side by side, put classes below them, and below the classes only the <b>class signatures</b> (the <b>cells</b>) that some bearer actually has.</p>
  ${P('ce1', 'Bearers: 1 is Gas and Atmospheric; 2 is Electric and Power-vented; 3 is Gas and Power-vented. Does the organization contain an <i>Electric and Atmospheric</i> cell?', [
    { t: 'Yes: both classes exist, so their combination does.', why: 'That is the invention the design refuses.' },
    { t: 'No: no bearer has that signature.', ok: 1, why: 'Two classes share a cell only if some bearer is in both. This is not a claim that the combination is impossible. It is simply absent.' }])}
  <div class="hide" data-after="ce1">${W('cells')}</div>
  ${proof('Why a cell organization invents nothing', [['sig', 'class signature', 'the set of classes a bearer is in'], ['cell', 'cells', 'only the signatures some bearer has, placed below their classes']], [['sig', 'Each bearer has a class signature.'], ['cell', 'The organization places a cell below the classes of a signature only if a bearer has exactly that signature.'], ['cell', 'So two classes share a cell only if some bearer is in both.']], 'No combination is invented. For any number of perspectives, the organization is well formed in Harel’s sense, and a bearer is in a class exactly when the classification puts it there.', 'It lets overlapping classifications live in one organization without pretending they are independent.')}
  ${claim('p', 'One organization is not a list of alternatives: in a three-perspective organization one bearer is in two classes at once, while a list of single-class alternatives has it in each in some alternative and in both in none (§3.2).')}`,
  deeper: src(['§3.2 Cell organizations carry overlap']) });

S({ id: 'generator', act: 'cl', title: 'From a classification to an organization', kicker: '§3.2 · the executable generator',
  html: `<p>The executable side takes a finite classification: perspectives; classes <b>tagged</b> with a perspective; <b>listed bearers</b>; a membership test. It produces an interpreted organization that passes the well-formedness check for <i>every</i> input.</p>
  ${P('ge1', 'A class is not tagged with any existing perspective (an “orphan”). Does the generated organization still equal the cell organization?', [
    { t: 'Yes: the generator always agrees with the cell organization.', why: 'Only when every class is tagged by an existing perspective. An orphan class separates generated cells that the cell organization merges.' },
    { t: 'Not without the tagging condition.', ok: 1, why: 'The book shows this for one instance and proves no general converse. It is a reason to tag every class.' }])}
  ${claim('p', 'Restricted to the listed bearers, with every class tagged by an existing perspective, the generated organization <i>is</i> the cell organization up to an isomorphism of higraphs preserving and reflecting subblobs, components, edges and placements.')}
  ${claim('p', 'Class and perspective constituency are the classification, computed by executable constituent sets; meaning equals constituency because no blob is partitioned.')}
  ${claim('o', 'Without the tagging condition the isomorphism can fail, shown for one instance; no general converse is proved.')}`,
  deeper: src(['§3.2 The executable generator']) });

S({ id: 'listing', act: 'cl', title: 'What an answer over a classification speaks of', kicker: '§3.3',
  html: `<p>A generated organization places a bearer only if it is <b>listed</b>. So “is bearer 9 in the Gas class?” can return <i>no</i> for very different reasons. Try them.</p>${W('listing')}
  <table class="tbl"><tr><th>the bearer is…</th><th>what a determined <i>no</i> means</th></tr>
  <tr><td>listed, in another class of the same perspective</td><td>the supplied classification does not put it in this class: a negative about the classification, not physical absence</td></tr>
  <tr><td>listed, in no class of the perspective</td><td>the classification puts it in none; whether the record leaves it unclassified or outside every class, the classification does not say</td></tr>
  <tr><td>listed, in no class at all</td><td>the same: in no class</td></tr>
  <tr><td>not listed</td><td>nothing about the bearer: it is placed nowhere, so every structural atom about it is false</td></tr></table>
  ${proof('Listing invariance: when a negative is about the classification', [['L', 'candidates listed', 'every candidate bearer of the input is listed'], ['R', 'class blobs only', 'the question, constraints and definitional laws read only class blobs']], [['L', 'The root, perspectives and classes are numbered independently of the listing; cells are numbered after them.'], ['R', 'At a class blob, constituency of a listed bearer is exactly what the classification says; membership and reachability reduce to it.'], ['L', 'Extending the listing, with the listed bearers classified as before, therefore changes none of the atoms the question reads.']], 'The verdict is the same over every listing extension.', 'The listing marker says which case you are in. <b>unlisted</b> beats <b>cellBlobs</b> beats <b>unclassifiedAlong</b>; <b>listed</b> is the case where the theorem applies.')}
  ${claim('p', 'The generator places unlisted bearers nowhere; the cell organization over all ℕ places them in one extra orphan cell. Either way “not listed” and “in no class” look the same unless the listing is carried with the answer.')}
  ${claim('p', 'The marker checks every perspective read by the question, by the input’s constraints or by any definitional law of the input, including a law that neither the question nor a constraint calls; reading the root reads every perspective. It reads the candidates of every declared description. It is conservative in that sense.')}
  <p>What the marker cannot see is a record that decides some of a perspective’s classes for a bearer and leaves the others open. A classification decides every membership of every listed bearer, so it has already turned each open entry into a <i>no</i>, and the record has to be supplied in some other shape.</p>
  ${P('lsopen', 'Bearer 5’s record leaves its fuel open, so you give it no Fuel class, and the marker reports it. Bearer 6’s record says Gas and leaves Electric open: it may be dual-fuel. Asked of an input whose only candidate is bearer 6, what does “is it Electric?” return?', [
    { t: 'A <i>no</i> marked unclassified along Fuel, as for bearer 5.', why: 'Bearer 6 is in Gas, a class of Fuel, so it is classified along Fuel and there is nothing for the marker to report.' },
    { t: 'A determined <i>no</i> marked <b>listed</b>: the open entry reads as a decided negative.', ok: 1, why: 'The classification has to decide whether bearer 6 is Electric, and it says no; bearer 6 is in some Fuel class, so the marker is listed. Giving one bearer no class protects that bearer only. It fails as soon as bearers leave different, overlapping sets of classes open.' }])}
  ${claim('p', 'Split the perspective so that in each new perspective, for <i>every</i> bearer, the record either decides every class or places the bearer in none. Then a candidate bearer left open in a class is in no class of the perspective that holds it, and the marker is not listed whenever that perspective or the root is read. The split does not keep which entries were open: for one bearer, “Gas decided no, Electric open” and “Gas open, Electric decided no” give the same classification and the same marker.')}
  ${claim('p', 'To keep every yes, no and open entry, give each class a perspective of its own with an explicit “not” class: Gas? with classes Gas and not-Gas, Electric? with Electric and not-Electric. Bearer 6 is then in Gas and in no class of Electric?, so “is it Electric?” is marked unclassified along Electric?, while a decided negative sits in its “not” class and is not marked.')}
  ${claim('p', 'Where the question is which memberships may actually hold, read the record as an interval of suppliers (Book I §15.2): an open entry is possibly holding, and the answer over the family of suppliers is underdetermined, not a scoped negative.')}`,
  deeper: src(['§3.3 What an answer over a generated classification speaks of', '§9.5 What a reply rests on, and what it speaks of', 'Book I §15.2 Evaluation over a certified supplier']) + '<p>The perspectives the marker checks are <code>Organization.CellGen.Spec.readPersps</code>, built from the keys of the question, the constraints and every definitional law. That a <b>listed</b> marker covers every candidate along each of them is <code>Organization.CellGen.Spec.cellScope_listed_covered</code>; the split’s protection rests on it. The per-class construction and the two failures (the lost open entries, bearer 6) are argued in the prose of §3.3; no Lean theorem states them.</p>' });

S({ id: 'product', act: 'cl', title: 'Product meaning is a different tool', kicker: '§3.4',
  html: `<p>Harel’s product meaning combines aspects with <b>disjoint</b> bearers into tuples. The product presentation of a classification puts one orthogonal component under the root per perspective. Say which perspective classifies each bearer.</p>${W('product')}
  ${claim('p', 'The product presentation is well formed exactly when no listed bearer is classified by two different existing perspectives; the boundary is drawn by perspective tags, not classes.')}
  ${claim('p', 'With at least two perspectives the root means exactly the label-ordered tuples with one listed bearer per perspective; every classified bearer is a constituent of the root and none is a member; the meaning is empty iff some perspective classifies no listed bearer (annihilation, with its converse).')}
  ${claim('o', 'Only the root is partitioned; product presentations with partitioned classes are not generated (§3.4, Limit).')}`,
  deeper: src(['§3.4 Product meaning is a different tool']) });

S({ id: 'possibility', act: 'cl', title: 'Possibility is a separate supply', kicker: '§3.5',
  html: `<p>Two bearers have signatures 110 and 011. Is 111 possible? What about 000? A combination that no bearer has is not thereby impossible.</p>
  ${P('po1', 'Suppose every <i>pair</i> of classes (A1 with B1, A0 with C1, and so on) occurs together in some allowed signature. Is every triple of classes then allowed?', [
    { t: 'Yes: if all the pairs are fine, so is the triple.', why: 'That is pairwise-to-joint reasoning, and it fails: parity gives a counterexample, tried below.' },
    { t: 'No. Pairwise possibility is not joint possibility.', ok: 1, why: 'The allowability form of “pairwise consistent marginals with no joint” (Book I §10.3).' }])}
  <div class="hide" data-after="po1">${W('parity')}</div>
  ${claim('p', '<i>Realized</i>, <i>allowed</i>, <i>excluded</i> and <i>not yet supplied</i> are four distinct statuses; “not yet supplied” is the absence of an allowability supply (§3.5).')}
  ${claim('p', 'Cells indexed by a supplied set of allowed signatures give an organization of possibilities, in which an allowed but unrealized combination becomes visible.')}`,
  deeper: src(['§3.5 Possibility is a separate supply', 'Book I §10.3 Interfaces and amalgamation']) });

S({ id: 'laws', act: 'cl', title: 'Classification laws are constraints, and they reach the unnamed', kicker: '§3.6',
  html: `<p>A <b>classification law</b> is a regularity about which class signatures bearers may have: “every liner portion lies outside the air-supply whole.” It is a <i>constraint</i> in Book I’s sense, not a definitional law: it removes classifications.</p>
  ${P('la1', 'A portion is known only to be a liner. It is unnamed, and no record says whether it is in the air-supply whole S. With the law in place, is it in S?', [
    { t: 'Underdetermined: nothing says.', why: 'True without the law. With it, a liner cannot be in S.' },
    { t: 'Determined no, but only because of the law.', ok: 1, why: 'Take the law away and the answer reopens. Try it.' }])}
  <div class="hide" data-after="la1">${W('law')}</div>
  ${claim('p', 'A law about <b>unnamed</b> bearers cannot be read off the organization of the named ones: an unnamed bearer can take any signature, and a law checked only on named bearers can hold while the law fails (§3.6).')}
  ${claim('p', 'Deletion-stable semantics: the family under several laws is the intersection of the single-law families, and deleting a law re-admits exactly its violators.')}
  ${claim('p', 'Laws and allowed combinations are different supplies: implication laws are pointwise allowability constraints, and an existential law is not.')}`,
  deeper: src(['§3.6 Classification laws are constraints on admissible organizations', 'Book I §3.4 Inputs, constraints and laws', '§8.1 The landing case (three classification premises)']) });

S({ id: 'round6', act: 'cl', title: 'Round 6', kicker: 'Quiz',
  html: App.round('r6', { title: 'Perspectives, cells and possibility', qs: [
    { kind: 'predict', prompt: 'Bearer 9 is a candidate for “the unit” but is not listed. “Is it in the Gas class?” returns no. Which sentence is true?',
      options: [
        { t: 'The house is not gas.', why: 'An unlisted bearer is placed nowhere, so every structural atom about it is false by construction.' },
        { t: 'It speaks of the listing: nothing was classified.', ok: 1, why: 'That is the <b>unlisted</b> marker. List it and the same question can flip to yes.' }],
      explain: 'The marker is conservative: it reads every candidate of the input.', revisit: 'A negative about an unlisted bearer is a statement about the listing (§3.3).' },
    { kind: 'which premise', prompt: 'Every pair of classes among three perspectives is allowed together, yet “A1, B1, C1” is not. What kind of fact is that?',
      options: [
        { t: 'A contradiction: pairs force the triple.', why: 'No. Pairs do not force triples.' },
        { t: 'Pairwise possibility without joint possibility; allowability is a separate supply.', ok: 1, why: 'With a parity rule, every pair of classes is allowed and the triple is excluded.' }],
      explain: 'The parity example is the allowability form of pairwise-consistent marginals with no joint.', revisit: 'Pairwise possibility is not joint possibility (§3.5).' },
    { kind: 'transfer to new ground', prompt: 'A law says “every duct portion is outside the electrical zone.” Checked on the three named portions, it holds. An unnamed portion is a duct. Is it outside the zone?',
      options: [
        { t: 'Yes: the law holds.', why: 'It holds <i>on the named portions</i>. A law about unnamed bearers is not read off the named ones.' },
        { t: 'Only if the law is accepted for unnamed bearers; checking the named ones does not supply it.', ok: 1, why: 'Accepted, it determines the unnamed portion’s class. Without it, the unnamed portion can take any signature.' }],
      explain: 'Laws constrain admissible classifications; they do not follow from the named part.', revisit: 'A law about unnamed bearers cannot be read off the named ones (§3.6).' },
    { kind: 'transfer to a real case', transfer: 'CP10-R1-004', lead: 'A case from the second draw (assembly and system scale). Several hypotheses compete for the same observations. Say which observations exclude which, and what the record cannot tell you.' }] }) });

/* =============== RELATIONS AND OCCURRENCES =============== */
S({ id: 'lifts', act: 'rl', title: 'Four readings of “zone A is attached to zone B”', kicker: '§4.1',
  html: `<p>A record says two zones are attached. What does it say about the <i>rooms</i> in them?</p>
  ${P('li1', 'Every room of zone A is attached to <i>some</i> room of zone B, and every room of B has some room of A attached. Is there a way to give each room of A its own distinct partner?', [
    { t: 'Yes: everyone is covered, so everyone can be paired.', why: 'Three rooms of A that all attach to the same two rooms of B are covered from both sides, but two rooms cannot partner three.' },
    { t: 'Not necessarily: coverage from both sides does not give a matching.', ok: 1, why: 'Hall’s theorem is the exact criterion: every set of rooms of A has at least as many partners as members.' }])}
  <div class="hide" data-after="li1">${W('lifts')}</div>
  ${proof('The four lifts, and what follows from what', [['R', 'a relation between participants', 'rooms of A to rooms of B'], ['H', 'Hall’s theorem', 'the exact criterion for an injective matching of a finite carrier']], [['R', 'Some pair, every pair, each-to-some coverage and a matching are four genuinely different lifts of R to wholes.'], ['R', 'Every-pair gives coverage only for inhabited wholes; two-sided coverage does not give a matching; none follows from another without stated non-emptiness or counting premises.'], ['H', 'A matching exists exactly when no set of rooms of A has fewer partners than members.']], 'Which lift “attached to” means is a supplied reading. The record alone says nothing about a particular pair of rooms.', 'It stops “zone A connects to zone B” from being used as if it said which rooms connect to which.')}`,
  deeper: src(['§4.1 Four lifts']) });

S({ id: 'middle', act: 'rl', title: 'Composing through a middle whole', kicker: '§4.2',
  html: `<p>A is attached to M; M is attached to C. Is A attached to C <i>through M</i>?</p>
  ${P('mi1', 'Both whole-level facts hold: some room of A is attached to some room of M; some room of M is attached to some room of C. Does A reach C through M?', [
    { t: 'Yes: attached, then attached.', why: 'That composes whole-level facts without carrying the witness. The A side may land on one room of M and the C side leave from another.' },
    { t: 'Only if the middle witnesses meet: some room of M serves both.', ok: 1, why: 'This is the middle exchange of Book I §10.1 read at wholes.' }])}
  <div class="hide" data-after="mi1">${W('middle')}</div>
  ${claim('p', 'Coverage composes through the same region, and matchings compose through a middle region. A matching followed by a coverage is a coverage, not necessarily a matching. A composite can match when neither factor does, because the middle region is larger. Converse is not symmetry (§4.2).')}
  ${claim('p', 'A coarse route is a real route when every region on it is internally connected. This has the form of Book I’s zoom theorem for overlapping regions rather than a map of nodes, and is proved separately, not derived from it.')}`,
  deeper: src(['§4.2 Composition through a middle whole', 'Book I §10.1 Composites through a middle: a value is not a witness']) });

S({ id: 'occurrences', act: 'rl', title: 'One connection or two? Occurrences and reversal', kicker: '§5',
  html: `<p>Two records report the same connection. Is it one connection or two, and which questions can tell?</p>
  ${P('oc1', 'One occurrence leaks at p1 and lands on p2. A second occurrence does nothing. Is there a portion that is both leaked at and landed on?', [
    { t: 'No: no portion has both done to it.', ok: 1, why: 'One occurrence does both (somewhere), but not at the same portion.' },
    { t: 'Yes: the occurrence does both.', why: 'The occurrence doing both is a different relation from a portion having both done to it.' }])}
  <div class="hide" data-after="oc1">${W('occ')}</div>
  ${proof('Parallel occurrences, and what can count them', [['H', 'homomorphism', 'a map of occurrence structures over their endpoints'], ['PE', 'positive existential', 'endpoint relation: ∃o. ends(o, a, b)']], [['PE', 'Two parallel occurrences and one occurrence on the same endpoints are homomorphically equivalent.'], ['H', 'So they answer every positive existential question alike (Book I §11.2) and have the same endpoint relation.'], ['PE', 'The counting sentence “two distinct occurrences with the same endpoints” separates them: it needs inequality.']], 'Multiplicity needs inequality. Finite occurrence structures are determined up to isomorphism by how many occurrences each endpoint pair has; every property of occurrences factors through endpoints exactly when the endpoint map is injective.', 'It is the same move as the empty whole: say which questions can see the difference, and which cannot.')}
  ${claim('p', 'Reversing a supplied orientation is the converse lift of “is upstream of”; on presentation graphs, routes along the swapped connection list are the converse route relation. Converse is a different question, not bidirectionality (§5).')}
  ${claim('p', 'Pairwise projections do not determine a three-way relation, and forgetting argument positions loses orientation.')}`,
  deeper: src(['§5 Occurrences and reversal', 'Book I §11.2 Transport']) });

S({ id: 'round7', act: 'rl', title: 'Round 7', kicker: 'Quiz',
  html: App.round('r7', { title: 'Relations between wholes and occurrences', qs: [
    { kind: 'predict', prompt: 'Zone A has rooms a1, a2, both attached only to room b1 of zone B. Is there a matching of A into B?',
      options: [
        { t: 'Yes: each room of A is attached to something.', why: 'That is coverage. A matching needs distinct partners.' },
        { t: 'No: Hall fails for {a1, a2}, whose only partner is b1.', ok: 1, why: 'Two rooms, one partner between them.' }],
      explain: 'Coverage is weaker than a matching.', revisit: 'Hall’s theorem is the exact criterion (§4.1).' },
    { kind: 'which premise', prompt: 'A is attached to M (some pair) and M to C (some pair). You conclude A reaches C. Which condition did you skip?',
      options: [
        { t: 'That the middle witnesses meet.', ok: 1, why: 'The A side may land on m1 and the C side leave from m2.' },
        { t: 'That the wholes are the same size.', why: 'Size is not the issue.' }],
      explain: 'Composing whole-level facts without the witness invents routes.', revisit: 'The composite holds exactly when the middle witnesses meet (§4.2).' },
    { kind: 'transfer to new ground', prompt: 'One occurrence leaks at the ceiling and lands on the floor. Another does neither. A reader says “the leak and the landing were at the same place.” Which relation did they assume?',
      options: [
        { t: 'One fitting: the same occurrence at the same portion.', ok: 1, why: 'What the record gives is one occurrence doing both, at different portions: “one occurrence”, not “one witness” or “one fitting”.' },
        { t: 'One occurrence: it did both somewhere.', why: 'That relation does hold, but it does not say the portion is shared.' }],
      explain: 'The three relations are different, and a fitting implies the other two but not the reverse.', revisit: 'One occurrence, one witness, one fitting (§5).' },
    { kind: 'transfer to new ground', prompt: 'A report says A is upstream of B. A second says the connection “runs the other way”. Are they in conflict?',
      options: [
        { t: 'Yes: upstream is symmetric.', why: 'Reversing orientation is the converse lift. Converse is not symmetry.' },
        { t: 'Only if orientation is supplied for both; converse is a different question from bidirectionality.', ok: 1, why: 'A converse answer follows from supplied orientation, not from the connection alone.' }],
      explain: 'Orientation is supplied structure.', revisit: 'Converse is not bidirectionality (§5).' }] }) });

/* =============== REDESCRIPTION =============== */
S({ id: 'survive', act: 'rd', title: 'What survives any redrawing', kicker: '§6.1',
  html: `<p>An inspection rarely ends with the organization it began with: a furnace first seen as one unit is opened and found to have a blower, a heat exchanger and controls. <b>Which old answers survive?</b></p>
  ${P('su2', 'You throw away the organization and draw a completely different one. A question asks whether the furnace is leaking. Does the answer change?', [
    { t: 'Possibly: the furnace may be somewhere else.', why: 'Where it is placed belongs to the organization, but “is it leaking” is an attribute of a bearer.' },
    { t: 'No: attribute questions belong to bearers, and reports never read the organization.', ok: 1, why: 'That is the exact content of §6.1: it is not a property of the change but of the facts.' }])}
  ${proof('Facts that belong to bearers are organization-proof', [['A', 'attributes, existence, reference, co-reference', 'facts about bearers and descriptions'], ['R', 'reports', 'constrain attribute values and denotation, never the organization'], ['S', 'structural atoms', 'the only formulas that read the organization']], [['A', 'Attribute values, existence, reference and co-reference are facts about bearers and descriptions.'], ['R', 'Reports constrain attribute values and denotation. They do not read the organization.'], ['S', 'Only the structural atoms read the organization; an input none of whose constraints, laws and question contains one reads it nowhere.']], 'An input whose constraints, laws and question do not read the organization has the same admissible family and the same answer under <i>every</i> organization put in place of its own.', 'It holds for a refinement, a coarsening and a replacement alike: the safe default when an organization is redrawn.')}
  <div class="hide" data-after="su2"><p>Which kinds of question are protected, and which need a premise?</p>${W('redesc')}</div>`,
  deeper: src(['§6.1 What survives any reorganization', '§6.2 Constituency correspondence']) });

S({ id: 'constituency', act: 'rd', title: 'Constituency correspondence: what can survive, and under what premise', kicker: '§6.2',
  html: `<p>The facts that <i>do</i> read the organization need a <b>correspondence</b>. A <b>constituency correspondence</b> along a blob map <i>g</i> on a set of bearers <i>bs</i>: every bearer of <i>bs</i> is a constituent of <i>g</i>(X) in the new organization exactly when it was a constituent of X in the old. New blobs, new atomic parts, new bearers and new edges are all allowed.</p>
  ${P('co1', 'Refine the furnace’s place: add a blower, a heat exchanger and controls as atomic parts; the furnace stays at one of them. Does “the furnace is in the utility room” keep its answer?', [
    { t: 'Not guaranteed: we changed the organization.', why: 'The theorem applies: constituency corresponds on the furnace.' },
    { t: 'Yes: constituency corresponds on the furnace.', ok: 1, why: 'Every question about the furnace that reads the organization only through constituency keeps its answer.' }])}
  ${proof('Constituency theorem', [['C', 'correspondence', 'along g on bs, constituent iff constituent'], ['D', 'denotation', 'every denoting description denotes a bearer of bs'], ['K', 'constituency only', 'the formula’s only structural atoms are constituency atoms'], ['L', 'laws', 'do not read the organization']], [['K', 'Take a constituency atom: bearer b a constituent of blob X.'], ['C', 'For b in bs, b is a constituent of g(X) in the new organization exactly when it was a constituent of X in the old.'], ['D', 'In every interpretation where each denoting description denotes a bearer of bs, every atom’s truth value is preserved once its blobs are renamed by g.'], ['L', 'The constraints and question therefore have the same truth values, so the admissible family and every answer are unchanged.']], 'An input whose candidates lie in bs, whose laws do not read the organization, and whose constraints and question read it only through constituency, keeps every answer.', 'It lets you tell a client the finer survey changed nothing they asked, with the premise written down.')}
  <div class="hide" data-after="co1">${W('redesc')}</div>
  ${claim('p', 'The relation has no direction and is relative to <i>bs</i>. A directional notion of refinement (detail added beneath old places, never removed) would need further premises, and is not defined here.')}
  ${claim('p', 'Membership can change: refine the place instead by an orthogonal decomposition (heat path ∣ controls) and the furnace is still a constituent but no longer an element of its meaning. Reachability can change too, since new edges are allowed.')}
  ${claim('p', 'Replacement is not refinement: replace the furnace, and along any blob map this is no constituency correspondence for the old furnace. It can still correspond on the <i>other</i> bearers: replacing a stud keeps the wall, sheathing and drywall where they were.')}`,
  deeper: src(['§6.2 Constituency correspondence']) });

S({ id: 'follows', act: 'rd', title: 'Which reports follow which description', kicker: '§6.3',
  html: `<p>A report is attached to a <i>description</i> and constrains whichever bearer it denotes. After a replacement, does the old report still apply?</p>${W('follows')}
  <p>Now suppose evidence says two descriptions denote one furnace, while strict reports through them conflict.</p>
  ${P('fo1', 'd₁ is reported leaking; d₂ is reported dry; both are strict. You then learn d₁ and d₂ name the same furnace. What does the family look like?', [
    { t: 'The furnace leaks and is dry: one report wins.', why: 'No situation can have a furnace both leaking and dry. Nothing “wins”.' },
    { t: 'No admissible situation.', ok: 1, why: 'Identity evidence merges the two descriptions; conflicting strict reports through them leave nothing. Distinctness evidence splits them and the same reports are consistent.' }])}
  <div class="hide" data-after="fo1">${W('identity')}<p class="small muted">Switch between identity and distinctness evidence by ticking and unticking the premises.</p></div>
  ${claim('p', 'A description fixed by its place denotes the old furnace before and the new one after, and its reports follow it. A description anchored to the old bearer keeps its reports there. Re-anchoring keeps exactly the constraints the reports imposed (§6.3).')}
  ${claim('p', 'Attribute values are never transported; they belong to bearers. Whether two descriptions denote one bearer is decided by evidence, not by the organization.')}`,
  deeper: src(['§6.3 Which attributions follow which description', 'Book I §3.1 Descriptions, bearers and interpretations']) });

S({ id: 'maps', act: 'rd', title: 'Along maps and along correspondences', kicker: '§6.4',
  html: `<p>A finer survey replaces a coarser one. Two ways to relate them: a <b>map</b> (several fine elements become one coarse element), or a <b>correspondence</b> (a fine element takes part in coarse elements; overlaps and seams allowed).</p>
  ${P('ma1', 'Two fine rooms both take part in the same coarse zone. Does that make them the same room?', [
    { t: 'Yes: same zone, same room.', why: '“Co-participation” is the relation, and it is in general the kernel of no map.' },
    { t: 'No: they co-participate; they are not identified.', ok: 1, why: 'That is why exactness of transported composites needs the exchange condition with co-participation as the middle identification, not middle exchange proper.' }])}
  <div class="hide" data-after="ma1">${W('transport')}</div>
  ${claim('p', 'Maps are Book I’s quotients: image and composition commute exactly under middle exchange, the back condition suffices, and closure needs only the weaker exchange. A coarse quotient can join two different intermediate witnesses.')}
  ${claim('p', 'Existential and universal transport form an adjunction. A correspondence back condition suffices when the correspondence covers; on the graph of a map it is exactly Book I’s back condition.')}
  ${claim('p', 'Transport of identity is overlap: a shared seam relates two coarse regions with no fine relation crossing between them.')}`,
  deeper: src(['§6.4 Along maps and correspondences', 'Book I §10.1']) });

S({ id: 'coarsen', act: 'rd', title: 'Coarsening and splitting presentations', kicker: '§6.5',
  html: `<p>On Book I’s partial presentations, a <b>coarsening</b> re-owns leaves along a map of referents. A <b>split</b> is its reverse: a whole becomes declared parts. Which route answers survive?</p>
  ${proof('The five premises of coarsening, and the one that cannot be dropped', [['1', 'holders to holders', 'a holder maps to a coarse point only if it is a fine point mapped to itself'], ['2', 'containment', 'an old referent contains a fine holder iff it contains its image'], ['3', 'settled stays settled', ''], ['4', 'licensing', 'fine-licensed connections are coarse-licensed'], ['5', 'known stays known', 'old known connections were known']], [['1', 'Each premise is checked by one executable test.'], ['4', 'Under all five, coarsening is sound and preserves every old-grain route question, existence, and whether a referent has two leaves.'], ['4', 'The coarsening’s licensing premise cannot be dropped.']], 'A coarsening certified by the five premises keeps every old-grain route answer.', 'It is the justification for telling a client “the coarser report would have given you the same route answers” and the list of what that depends on.')}
  ${P('cs1', 'You split a whole into two <i>closed</i> parts with part-level scope. The old coarse question asks whether x reaches y in two steps through the whole. Does the fine family agree?', [
    { t: 'Yes: it is just a finer drawing.', why: 'The split is a sound coarsening in other respects, but part-level boundary information is <b>new supply</b>, not a redescription.' },
    { t: 'Not without the section’s licensing premise.', ok: 1, why: 'The coarse family has a route through one leaf of the whole that no fine completion has.' }])}
  <div class="hide" data-after="cs1">${W('section')}</div>
  ${claim('p', 'A <b>section</b> chooses a fine holder for each coarse holder and adds fresh isolated leaves; its key premise (every coarse-licensed connection is fine-licensed between the chosen holders) lifts every coarse completion and equalizes old-grain route fields. Splitting a whole into declared parts and exposing optional parts are certified instances. A section is sufficient, not necessary.')}
  ${claim('m', 'The widget is my own small instance of the phenomenon the book states in prose; the book’s example is not reproduced node for node.')}`,
  deeper: src(['§6.5 Redescription of presentations']) });

S({ id: 'atomic', act: 'rd', title: 'Atomicity is an invisible correlation', kicker: '§6.5',
  html: `<p>Conservativity of a redescription can be asked <i>one question at a time</i> or <i>jointly</i>. They are not the same.</p>
  ${P('at1', 'Forgetting that a referent is atomic changes the field of no single route question. Does it follow that every coarse completion has a fine counterpart with the same route profile?', [
    { t: 'Yes: the same fields mean the same family.', why: 'Question-by-question conservativity does not give joint conservativity.' },
    { t: 'No. The book’s owned-middle example has a coarse completion with no fine counterpart.', ok: 1, why: 'Points 1 and 3, and a referent 2 that is a point at the fine grain and an open holder at the coarse: a coarse completion enters one leaf of 2 from 1 and leaves another leaf to 3; the single leaf of 2 would compose the two one-step routes into a two-step route from 1 to 3.' }])}
  ${proof('Joint versus question-by-question conservativity', [['J', 'joint', 'coarse family and the coarsened fine family have the same image under the route view'], ['Q', 'question by question', 'each old-grain question has the same field'], ['X', 'extremes', 'for sound, resolved presentations the two tops and the two bottoms have the same profile']], [['J', 'Joint conservativity is exactly the lifting condition: every coarse completion has a fine one with the same old-grain distance profile (Book I §13.3).'], ['X', 'Question-by-question conservativity is decided at the extremes, and an executable test checks it.'], ['Q', 'The second does not give the first.']], 'Atomicity is a correlation between route questions that no single route question sees.', 'It is a concrete warning that matching fields question by question is weaker than matching families.')}
  ${claim('p', 'A new-grain question is not determined by the coarse description. Placement is not existence. A genuine split adds a fact about how many leaves a part has, which one isolated leaf flips without changing any route answer. Exposure of optional names is identity-preserving and is not subdivision (§6.5).')}`,
  deeper: src(['§6.5 Joint and question-by-question conservativity; What redescription does not do', 'Book I §13.3 Identity of completions']) });

S({ id: 'round8', act: 'rd', title: 'Round 8', kicker: 'Quiz',
  html: App.round('r8', { title: 'What survives redescription', qs: [
    { kind: 'predict', prompt: 'You replace one stud in a wall. Which old facts still correspond for constituency?',
      options: [
        { t: 'All of them, including the stud.', why: 'The old stud is outside the correspondence: it is a different bearer.' },
        { t: 'The wall, sheathing and drywall; not the old stud.', ok: 1, why: 'Replacement is not refinement, but the correspondence is relative to a set of bearers: here, the others.' }],
      explain: 'A constituency correspondence is relative to bs.', revisit: 'Replacement is not refinement; correspondence is relative to a set of bearers (§6.2).' },
    { kind: 'which premise', prompt: 'You refine the furnace’s place by an orthogonal split (heat path ∣ controls). Which relation is no longer guaranteed?',
      options: [
        { t: 'Constituency of the furnace.', why: 'The furnace is still a constituent of its place.' },
        { t: 'Membership: the meaning is now pairs.', ok: 1, why: 'Membership and component atoms are not preserved by a constituency correspondence, and neither is reachability.' }],
      explain: 'The theorem is stated for constituency atoms only.', revisit: 'Membership and component questions are outside the constituency theorem (§6.2).' },
    { kind: 'transfer to new ground', prompt: 'A report: “the unit in the basement is leaking.” The basement unit is replaced. Does the report constrain the new unit?',
      options: [
        { t: 'Yes if the description is fixed by its place.', ok: 1, why: 'The place description denotes the new unit after the replacement, and its reports follow it.' },
        { t: 'No: the leak was the old unit’s.', why: 'That is the description anchored to the old bearer. Which reading applies is a fact about the description.' }],
      explain: 'Reports follow descriptions. Leaking is not transported as an attribute.', revisit: 'Reports follow descriptions (§6.3).' },
    { kind: 'transfer to a real case', transfer: 'CP03-C5-018', lead: 'A second-draw case. Ask which of the manual’s stated conditions can be compared from the stipulated numbers, which fact is Unknown, and what separates height from other causes.' }] }) });

/* =============== ASSEMBLY AND THE LANDING CASE =============== */
S({ id: 'assembly', act: 'as', title: 'Assembling surveys', kicker: '§7',
  html: `<p>Two organizations are surveyed separately and glued at shared parts. When are inside answers determined at the interface, and what must be known about the outside?</p>
  ${P('as1', 'Two surveys are each consistent, and every pair of neighbouring checks agrees. Is the glued whole consistent?', [
    { t: 'Yes: all the local checks pass.', why: 'Cycles of pairwise checks do not give a global assembly; try the ring below.' },
    { t: 'Only on a tree (or a join tree), not in general.', ok: 1, why: 'On a tree, consistency of every tree edge suffices, and running intersection cannot be dropped.' }])}
  <div class="hide" data-after="as1">${W('ring')}<p class="small muted">The ring shows the Book I phenomenon (§5.4, §10.4) that Chapter 7 reads at organizations.</p></div>
  <table class="tbl"><tr><th>the situation</th><th>what the book proves</th></tr>
  <tr><td>Through an open holder (a supply run, a ceiling grid)</td><td>the gluing theorem applies with the holder’s portions as interface leaves: every inside question depends on the outside only through the interface portions and their owners; a known inside connection forces presence across the cut; a route between two inside portions also depends on the outside’s excursions among interface portions</td></tr>
  <tr><td>Overlapping zones</td><td>two outside records naming overlapping zones give a compatibility that is not difunctional; the shared-witness route is certified for every outside evidence; the records together determine a portion each alone leaves open; no single-valued interface serves both. <b>Limit:</b> for an open interior there is no certified route</td></tr>
  <tr><td>Order of redescribing and assembling</td><td>when the coarse compatibility contains the image of the fine one, redescribing first gives a family at least as large as assembling first, the same family exactly when the interface back condition holds; a nonempty difference can lose a determined answer that assembling first keeps</td></tr>
  <tr><td>Cycles and trees</td><td>cycles of pairwise checks do not give a global assembly; on a tree, and for relations in a join tree, consistency of every tree edge does; running intersection cannot be dropped</td></tr></table>`,
  deeper: src(['§7 Assembly of organizations', 'Book I §5.4 Tree-structured families and the separator theorem', 'Book I §10.3 Interfaces and amalgamation', 'Book I §10.4 Listed assembly routes and join trees', 'Book I §13.5 Gluing presentations']) });

S({ id: 'landing-setup', act: 'as', title: 'The landing case: setting it up', kicker: '§8.1',
  html: `<p>Chapter 8 uses everything so far in one inference. Portions: two named portions <b>p₁</b>, <b>p₂</b> of a region R; a named portion <b>q</b> of a second, outside organization; and unboundedly many anonymous portions of R’s open interior.</p>
  <p>Two perspectives classify the same portions. An <b>air-supply</b> perspective says which lie in the air-supply whole S. A <b>class</b> perspective gives each a class: body, liner or exterior; a typed relation links them (a liner is not in S; an exterior one is). One occurrence runs from q and <b>lands</b> on a portion that is not determined. The outside records a readout and an air-supply bit; assembly is compatible, not a product.</p>
  ${P('lan0', 'Six premises are accepted. <i>None</i> of them mentions where the occurrence lands. Can they still determine it?', [
    { t: 'No: a conclusion about the landing needs a premise about the landing.', why: 'The premises read the <i>classification at the landing</i>, so they constrain it indirectly. That is the whole point of the case.' },
    { t: 'Yes: each premise cuts the candidates, and together they leave one.', ok: 1, why: 'The next two slides show which premise cuts which candidate, and what each deletion reopens.' }])}
  <table class="tbl"><tr><th>premise</th><th>says</th></tr>
  <tr><td>licensing</td><td>the occurrence does not land on q</td></tr>
  <tr><td>compatibility</td><td>two conjuncts: the outside’s readout is the landing, and its air-supply bit is the air-supply classification at the landing</td></tr>
  <tr><td>outside evidence</td><td>the outside’s air-supply bit is set</td></tr>
  <tr><td>perspective</td><td>p₁ is not in S</td></tr>
  <tr><td>interior</td><td>every anonymous portion is a liner</td></tr>
  <tr><td>typed relation</td><td>the classifications obey the typed relation</td></tr></table>
  ${claim('p', 'The three classification premises (perspective, interior, typed relation) are classification laws in the sense of §3.6. The landing is determined over the law family, and each single deletion reopens it.')}`,
  deeper: src(['§8.1 The landing case', '§3.6 Classification laws', '§7 Assembly of organizations']) });

S({ id: 'landing-lab', act: 'as', title: 'Delete a premise, watch the landing reopen', kicker: '§8.1',
  html: `<p>Your turn: untick premises one at a time. Each deletion should reopen the landing with an explicit witness. Tag a premise as a convention or hypothetical to see the scope report move.</p>${W('landing')}
  ${proof('Why the landing is p₂', [['lic', 'licensing', 'the occurrence does not land on q'], ['cmp', 'compatibility', 'readout = landing; outside bit = the classification at the landing'], ['out', 'outside evidence', 'the outside’s bit is set'], ['per', 'perspective', 'p₁ is not in S'], ['int', 'interior', 'every anonymous portion is a liner'], ['typ', 'typed relation', 'a liner is not in S']], [['out', 'The outside’s air-supply bit is set.'], ['cmp', 'By compatibility the landing is in S.'], ['per', 'It is not p₁, which is not in S.'], ['lic', 'It is not q.'], ['int', 'Every anonymous portion is a liner, and by the typed relation a liner is not in S, so it is not an anonymous portion either.']], 'The landing is p₂.', 'Remove any one premise and it reopens with a stated witness: the support structure of Book I §9.4, here with a unique support of all six.')}
  ${claim('m', 'The widget uses a finite stand-in (two anonymous portions) for “unboundedly many”. I checked it against the stated results in 139 assertions; I did not prove the unbounded case.')}`,
  deeper: src(['§8.1 The landing case', 'Book I §9.4 Supports', 'Book I §9.5 Added supply']) });

S({ id: 'landing-variants', act: 'as', title: 'Variants, and what the case proves it is not', kicker: '§8.1',
  html: `<p>The book proves four things about the case beyond the six-premise derivation. Try the first in the lab.</p>
  ${P('lv1', 'Replace “interior” and “typed relation” with a second non-membership: “p₂ is not in S”. Where does the occurrence land?', [
    { t: 'On p₂: nothing changed.', why: 'p₂ is now excluded.' },
    { t: 'On an <b>unnamed</b> portion, and the question stays open.', ok: 1, why: 'Both named candidates are out, so the landing is some anonymous portion and the premises say nothing about which.' }])}
  <div class="hide" data-after="lv1">${W('landing')}<p class="small muted">Use the variant button.</p></div>
  <table class="tbl"><tr><th>variant or limit</th><th>what the book proves</th></tr>
  <tr><td>unnamed landing</td><td>replacing the interior and typed-relation premises by “p₂ ∉ S” makes the occurrence land on an unnamed portion, which stays open</td></tr>
  <tr><td>idle conjunct</td><td>one conjunct of the compatibility is idle</td></tr>
  <tr><td>class perspective eliminable</td><td>the class perspective is eliminable by one implication</td></tr>
  <tr><td>coarse grouping fabricates a co-witness</td><td>under coarse evidence a coarse portion contains both a leaking portion and the landing, while the fine co-witness (one portion that both leaks and is the landing) stays open</td></tr>
  <tr><td>order of redescribing and assembling</td><td>in a small instance, redescribing before assembling loses a determined answer (“R does not leak”) that assembling first keeps, because the interface back condition fails</td></tr></table>
  ${claim('p', 'The landing is fixed because the assembly premises read the classification at the landing, not because a law supplies a connection (§8.1, Scope and limits).')}`,
  deeper: src(['§8.1 The landing case', '§7 Order of redescribing and assembling', 'Scope and limits (last bullets)']) });

S({ id: 'two', act: 'as', title: 'Two perspectives genuinely needed', kicker: '§8.2',
  html: `<p>A second family makes <b>both</b> perspectives needed. Portions: three named p₁, p₂, p₃ of a region, q outside, and the anonymous portions of its open interior. Perspective A is an air-supply perspective, perspective B a body-class perspective; each has its own outside record. Eight premises: licensing; for A, p₃ ∉ S, the law that the open interior is outside S, its record and the record’s assembly; for B, p₁ not of body class, its record and its assembly.</p>
  ${P('tw1', 'Delete all of perspective B and add <i>any</i> fact about perspective A’s classification and record that the family entails and that does not mention the landing. Is the landing determined?', [
    { t: 'Yes: A already supplies enough.', why: 'The book shows the landing stays open: B is indispensable for the grammar of facts about A alone.' },
    { t: 'No: it stays open.', ok: 1, why: 'This is Book I’s profile criterion for replacing deleted information (§9.6): for the grammar of all facts about one perspective’s view, the other is indispensable iff some situation shares that view with a member of the family and lands elsewhere. Such witnesses exist for both perspectives.' }])}
  ${claim('p', 'Presented as a single cell organization (§3.2), the joint organization records what neither perspective does: one fact about bearers in <i>both</i> classes at once (every bearer in S and of body class is p₂ or q) is entailed, does not mention the landing, and with the two records determines the landing.')}
  ${claim('p', '“Two perspectives are needed” is exact relative to the grammar of facts about one perspective: neither perspective’s supplied facts can be replaced by facts about the other alone, while a strictly weaker fact about their combination replaces both. The grammar’s boundary is sharp: one fact about the landing itself replaces perspective B.')}
  ${claim('o', 'The criterion is exact for the grammar of all facts about a view and for finite grammars closed under conjunction; other grammars are outside it (Scope and limits).')}`,
  deeper: src(['§8.2 Two perspectives genuinely needed', 'Book I §9.6 Replacing deleted information', '§3.2 Cell organizations carry overlap']) });

S({ id: 'rival', act: 'as', title: 'The presentation rival', kicker: '§8.3',
  html: `<p>A presentation with alternatives can answer the landing question too. How do the two compare?</p>
  ${P('ri1', 'The typed-relation law is deleted. The presentation-with-alternatives route <i>refuses</i>, while the completion semantics is open. Are those the same?', [
    { t: 'Yes: both mean “we do not know”.', why: 'A refusal is a fact about the procedure; an open answer is a verdict about a family.' },
    { t: 'No: refusal is not openness.', ok: 1, why: 'The alternatives route needs the perspective facts translated by a supplied law into connection exclusions, plus the premise that the region is a closed whole. Without the law it cannot run, while the completion semantics still has a family and an open answer.' }])}
  <div class="hide" data-after="ri1"><p>One more thing the two semantics can disagree on:</p>${W('atmostone')}</div>
  ${claim('p', 'The translation supplies the derived exclusions; no premise-by-premise translation reproduces the fields, since each exclusion is the image of a whole derivation.')}
  ${claim('p', 'Two limits are exact: presentations have no attribute vocabulary; and completion families are closed under adding a licensed connection, so “exactly one connection” is not expressible: adding a connection is a homomorphism (Book I §11.2), which carries every positive existential sentence and every route answer, but not “at most one connection leaves each leaf”.')}
  ${claim('p', 'Read in one signature, certain positive existential answers agree between the two families; possible answers need not, and the at-most-one sentence separates them.')}`,
  deeper: src(['§8.3 The presentation rival', 'Book I §11.2 Transport: what survives a map']) });

S({ id: 'round9', act: 'as', title: 'Round 9', kicker: 'Quiz',
  html: App.round('r9', { title: 'The landing case', qs: [
    { kind: 'predict', prompt: 'You delete the “outside evidence” premise (the outside’s air-supply bit is set). What happens to the landing?',
      options: [
        { t: 'It is still p₂: the other five suffice.', why: 'The derivation begins from this premise: without it nothing puts the landing in S.' },
        { t: 'It reopens, with an explicit witness.', ok: 1, why: 'All six premises form the only support; every single deletion reopens the landing.' }],
      explain: 'This is the unique-support fact of the case.', revisit: 'Deleting any one of the six reopens the landing (§8.1).' },
    { kind: 'which premise', prompt: 'Which premise rules out <i>p₁</i> as the landing, and which rules out <i>q</i>?',
      options: [
        { t: 'Perspective rules out p₁; licensing rules out q.', ok: 1, why: 'p₁ is not in S, and the landing is in S; the occurrence does not land on q.' },
        { t: 'Interior rules out p₁; typed relation rules out q.', why: 'Those two rule out the anonymous portions.' }],
      explain: 'Each candidate falls to a different premise.', revisit: 'Each premise cuts a different candidate (§8.1).' },
    { kind: 'transfer to new ground', prompt: 'A second survey of a different building uses two perspectives A and B, and its record about B fixes the landing. A colleague proposes deleting B and “adding a fact about A’s classification that the family entails”. What should you expect?',
      options: [
        { t: 'The landing stays open: B is indispensable for facts about A alone.', ok: 1, why: 'That is the profile criterion, with witnesses for each perspective in the book’s family.' },
        { t: 'It becomes determined: facts about A carry over.', why: 'Not for the grammar of facts about one perspective. A fact about the landing itself or about the combination would.' }],
      explain: 'The criterion is exact relative to the grammar.', revisit: 'Two perspectives are needed relative to the grammar of facts about one perspective (§8.2).' },
    { kind: 'transfer to new ground', prompt: 'A report generated by the presentation route refuses on a case where the completion semantics gives an open answer. A reader writes “both say open.” What is wrong?',
      options: [
        { t: 'A refusal is not an answer: it says nothing about the family.', ok: 1, why: 'Refusal is not openness (§8.3).' },
        { t: 'Nothing: open and refused mean the same.', why: 'They differ: one is a verdict about a family, the other a fact about a procedure.' }],
      explain: 'The same refusal/answer split as Book I §2.3.', revisit: 'Refusal is not openness (§8.3, Book I §2.3).' }] }) });

/* =============== INQUIRY OVER ORGANIZATIONS =============== */
S({ id: 'settings', act: 'iq', title: 'Three settings of incomplete organization', kicker: '§9.1',
  html: `<p>Organization can be incomplete in more than one way. The book does not force them into one representation.</p>
  <table class="tbl"><tr><th>setting</th><th>what is fixed</th><th>what may vary</th></tr>
  <tr><td>one interpreted organization (the <b>core</b>)</td><td>one organization; closed candidate lists</td><td>reference (or none), existence, attribute values, report accuracy under policy</td></tr>
  <tr><td>declared alternatives</td><td>a listed family of organizations, or a finite universe of slots with known, possible and excluded edges (a <b>route stand-in</b>)</td><td>which organization; which slots and edges are present</td></tr>
  <tr><td>an open partial presentation (Book I §13)</td><td>only what is declared</td><td>any number of undeclared leaves and connections compatible with the declarations</td></tr></table>
  ${P('se1', 'Can you read the answer from one setting as an answer in another?', [
    { t: 'Yes: they all describe the same house.', why: 'Each is exact on its own terms, and they connect only where a proved bridge exists.' },
    { t: 'Only through a proved bridge. No cross-setting semantics is claimed.', ok: 1, why: 'The public entry has one question type per setting and replies in that setting.' }])}
  ${claim('p', 'A route stand-in with an unknown interior and a consistent declared lower graph can be summarized for reuse: two length thresholds per pair of endpoints, recorded up to a horizon, decide exactly whether yes and whether no is possible for “a route within ℓ” for every ℓ up to that horizon.')}
  ${claim('o', 'Reading beyond the horizon is outside the theorem (§9.1).')}`,
  deeper: src(['§9.1 Three settings of incomplete organization', 'Book I Chapter 10 Reuse and assembly']) });

S({ id: 'answers', act: 'iq', title: 'Answers, acceptance and what an observation can do', kicker: '§9.2',
  html: `<p>Over the core, a polar question’s verdict is Book I’s verdict at the organization’s supplier. Three things worth settling about it.</p>
  <h3>1. Certain answers forget something</h3>
  <p>Determined <i>a</i> corresponds to the certain answer {a}; <i>no admissible situation</i> to the certain answer “everything”; underdetermined to the empty certain answer. The certain answer forgets which answers occur.</p>
  <h3>2. A question can be missing formal supply</h3>
  ${P('an1', 'A question says “there is a leak here”, applied to a stain. Nothing in the record defines a wetness law. What does the procedure do?', [
    { t: 'Answer from the word “leak”.', why: 'Nothing discovers from the word <i>leak</i> that a wetness law is needed.' },
    { t: 'Refuse: the need list is exactly that law, and supplying a law of the right arity, with any body, removes the need.', ok: 1, why: 'The list of needs is empty exactly when the scope check passes; a nonempty list is a refusal, out of scope on a well-formed input.' }])}
  <h3>3. Observations split, reduce, resolve or cover</h3>
  <div class="hide" data-after="an1">${W('observations')}</div>
  ${claim('p', 'A schema <b>splits</b> a question when some feasible outcome excludes a possible answer, <b>reduces</b> it when every feasible outcome does, <b>resolves</b> it when every outcome leaves at most one answer, and <b>covers</b> it when every possible answer survives under some outcome. An underdetermined question need not be discriminable by the observations supplied; a determined answer admits no splitting schema.')}
  ${claim('p', 'For a description that may denote nothing or one bearer, with one report, the three policies give testimony-question answers {yes, no, inapplicable}, {yes, inapplicable} and the determined answer <i>yes</i>. A qualification inside a question is a parameter, not a filter.')}
  ${claim('p', '<code>Cascade.inquire</code> reports which observations would split, reduce or resolve a question. It is a separate entry because its result is not an answer.')}
  ${claim('p', 'Not every question is a partition of situations. Mention-some questions (the <code>which κ p</code> questions) are not: their exact answer is, for each declared description, the verdict of “is this description an answer?”.')}`,
  deeper: src(['§9.2 Answers over one organization', 'Book I §4.1–4.2 Restriction and revision', 'Book I §6.3 Observations that resolve, and observations that restate']) });

S({ id: 'closure', act: 'iq', title: 'The relevance closure: set aside, but not forgotten', kicker: '§9.3',
  html: `<p>A question usually reads a small part of a large input. The <b>relevance closure</b> makes that exact. But what is set aside must still be shown consistent.</p>
  ${P('rc1', 'A remote description’s two records contradict each other, but they have nothing to do with the question. The closure drops them as irrelevant and answers “yes”. Is that safe?', [
    { t: 'Yes: they are unrelated.', why: 'A self-contradictory record about a remote description makes the whole input empty. Dropping the remainder would turn <i>no admissible situation</i> into a confident answer.' },
    { t: 'No: a separated system has a solution with answer k iff its answer block has one <b>and its remainder is satisfiable</b>.', ok: 1, why: 'The remainder must still be shown consistent.' }])}
  <div class="hide" data-after="rc1">${W('relevance')}<p class="small muted">Untick one of the “remote” records and watch the verdict.</p></div>
  ${claim('p', 'The ground problem has three kinds of variable: each description’s reference, each candidate bearer’s existence, each attribute bit. Two descriptions are coupled when a ground constraint mentions variables of both. Some couplings are only <b>apparent</b>: the existence bit of a shared candidate occurs in one implication per description, and making every such bearer exist satisfies them all.')}
  ${claim('p', 'A <b>polarity certificate</b> fixes some bits and is accepted only if every occurrence of a fixed bit has the polarity of its value. Then the constraints with the bits substituted have the same solutions on every other variable, with the same answer.')}
  ${claim('p', 'On every input with an acyclic organization, every verdict the closure returns is the semantic answer.')}
  ${claim('o', 'No complexity bound is claimed (§9.3).')}`,
  deeper: src(['§9.3 The reference evaluator and the relevance closure', 'Book I §15.2 Evaluation over a certified supplier']) });

S({ id: 'entry', act: 'iq', title: 'What a reply rests on, what it speaks of, and what it does not count', kicker: '§9.4 – §9.6',
  html: `<p>The public entry composes the settings of this chapter with Book I’s. Each branch is the generic entry of its setting; each correctness statement is a corollary of the generic soundness theorem.</p>
  <table class="tbl"><tr><th>setting</th><th>the answer is correct when it is</th></tr>
  <tr><td>polar question about one interpreted organization</td><td>the semantic verdict</td></tr>
  <tr><td><code>which</code> question</td><td>for every declared description, the exact verdict of “is it an answer?”</td></tr>
  <tr><td>request with supplied link meanings</td><td>the verdict for every interpretation extending the supplied ones</td></tr>
  <tr><td>route stand-ins, definite or candidate endpoints</td><td>the semantic verdict, with a witness completion per possible answer</td></tr>
  <tr><td>listed alternative organizations</td><td>the verdict over the listed family</td></tr></table>
  ${claim('p', '<code>Cascade.askScoped</code> returns the reply with the scope report of Book I §15.5 for polar, relational and supplied questions: whether the verdict is established by recorded and justified premises alone, rests on conventions or hypotheses, or turns on untagged premises. Candidate lists, the organization and the definitional laws are the model, not premises.')}
  ${claim('p', '<code>Cascade.askCellScoped</code> returns the reply with the listing marker of §3.3: <i>what it speaks of</i>.')}
  ${claim('p', 'The default resource policy keeps the reference fallback; the strict policy removes it. Removing it changes which questions are answered under a fixed budget, never which answers are given. Every validated question of every setting is answered or refused with its covering route’s reason, except the one named gap of Book I’s claims about unnamed leaves. Coverage is not cost.')}
  ${P('en1', 'How many declared descriptions satisfy a formula varies across the family. For a free family with an acyclic organization, the possible counts form an interval. Does coupling keep it an interval?', [
    { t: 'Yes: counts are always intervals.', why: 'Coupling breaks the interval: in the library’s example the interval procedure returns {0, 1, 2} while 1 is not a possible count.' },
    { t: 'No: coupling can break the interval.', ok: 1, why: 'A threshold question (“at least two?”) is a polar question and is answered as one; the count itself is not a setting of the entry (§9.6).' }])}`,
  deeper: src(['§9.4 The public entry', '§9.5 What a reply rests on, and what it speaks of', '§9.6 Counting is a different question', 'Book I §15.5 What a reply rests on']) });

S({ id: 'round10', act: 'iq', title: 'Round 10', kicker: 'Quiz',
  html: App.round('r10', { title: 'Asking organizations', qs: [
    { kind: 'predict', prompt: 'A schema’s only outcome is “the ceiling below is stained”, which is true in every situation. Does it split “where is the leak?”',
      options: [
        { t: 'Yes: it is an observation.', why: 'An outcome that excludes no possible answer does not split the question.' },
        { t: 'No: it is feasible everywhere and excludes nothing.', ok: 1, why: 'Splitting needs some feasible outcome to exclude a possible answer.' }],
      explain: 'Observing is not the same as discriminating.', revisit: 'A schema splits when some feasible outcome excludes a possible answer (§9.2).' },
    { kind: 'which premise', prompt: 'The relevance closure returns a confident “yes” on an input whose remote record is self-contradictory. Which check did it skip?',
      options: [
        { t: 'That the remainder is satisfiable.', ok: 1, why: 'A separated system has a solution with answer k iff its answer block has one and its remainder is satisfiable.' },
        { t: 'That the answer block is satisfiable.', why: 'That was checked; the failure is in what was set aside.' }],
      explain: 'Set aside is not forgotten.', revisit: 'What is set aside must still be shown consistent (§9.3).' },
    { kind: 'transfer to new ground', prompt: 'A reply is marked <b>unlisted</b> for bearer 9, with a determined <i>no</i> to “is 9 in class k?”. A reader says “so 9 is not in k in the house.” What did the reader read as proved?',
      options: [
        { t: 'A negative about the listing, not about the house.', ok: 1, why: 'The marker says the negative is about the listing.' },
        { t: 'Nothing: they are right.', why: 'The classification may put 9 in k; the generator simply did not place it.' }],
      explain: 'The marker travels beside the reply so you can read it.', revisit: 'unlisted means a negative is about the listing (§3.3, §9.5).' },
    { kind: 'transfer to new ground', prompt: 'You are told “between 0 and 2 of the three units leak, so 1 is a possible count.” What should you check?',
      options: [
        { t: 'Whether coupling between the descriptions breaks the interval.', ok: 1, why: 'Possible counts form an interval only for free families; coupling breaks it.' },
        { t: 'Nothing: counts are intervals.', why: 'Not under coupling.' }],
      explain: 'Counting is a different question.', revisit: 'Coupling breaks the interval of possible counts (§9.6).' }] }) });
})();

