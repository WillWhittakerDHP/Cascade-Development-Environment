/* Slides for the Cascade Books I-II lesson */
(function () {
'use strict';
const App = window.App, S = App.slide, P = App.predict, c = App.c, src = App.src, claim = App.claim, chip = App.chip;
const W = k => `<div data-widget="${k}"></div>`;
const WD = (k, d) => `<div data-widget="${k}" ${Object.entries(d).map(([a, b]) => `data-${a}="${b}"`).join(' ')}></div>`;
const after = id => `data-after="${id}"`;
/* proof block: steps each name the premise that licenses them; click a step to light its premise */
function proof(title, prems, steps, concl, enables) {
  return `<div class="proof"><div class="lab" style="font-size:12px;letter-spacing:.08em;text-transform:uppercase;color:var(--muted)">${title}</div>
    <div class="premrow">${prems.map(p => `<span class="premtag" data-p="${p[0]}" title="${App.esc(p[2] || '')}"><b>${p[0]}</b> ${p[1]}</span>`).join('')}</div>
    ${steps.map(s => `<div class="step" data-p="${s[0]}"><span class="lab">licensed by ${s[0]}</span>${s[1]}</div>`).join('')}
    <div class="step" style="background:#e6f1ea"><span class="lab">conclusion earned</span>${concl}</div>
    ${enables ? `<div class="step" style="background:#eef0f8"><span class="lab">what it enables</span>${enables}</div>` : ''}</div>`;
}
App.H = { W, WD, proof };
document.addEventListener('click', e => {
  const st = e.target.closest('.proof .step[data-p], .proof .premtag'); if (!st) return;
  const box = st.closest('.proof'); const p = st.dataset.p; const on = !st.classList.contains('hl');
  box.querySelectorAll('.hl').forEach(x => x.classList.remove('hl'));
  if (on) box.querySelectorAll('[data-p="' + p + '"]').forEach(x => x.classList.add('hl'));
});

/* ---------------- acts ---------------- */
App.act('open', 'Opening'); App.acts[0].short = 'Open';
App.act('rec', 'I · A record is not an answer'); App.acts[1].short = 'I · Record';
App.act('alg', 'I · How the family moves'); App.acts[2].short = 'I · Moves';
App.act('bnd', 'I · Searching, bounds, support'); App.acts[3].short = 'I · Bounds';
App.act('prs', 'I · What a question needs'); App.acts[4].short = 'I · Needs';


/* ================= OPENING ================= */
S({ id: 'welcome', act: 'open', title: 'A record and a question', kicker: 'Books I and II, Version N',
  html: `<p class="lede">An inspector writes: <i>“the supply line is leaking.”</i> Someone asks: <b>is pipe A leaking?</b></p>
  <p>The whole of Book I grows from taking that question seriously. We will work at a whiteboard: you try the obvious answer first, we find exactly where it fails, and the names come after the idea.</p>
  <div class="board" style="border-style:dashed"><p style="margin:.2em 0"><b>✎ Reading this to help Will? Leave notes as you go.</b></p><ol class="small" style="margin:.3em 0 .3em 1.2em"><li>Every slide ends with a <b>“Your notes on this slide”</b> box. Type what you thought, where you got lost, or what looks wrong. Use the flag buttons (<i>Rough or confusing</i>, <i>Looks wrong</i>, <i>Too dense</i>, <i>Too thin</i>, <i>Works well</i>) for quick marks.</li><li>Notes save in this browser as you type, and “Reset this slide” and “Reset the whole lesson” leave them alone. Add your name in the first notes box you see, so Will knows who wrote what.</li><li>If you opened this from the shared link and are signed in with contributor access, your notes are also sent to Will automatically, and a line under each notes box says so. If it says they are saved in this browser only, press <b>Notes</b> at the top right, add your name, press <b>Copy all as Markdown</b>, and paste the result into a message to Will.</li></ol></div>
  ${P('w1', 'Before any machinery: what should a careful reader say about “is pipe A leaking?”', [
    { t: 'Yes. The inspector said the supply line leaks, and A is a pipe in the supply system.', why: 'That slides from “some pipe is the supply line” to “A is the supply line”. The record never says which pipe the description names.' },
    { t: 'It depends on which pipe “the supply line” names, and the record does not say, so the answer is not settled.', ok: 1, why: 'That is the right instinct, and Book I will make it exact: it is not a shrug but a verdict, “underdetermined”, with its possible answers listed.' },
    { t: 'No. The inspector did not mention A.', why: 'Silence is not exclusion. A record that does not mention A has not said A is dry.' },
  ], {})}
  <div class="board hide" data-after="w1"><p><b>How this lesson works.</b></p><ul><li>Every interactive reruns an actual, tested model; nothing you see is a typed outcome.</li><li>The coloured chips tell you where a claim comes from: ${chip('p')} ${chip('e')} ${chip('s')} ${chip('o')} ${chip('m')}. The key is under <b>Key</b> at the top.</li><li>“Go deeper” drawers hold the exact section references and optional formal detail.</li><li>Arrow keys move between slides. Quiz rounds ask you to predict, name the premise doing the work, then transfer to a case you have not seen.</li></ul></div>`,
  deeper: 'Source texts: Cascade Book I (hash <code>d36e3e5c…</code>) and Book II (hash <code>670edf8d…</code>), locked canonical Version N. This lesson is a teaching reading, not a replacement; where it goes beyond a book it says so.' });

S({ id: 'arc', act: 'open', title: 'What you will be able to do at the end', kicker: 'The two-book argument',
  html: `<div class="cols"><div><p>Book I teaches one question to ask of any record:</p><div class="board chalk"><p class="say q">“What do the admissible situations say about this question, and what has to be supplied for that to count as an answer?”</p></div><p>Book II then makes it possible to say something exact about a question that Book I could ask but not answer: <b>where is it?</b> — in a place, in a whole, in a part, along a path.</p></div>
  <div class="board"><b>Book I</b>: families of situations; the answer field; refusal vs answer; the algebra of changing a record; correlation; searching by bounds; what an answer rests on; partial presentations.<br><br><b>Book II</b>: incidence and wholes; hierarchy; perspectives and cells; relations between wholes; redescription; and one capstone case that needs both books.</div></div>
  ${claim('p', 'Book I establishes exact answers about <i>partially known</i> situations. It establishes no quantities, units, probabilities, time or identity theory.')}
  ${claim('o', 'Whether these tools are the right ones for a given house is not something either book settles.')}`,
  deeper: src(['Book I §16.1 common grammar', '§16.3 what is not established', 'Book II Scope and limits']) });

/* ================= ACT I: A RECORD IS NOT AN ANSWER ================= */
S({ id: 'draw', act: 'rec', title: 'Draw what the record admits', kicker: '§1.1',
  html: `<p>The inspector tagged one pipe as “the supply line” and said it leaks. Two pipes, A and B. Before we name anything, <b>draw every situation consistent with that record</b>.</p>${W('pipesDraw')}`,
  deeper: src(['Book I §1.1 What the record leaves open', '§1.2 What a question receives']) });

S({ id: 'field', act: 'rec', title: 'A question is asked of the whole family', kicker: '§1.2 · §2.1',
  html: `<p>The four green pictures are the <b>family of admissible situations</b>. A question gets one answer in each. Gather them: that is the <b>answer field</b>.</p>
  ${P('f1', 'Ask “does the <i>supply line</i> leak?” What does the field look like?', [
    { t: 'Underdetermined: yes in some pictures, no in others.', why: 'In every admitted picture the pipe tagged “supply line” leaks, so every picture answers yes. Mixed answers would need pictures with a dry tagged pipe.' },
    { t: 'Determined: yes.', ok: 1, why: 'Every admissible situation answers yes. Notice what that took: the question is about the <i>description</i>, so which pipe carries it does not matter.' },
  ])}
  <div data-after="f1" class="hide"><p>Now the same record, a different question, and a switch you control. Try “Does pipe A leak?”</p>${WD('pipesLab', { mode: 'full' })}</div>
  ${claim('p', 'A verdict is a fact about the <b>field</b>: empty (no admissible situation), determined (one answer), or underdetermined (several, each witnessed).')}`,
  deeper: src(['§2.1 The answer field', '§2.4 Listed families, and certain answers']) + '<p>Determined means the field is a singleton. Underdetermined lists each possible answer with a witness situation. The empty family is not a vacuous “certainty”: nothing is certified.</p>' });

S({ id: 'switch', act: 'rec', title: 'Same evidence, a different question', kicker: '§1.3',
  html: `<p>Hold the evidence fixed and change the question. The family does not change; the field does.</p>
  ${P('s1', 'The record admits four situations. “Does the supply line leak?” was determined. What about “Is the supply line pipe A?”', [
    { t: 'Determined: the record says leak, which implies a pipe.', why: 'A leak does not say which pipe is tagged.' },
    { t: 'Underdetermined: both tag choices appear in the family.', ok: 1, why: 'Two situations tag A and two tag B. The record fixed what the supply line <i>does</i>, not which pipe it <i>is</i>.' },
    { t: 'Refused: it is not a question the record can answer.', why: 'Refusal is not a verdict about a family. Here the question is well-formed and the family answers it: with two possible answers.' },
  ])}
  <div data-after="s1" class="hide">${WD('pipesLab', { mode: 'full' })}<p class="small muted">Use the <b>Question</b> toggles. The before/after panes show what moved and why.</p></div>`,
  deeper: src(['§1.3 What the policy changes']) });

S({ id: 'refusal', act: 'rec', title: 'A refusal is not an answer', kicker: '§2.2 · §2.3',
  html: `<p>Three different things can come back from asking. Sort them.</p>${W('sorting')}
  ${claim('p', 'A refusal is a fact about the <b>procedure</b>. It is the same refusal for a determined family and an open one, so it says nothing about the family.')}
  ${claim('p', '<i>Inapplicable</i> is an <b>answer</b>: a presupposition failed, and every admitted situation agrees on that.')}`,
  deeper: src(['§2.2 Polar questions, presupposition and inapplicable', '§2.3 Refusal is not an answer', '§15.2 Evaluation over a certified supplier']) });

S({ id: 'desc', act: 'rec', title: 'Descriptions are not bearers', kicker: '§3.1 · §3.2',
  html: `<p>“The supply line” is a <b>description</b>. The pipe it names is a <b>bearer</b>. A report says something of a description; whether that tells us anything of a pipe depends on a <b>policy</b>.</p>
  <p>Try the policies on a three-way candidate list: A, B, or <i>nothing</i> (the description may fail to denote).</p>${WD('pipesLab', { mode: 'policy' })}
  ${P('d1', 'Two descriptions might be about one pipe: “the supply line” and “the line that feeds the heater”. Can the record make them <i>co-refer</i> without saying <i>which</i> pipe?', [
    { t: 'No. To say they are the same pipe you must say which pipe it is.', why: 'Sameness is a relation between the two descriptions’ bearers, not a name for the bearer. Try it below.' },
    { t: 'Yes. A constraint can force them equal without selecting either value.', ok: 1, why: 'The constraint removes the unequal situations; both remaining ones agree on the question “do they co-refer?” and disagree on “which pipe?”' },
  ])}
  <div data-after="d1" class="hide">${W('coref')}</div>`,
  deeper: src(['§3.1 Descriptions, bearers and interpretations', '§3.2 Attributions and the three policies', '§3.3 Structure is supplied', '§3.4 Inputs, constraints and laws']) + '<p>Policies: <i>record</i> keeps the report as a fact about the description only; <i>ifDenotes</i> applies it when the description denotes; <i>strict</i> requires the description to denote a reporting-satisfying bearer. “Constraints” restrict admissible situations; “definitional laws” belong to the vocabulary.</p>' });

S({ id: 'gap', act: 'rec', title: 'The gap Book I leaves, and Book II fills', kicker: 'Hand-off',
  html: `<p>Everything so far reads the record. But a question like “does the leaking pipe <i>reach</i> the furnace?” also needs to know what “reach” means. Book I asks for a <b>supplier</b>: someone to say, for each candidate bearer, whether the relation holds.</p>${W('supplier')}
  ${claim('p', 'Book I proves the answer reads the supplier only at the keys the question mentions.')}
  ${claim('o', 'Which supplier is faithful to the actual house is not something Book I can say. It supplies the machinery for asking, not the meaning of the domain’s words.')}
  <p class="muted">Book II is about what that supplier can be made from: wholes, parts, classes, relations between them.</p>`,
  deeper: src(['Book I §15.2', '§14.2 Supplied meanings and their contracts', 'Book II How to read this book']) });

S({ id: 'round1', act: 'rec', title: 'Round 1', kicker: 'Quiz',
  html: App.round('r1', { title: 'Records, fields and refusals', intro: 'Three connected questions on one record, then a case from the bank.', qs: [
    { kind: 'predict', prompt: 'A record says “the leak is in pipe A or pipe B” and a second source adds “it is not pipe A”. Ask: “Is the leak in pipe B?”',
      options: [
        { t: 'Determined yes', ok: 1, why: 'Of the two situations only the one with the leak in B remains. The answer is yes in every admissible situation.' },
        { t: 'Underdetermined', why: 'Tempting if you keep A in mind. But accepting the second source removes the A situation, so no situation answers no.' },
        { t: 'No admissible situation', why: 'The two reports do not conflict; one narrows the other.' }],
      explain: 'This is <b>restriction</b>: accepting evidence shrinks the family, and the field can only shrink with it.', revisit: 'Restriction shrinks the family; a field can lose answers but cannot gain them (§4.1).' },
    { kind: 'which premise is working', prompt: 'In that answer, which premise did the work that made “yes” certain?',
      options: [
        { t: 'The first report: “A or B”.', why: 'It bounded the candidates but alone leaves A and B both possible.' },
        { t: 'The second report: “not A”.', ok: 1, why: 'Remove it and the field returns to {yes, no}. Remove the first and no situation says the leak is in B.' },
        { t: 'Neither: the question’s wording forces it.', why: 'The wording asks; it does not decide.' }],
      explain: 'Each premise is necessary here: delete either and the verdict reopens. That is what Book I calls an <b>essential</b> premise; we meet it again with supports.', revisit: 'A premise is essential when deleting it alone reopens the answer (§9.4).' },
    { kind: 'transfer', prompt: 'A third report: “the leak is in neither A nor B”. Now ask “Is the leak in pipe B?”',
      options: [
        { t: 'Determined no', why: 'That needs a situation where the leak is somewhere else. The record said A or B.' },
        { t: 'No admissible situation', ok: 1, why: 'No situation satisfies all three. The family is empty. That is not “no”: it certifies nothing, and it is a fact about the record, not the pipes.' },
        { t: 'Refused', why: 'The question is well-formed; the family is merely empty.' }],
      explain: 'This is the case where evidence collides with a closed candidate list. The empty family says <i>the record is inconsistent</i>.', revisit: 'An empty family is not a certain “no”; it is a flag on the record (§2.1).' },
    { kind: 'transfer to a real case', transfer: 'CP03-C2-001', lead: 'Now a case drawn fresh from the bank by a rule and seed fixed before any original was opened. Read the original, write down what follows, what is open, and a rival. Then compare with my reading.' }] }) });

/* ================= ACT I: HOW THE FAMILY MOVES ================= */
S({ id: 'restrict', act: 'alg', title: 'Accepting evidence shrinks the family', kicker: '§4.1 · §4.2',
  html: `<p>When a report is accepted, situations that contradict it leave the family. When it is withdrawn, they come back. These are <b>restriction</b> and <b>widening</b>.</p>
  ${P('r1', 'The field under a family is {yes, no}. You accept one more report. Which can <i>not</i> happen?', [
    { t: 'The field becomes {yes}.', why: 'That can happen: situations answering no may be excluded.' },
    { t: 'The field becomes {yes, no, maybe}.', ok: 1, why: 'Restriction only removes situations, so it cannot create a new answer. A larger field needs widening.' },
    { t: 'The family becomes empty.', why: 'That can happen too: the report may conflict with the rest.' }])}
  <div class="hide" data-after="r1">${WD('pipesLab', { mode: 'full' })}<p class="small muted">Try adding “neither pipe leaks”, then “pipe A is dry”: watch the family and the field.</p></div>
  ${proof('Why restriction cannot invent answers', [['R', 'accepted report', 'A premise that removes some situations from the family'], ['F', 'the field', 'The set of answers some admitted situation gives']], [['F', 'Each possible answer after accepting R is given by an admitted situation.'], ['R', 'Every situation admitted after R was admitted before: R only removes.'], ['F', 'So that situation already gave the answer in the old field.']], 'The new field is a subset of the old field.', 'This is the monotone law (§4.5): the foundation for every “this can only get more certain” claim in the books.')}
  ${claim('p', 'Restriction shrinks the family and so can only shrink the field. Widening is its inverse and can grow it.')}`,
  deeper: src(['§4.1 Restriction: accepting evidence', '§4.2 Revision and widening', '§4.5 laws of the field (monotone, union, trace, locality)']) });

S({ id: 'cases', act: 'alg', title: 'Splitting into cases', kicker: '§4.3',
  html: `<p>Two sub-records that between them cover the family can each be asked, and the union of their fields is the field of the whole.</p>
  ${P('c1', 'If the “A leaks” sub-record gives {yes} and the “B leaks” sub-record gives {no} for a question, the whole record gives:', [
    { t: '{yes, no}', ok: 1, why: 'The field of a union is the union of the fields. Both answers are realised somewhere.' },
    { t: '{yes}', why: 'That would drop the B sub-record. It is a case, not an alternative evidence.' },
    { t: 'Determined, since each case was determined.', why: 'Each is determined but to <i>different</i> answers, so the whole is not.' }])}
  ${claim('p', 'Splitting is exact: the field of the union is the union of the fields (§4.5).')}
  ${claim('m', 'The lesson’s habit: when someone says “it’s determined in each case,” ask whether the cases agree.')}`,
  deeper: src(['§4.3 Splitting into cases', '§4.5 Why these operations behave as they do']) });

S({ id: 'expand', act: 'alg', title: 'Adding vocabulary can silently delete situations', kicker: '§4.4 expansion',
  html: `<p>We want to ask about “the shutoff valve”: a new name. Each old situation is replaced by its <b>expansions</b>: the old situation paired with an interpretation of the new name. Then we ask the old question through the old part.</p>
  ${P('e1', '“Only adding vocabulary” sounds harmless. Which claim is true?', [
    { t: 'Old answers always stay as they were.', why: 'Only if every old situation still has an expansion. A name that must denote has none where nothing can be denoted.' },
    { t: 'Old answers stay if every old situation has at least one expansion.', ok: 1, why: 'That is the coverage premise. It is also equivalent to keeping the field of every old question.' },
    { t: 'Old answers can change only if you add a law.', why: 'Laws can change them, but so can a total name with no bearer in some situation.' }])}
  <div class="hide" data-after="e1">${W('expansion')}</div>
  ${proof('Coverage is what makes expansion conservative', [['C', 'coverage', 'every old member has at least one expansion'], ['T', 'trace', 'the old question is asked through the first projection']], [['C', 'Take an old situation m. By coverage it has an expansion (m, x).'], ['T', 'The old question read at (m, x) is read at m: the same answer.'], ['T', 'So any answer m gave still appears in the expanded family’s field.']], 'The old field is contained in the new field; and the new field cannot add old answers either.', 'This is why a <i>partial</i> new name (may denote nothing) is safe and a <i>total</i> one is not: a partial name always has an interpretation.')}
  ${claim('p', 'Conversely, keeping every old field is <i>equivalent</i> to coverage. For one fixed question, coverage is not necessary.')}
  ${claim('p', 'A constraint on the expanded family may legitimately change old answers. Conservativity is something to prove, never something to assume.')}`,
  deeper: src(['§4.4 Expansion: adding vocabulary', 'Remark on time-like extensions']) + '<p>The remark: pairing each present member with its allowed successors is an expansion; it preserves present answers exactly when every member has a successor. The book claims nothing about time beyond that.</p>' });

S({ id: 'joint', act: 'alg', title: 'The whole is not the product of its parts', kicker: '§5.1 · §5.3',
  html: `<p>Two valves. You know each can be open or closed. A linkage says they move together. Ask about <b>both at once</b>.</p>
  ${P('j1', 'The left valve can be open or closed; so can the right. Does that settle “is the left open and the right closed?”', [
    { t: 'Underdetermined: four combinations, so no.', why: 'That counts four combinations, but only if no linkage was supplied. The linkage removes the mixed ones.' },
    { t: 'It depends on whether the valves are linked.', ok: 1, why: 'Treating each valve’s field separately forgets the link. The family keeps it.' }])}
  <div class="hide" data-after="j1">${W('valves')}</div>
  <p>A <b>chain</b> keeps this under control; a <b>cycle</b> is where it gets delicate:</p>${W('ring')}
  ${claim('p', 'The joint family is not the product of its marginals. Multiplying the marginal fields errs in one direction; a coarse join errs in the other (§5.3).')}`,
  deeper: src(['§5.1 The joint family is not the product of its marginals', '§5.2 Projection and product locality', '§5.3 Two ways of ignoring correlation', '§5.4 Tree-structured families and the separator theorem']) + '<p>§5.4: for a tree-structured family, a separator makes the two sides independent given its value, so assembling along a tree is exact. A cycle has no such separator.</p>' });

S({ id: 'round2', act: 'alg', title: 'Round 2', kicker: 'Quiz',
  html: App.round('r2', { title: 'Moving a family without losing track of it', qs: [
    { kind: 'predict', prompt: 'You add a new name “the valve” that must denote an actual valve. One old situation has no valve at all. What happens to the old question “Is there a leak?” if that situation was the only one answering no?',
      options: [
        { t: 'It stays underdetermined.', why: 'It would, if that situation survived the expansion. A total name has no interpretation there.' },
        { t: 'It becomes determined yes, with no new evidence about leaks.', ok: 1, why: 'The no-leak situation vanished with no expansion. Coverage failed, and the field shrank silently.' },
        { t: 'It is refused.', why: 'The procedure does not refuse; the answer simply changed.' }],
      explain: 'This is the coverage premise failing. A partial name (may denote nothing) would have kept the situation.', revisit: 'Expansion preserves old answers exactly when coverage holds (§4.4).' },
    { kind: 'which premise', prompt: 'Which premise licenses saying “every old determined answer is kept”?',
      options: [
        { t: 'Restriction: accepting the new name as evidence.', why: 'Naming a thing is not evidence about it.' },
        { t: 'Coverage: every old member has at least one expansion.', ok: 1, why: 'That is the premise the theorem is stated with.' },
        { t: 'Locality: the question does not mention the new name.', why: 'Locality says the question’s <i>reading</i> ignores the name; it does not say the member has an expansion.' }],
      explain: 'Locality and coverage work together; only coverage guards against disappearance.', revisit: 'Locality ignores unmentioned vocabulary; coverage prevents loss (§4.4–4.5).' },
    { kind: 'transfer', prompt: 'Two valves are linked: both open or both closed. You learn only that the left valve is open. Is the right valve open?',
      options: [
        { t: 'Underdetermined: each valve is independently open or closed.', why: 'That is the product-of-marginals mistake.' },
        { t: 'Determined yes, because the family keeps the linkage.', ok: 1, why: 'Restricting the linked family to left-open leaves only the both-open situation.' },
        { t: 'No admissible situation.', why: 'Both-open satisfies the evidence and the link.' }],
      explain: 'Correlation is information that the product of marginals discards.', revisit: 'The joint family keeps correlation; the product of marginals does not (§5.1).' },
    { kind: 'transfer to a real case', transfer: 'CP03-C2-009', lead: 'A second bank case, drawn by the same fixed rule. Look for the facts the record supplies and the one it does not.' }] }) });

/* ================= ACT I: SEARCHING, BOUNDS, SUPPORT ================= */
S({ id: 'hull', act: 'bnd', title: 'Two searches: when they are enough', kicker: '§7.1',
  html: `<p>Searching every completion is expensive. Could two searches do? Search the <b>intersection</b> (what every member has) and the <b>union</b> (what some member has).</p>
  ${P('h1', 'A monotone question stays true as wires are added: “is there a path from a to c?” If the union has a path, does some completion?', [
    { t: 'Yes: the union is made of members’ wires.', why: 'The union gathers wires from <i>different</i> members; no single member need hold both.' },
    { t: 'Not necessarily.', ok: 1, why: 'With ∅, {a–b}, {b–c} the union has a path and no member does. Try it.' }])}
  <div class="hide" data-after="h1">${W('hull')}</div>
  ${proof('When do two searches decide every monotone question?', [['M', 'monotone question', 'true of a set stays true of its supersets'], ['H', 'hull', 'the pair (∩, ∪) of the family'], ['X', 'closure', 'the family contains its ∩ and its ∪']], [['M', 'If some member has the property, so does the union, which contains it.'], ['M', 'If some member lacks it, so does the intersection, which is contained in it.'], ['X', 'When the family contains both, the union and the intersection <i>are</i> members, so their answers are members’ answers.']], 'Searching ∩ and ∪ decides every monotone question iff the family contains both.', 'It is the engine behind cheap evaluators, and the reason correlated families are reported <b>inconclusive</b>, never answered.')}`,
  deeper: src(['§7.1 Hulls of families of sets, and two searches', '§7.2 The general form: the bracket theorem']) + '<p>The bracket theorem generalises to tops and bottoms for monotone questions with a converse. Nonempty intervals [L, U] contain both ends, so two searches are exact for them.</p>' });

S({ id: 'bounds', act: 'bnd', title: 'Bounds: what an inner and outer family settle', kicker: '§7.3',
  html: `<p>Sometimes you know a set that must be in the family (an inner bound with a witness) and a set it cannot exceed (an outer bound). What do they say about a question?</p>
  ${P('b1', 'The inner bound {1} says “1 is a member”. The outer bound {1, 2, 3} says nothing else is excluded. Is “odd” determined?', [
    { t: 'No: 2 might be in the family.', ok: 1, why: 'The inner bound certifies yes is possible; the outer bound leaves no unsettled as well.' },
    { t: 'Yes: 1 is odd.', why: 'One odd member does not make the whole family odd.' }])}
  <div class="hide" data-after="b1">${W('bounds')}</div>
  ${claim('p', 'The bounds can say “exact answer about the bounds”: yes is possible, no is not excluded; or settled when they meet.')}`,
  deeper: src(['§7.3 Inner and outer families: what bounds settle']) });

S({ id: 'invariance', act: 'bnd', title: 'Open parameter: invariance', kicker: '§8.1 · §8.2',
  html: `<p>Sometimes a question mentions a word whose meaning is not fixed: an <b>open parameter</b>. A <b>reading</b> fixes it.</p>
  ${P('i1', 'You will answer a question the same way under <i>every</i> reading of its open parameter. Does the parameter’s meaning matter?', [
    { t: 'No: the answer is invariant.', ok: 1, why: 'That is the invariance criterion: every possible answer is also forced. The word’s meaning is then not needed.' },
    { t: 'Yes: someone must still supply a reading.', why: 'Only when readings can differ. If every reading gives the same field, there is nothing to supply.' }])}
  <div class="hide" data-after="i1"><p>This is exactly what the next two slides use.</p></div>`,
  deeper: src(['§8.1 A missing meaning is not a value', '§8.2 Completion-relative readings and the invariance criterion']) });

S({ id: 'supports', act: 'bnd', title: 'What an answer rests on', kicker: '§9.4',
  html: `<p>An answer rests on premises. Which, and in what way? Remove them one by one and watch.</p>${W('supports')}
  ${claim('p', 'A <b>support</b> is a set of premises that, kept alone, still gives the exclusion. A premise can be <b>essential</b> (its removal alone reopens the answer), <b>relevant</b> (in some support), part of <b>alternatives</b>, or a <b>synergy</b> (needed with another, though inert alone).')}
  ${claim('o', 'A support of an <i>empty</i> exclusion proves nothing about the answer: determined needs a member, and there is none.')}`,
  deeper: src(['§9.1 Recording, accepting and reading a report both ways', '§9.3 Premise records and catalogues', '§9.4 Supports', '§9.6 Replacing deleted information']) });

S({ id: 'scope', act: 'bnd', title: 'Premises have statuses', kicker: '§9.5 · §15.5',
  html: `<p>Not every premise is a record of what someone saw. Some are conventions, some hypotheticals, some untagged. A <b>scope report</b> says which kind an answer leans on.</p>${W('scope')}
  <p class="muted">Try retagging the closure as “hypothetical”, and removing it.</p>
  ${claim('p', 'The report is relative to the supplied statuses and the catalogue. Candidate-list closure is part of the model it analyses, not a premise it removes.')}`,
  deeper: src(['§9.5 Added supply', '§15.5 What a reply rests on', '§16.3 last bullet']) });

S({ id: 'round3', act: 'bnd', title: 'Round 3', kicker: 'Quiz',
  html: App.round('r3', { title: 'Bounds, supports and statuses', qs: [
    { kind: 'predict', prompt: 'A family contains ∅, {a–b} and {b–c} as its only wiring completions. “Is there a path from a to c?” You search only the union. What does the union say, and what is true of the family?',
      options: [
        { t: 'Union: path. Family: some member has a path.', why: 'That is the tempting step. No single member has both wires.' },
        { t: 'Union: path. Family: no member has a path, so the two searches are not conclusive.', ok: 1, why: 'The family does not contain its union (no member has both wires), so the two searches cannot be trusted.' },
        { t: 'Union: no path.', why: 'The union contains a–b and b–c.' }],
      explain: 'Two searches are exact iff the family contains its intersection and its union.', revisit: 'Correlated families can defeat two searches (§7.1).' },
    { kind: 'which premise', prompt: 'Which premise does the work in saying “two searches are not enough here”?',
      options: [
        { t: 'The question is monotone.', why: 'Monotonicity makes one-sided answers sound; it does not make them complete.' },
        { t: 'The family does not contain its union.', ok: 1, why: 'That is the failing closure premise.' },
        { t: 'The wires are uncertain.', why: 'Uncertain wires alone can give an interval, which two searches handle.' }],
      explain: 'The closure hypothesis, not the monotonicity, is what fails.', revisit: 'The iff condition: the family contains ∩ and ∪ (§7.1).' },
    { kind: 'transfer', prompt: 'Two reports flatly disagree: “it is valve 0” and “it is valve 1”. A support analysis says the pair excludes “valve 2”. Is the answer “it is not valve 2”?',
      options: [
        { t: 'Yes: the pair excludes it.', why: 'Excluding every situation is not the same as certifying an answer; the family is empty.' },
        { t: 'No: the family is empty, so nothing is determined.', ok: 1, why: 'A determination needs a member. With P and Q together there is none.' }],
      explain: 'Emptiness is a fact about the record.', revisit: 'An empty exclusion is not a determined answer (§9.4).' },
    { kind: 'transfer to a real case', transfer: 'CP04-D1-012', lead: 'This case asks several things at once. Notice which parts are arithmetic over stipulations, which are documented, and what it says the check does not examine.' }] }) });

/* ================= ACT I: WHAT A QUESTION NEEDS ================= */
S({ id: 'adequacy', act: 'prs', title: 'A missing meaning is not a value', kicker: '§14.2 · §14.5',
  html: `<p>Some questions need meanings for words the record never defined. Supplying a value is easy. Being <i>entitled</i> to it is not.</p>
  ${P('a1', 'A constraint uses two words, S (open) and T (pinned true). Someone supplies T = false. The procedure should:', [
    { t: 'Compute with T = false and report the result.', why: 'The result is only as good as the supplied meaning, and T = false lies outside its contract.' },
    { t: 'Refuse as unfaithful where T is needed.', ok: 1, why: 'The supplied meaning contradicts the contract exactly where the question needs it.' },
    { t: 'Ignore T.', why: 'It matters to the answer where it is essential.' }])}
  <div class="hide" data-after="a1">${W('adequacy')}</div>
  ${claim('p', 'A reading outside its contract, where the question needs it, is refused, not answered.')}
  ${claim('p', 'Rewriting a constraint with an idle term makes the instance unneeded — and the procedure treats the two lists differently exactly where the unfaithful reading differs.')}`,
  deeper: src(['§14.2 Supplied meanings and their contracts', '§14.3 Where a reading matters: the stratum and essential instances', '§14.4 Representation independence', '§14.5 The supply a question needs']) });

S({ id: 'presentation', act: 'prs', title: 'Partial presentations: a point or an interior?', kicker: '§13.1 · §13.2',
  html: `<p>An air path: return duct R → a chase behind a panel → supply plenum P. The record knows the connections R→chase and chase→P, and nothing about what happens inside the chase.</p>
  ${P('p1', 'Does R reach P in two connections?', [
    { t: 'Yes: R→chase→P.', why: 'That composes only if the chase is a point. If it is an open interior, the two connections may touch different leaves.' },
    { t: 'Yes if the chase is one point; open if it is an interior.', ok: 1, why: 'The sandwich theorem reads the two extreme completions.' },
    { t: 'No: nothing says R reaches P.', why: 'That treats absence of a declaration as exclusion.' }])}
  <div class="hide" data-after="p1">${WD('sandwich', { open: '0' })}</div>
  ${proof('The sandwich theorem: two evaluations, no enumeration', [['T', 'top completion', 'every licensed connection, one leaf per holder'], ['B', 'bottom completion', 'only what the known connections force'], ['E', 'extremal decision', '§12.1']], [['T', 'Every completion maps homomorphically into the top: if any completion has the route, so does the top.'], ['B', 'The bottom maps into every completion: if the bottom has the route, every completion does.'], ['E', 'Positive existential questions are preserved along such maps, so yes is possible iff the top has it; no is possible iff the bottom lacks it.']], 'The verdict over all completions is computed from the top and the bottom, with no bound on undeclared leaves.', 'Presentations can be answered exactly without listing completions, and one named gap remains: claims about unnamed leaves with negation.')}
  ${claim('p', 'The two hypotheses of the lower half differ: sound containment (well-formed declarations) and resolution (the bottom is itself a completion).')}
  ${claim('o', 'Scope is not evidence: a boundary claimed closed grants no permission. Known connections that cross it, with no “possible” declaration, leave no completion at all.')}`,
  deeper: src(['§13.1 Presentations and completions', '§13.2 The sandwich', '§13.3 Identity of completions', '§13.4 Boolean questions, exposure and claims about unnamed leaves', '§12.1 Extremal decision']) + '<p>The interactive here checks the sandwich against brute force over completions with up to three leaves in an open chase and zero or one outside leaf. It is a finite check of the stated theorem, not a proof.</p>' });

S({ id: 'round4', act: 'prs', title: 'Round 4', kicker: 'Quiz',
  html: App.round('r4', { title: 'When “open” is the honest answer', qs: [
    { kind: 'predict', prompt: 'The chase is an undecomposed interior. R→chase and chase→P are known. Does R reach P within 2 connections?',
      options: [
        { t: 'Determined yes.', why: 'That is the point-chase answer.' },
        { t: 'Underdetermined: yes in the top completion, no in the bottom.', ok: 1, why: 'The bottom has two different leaves, so the two steps do not compose.' },
        { t: 'No admissible completion.', why: 'Nothing here conflicts.' }],
      explain: 'Open interior, open answer.', revisit: 'An undecomposed interior is open, not empty (§13.2).' },
    { kind: 'which premise', prompt: 'What change makes the answer determined yes?',
      options: [
        { t: 'Declaring the chase a point.', ok: 1, why: 'One leaf means both connections touch it.' },
        { t: 'Declaring R and P closed.', why: 'Closure alone adds no connection; with crossings and no scope it empties the family.' },
        { t: 'Nothing: the answer is already determined.', why: 'It is not in the open case.' }],
      explain: 'The premise doing the work is the point declaration.', revisit: 'The point/interior distinction decides composition (§13.2).' },
    { kind: 'transfer', prompt: 'The ducts R and P are claimed closed, and the known connections cross them, with no declaration that crossings are possible. What follows?',
      options: [
        { t: 'The route is determined no.', why: 'That treats the closed claim as evidence against the crossing.' },
        { t: 'No completion exists: evidence grants no permission.', ok: 1, why: 'The known connections cross a closed boundary with no “possible” declaration, so the presentation is inconsistent.' },
        { t: 'The route is open.', why: 'Open needs completions; there are none.' }],
      explain: 'Scope is not evidence.', revisit: 'Declared scope and declared evidence are distinct (§13.1).' },
    { kind: 'transfer to a real case', transfer: 'CP03-C1-018', lead: 'A fourth bank case. Ask which fact would settle where the screws landed, and whether the record gives it.' }] }) });

})();

