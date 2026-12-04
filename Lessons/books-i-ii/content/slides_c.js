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
App.act('end', 'Taking it with you'); App.acts[App.acts.length-1].short = 'End';
/* ================= ENDING ================= */
S({ id: 'explain', act: 'end', title: 'Explain it to someone else', kicker: 'The central argument',
  html: `<p>If you had to explain the argument in five sentences to someone who has not read either book:</p>
  <div class="board chalk"><ol><li>A record admits many situations; a question is answered by what <i>every</i> or <i>some</i> admitted situation says, and a verdict reports which (empty, determined, underdetermined).</li><li>Changing the record moves the family in exact, provable ways (restriction, widening, splitting, expansion with coverage), and the answer moves with it for stated reasons.</li><li>An answer rests on specific premises with specific statuses; the books let you ask which ones, who supplied them, and what a deletion reopens.</li><li>A question that needs a meaning must be supplied one within its contract, or the procedure refuses; a refusal says nothing about the family.</li><li>Book II supplies organization for those meanings (wholes, classes, relations, occurrence), and the landing case shows six unconnected premises determining a place that none mentions.</li></ol></div>
  <p>Say them in your own words in the box. It stays in this browser.</p><textarea class="ta" id="explain-ta" rows="7" placeholder="Your five sentences."></textarea>`,
  mount: el => { const t = el.querySelector('#explain-ta'); const v = App.store.get('explain'); if (v) t.value = v; t.addEventListener('input', () => App.store.set('explain', t.value)); } });

S({ id: 'ledger', act: 'end', title: 'Ledger: what is proved, supplied, or open', kicker: 'Provenance',
  html: `<table class="tbl ledger"><tr><th>Claim</th><th>Status</th></tr>
  <tr><td>Verdicts are facts about the family: empty, determined, underdetermined.</td><td>${chip('p')}</td></tr>
  <tr><td>Restriction cannot create an answer; the field of a union is the union of fields.</td><td>${chip('p')}</td></tr>
  <tr><td>Expansion keeps every field iff coverage holds.</td><td>${chip('p')}</td></tr>
  <tr><td>Two searches decide every monotone question iff the family contains its ∩ and ∪.</td><td>${chip('p')}</td></tr>
  <tr><td>The sandwich theorem for partial presentations.</td><td>${chip('p')}</td></tr>
  <tr><td>Six premises determine the landing at p2 and each deletion reopens it.</td><td>${chip('p')} <span class="small muted">(books); my widget checks a finite stand-in</span></td></tr>
  <tr><td>The heater, the valves, the pipes, the chase, the listing table: the numbers and names.</td><td>${chip('e')}</td></tr>
  <tr><td>Which “reach”, which lift, which classification is faithful to a real house.</td><td>${chip('s')}</td></tr>
  <tr><td>Quantities, time, identity over time, probabilities, domain meaning from words.</td><td>${chip('o')}</td></tr>
  <tr><td>Claims about unnamed leaves with negation (the one named gap).</td><td>${chip('o')}</td></tr>
  <tr><td>My readings of the six bank cases.</td><td>${chip('m')}</td></tr></table>`,
  deeper: src(['Book I §16.1 common grammar · §16.2 conditions of use · §16.3 what is not established · §16.4 what is handed forward', 'Book II Scope and limits']) });

S({ id: 'build', act: 'end', title: 'What future Cascade work can legitimately build on', kicker: 'Judging a claim',
  html: `<div class="cols"><div><h3>May build on</h3><ul><li>Restriction, expansion with coverage, projection, views, the bracket theorem, bounds, readings and supports, with their stated preservation theorems (Book I §16.4).</li><li>The sandwich evaluation of partial presentations, within its class.</li><li>Organization: incidence, constituency vs membership, perspectives and cells, the four lifts, redescription with its licensing premises.</li></ul></div>
  <div><h3>Must supply itself</h3><ul><li>Its own situations and questions; its settings as values.</li><li>A proof that its added vocabulary is conservative over the questions it does not read.</li><li>Whatever meanings its questions need: structure, laws, types, time.</li></ul></div></div>
  <div class="board"><h3>Cannot claim from these books</h3><ul><li>Quantities, units, tolerances, probabilities.</li><li>State and change; identity over time.</li><li>Efficiency: coverage is not tractability.</li><li>Procedures for unnamed leaves with negation (the named gap).</li><li>That a supplied meaning is faithful to the domain.</li></ul></div>
  ${P('B1', 'A future note says: “by Book I, the deck passes the hot tub check.” Is that something the books license?', [
    { t: 'Yes: Book I proves exact answers.', why: 'It proves exact answers <i>about the family the record admits</i>, with supplied meanings. It does not supply a stress model.' },
    { t: 'No: it needs quantities and a supplied load model, which the books do not establish.', ok: 1, why: 'The books give you the discipline for asking which parts a check covers, not the check.' }])}`,
  deeper: src(['Book I §16.2 Conditions of use', '§16.3', '§16.4']) });

S({ id: 'draw-more', act: 'end', title: 'Draw another, and the return record', kicker: 'Case bank',
  html: `<p>The six cases in this lesson came from two fixed draws. The rule and seed were set before any original was opened.</p>
  <table class="tbl"><tr><th>Draw</th><th>Seed</th><th>Cases (family)</th></tr>
  <tr><td>LESSON-BI-II-D1</td><td><code>CascadeLesson-BooksI-II-VersionN-2026-12-01</code></td><td>CP03-C2-001, CP03-C2-009, CP04-D1-012, CP03-C1-018</td></tr>
  <tr><td>LESSON-BI-II-D2</td><td><code>…-D2</code></td><td>CP10-R1-004, CP03-C5-018</td></tr></table>
  <p class="muted">This offline lesson cannot draw from the full bank. The bank’s <code>select</code> and <code>open-batch</code> commands do that, under the same rules: fix the rule and seed first, keep adverse, out-of-scope and indeterminate cases, and return batch and opening records.</p>
  <p>Replay the transfer exercises any time: the rounds have a retake button, and your notes are kept in this browser.</p>
  ${claim('m', 'My readings are hand-translated from the books’ definitions. I did not run the Lean library, so none of them is output of <code>Cascade.ask</code>.')}`,
  deeper: '<p>The return record (collection hash, rule, seeds, batch and family IDs, original hashes, readings and outcomes) ships alongside this lesson as <code>RETURN_RECORD.md</code> in the ZIP and as a Markdown file in the chat.</p>' });
})();
