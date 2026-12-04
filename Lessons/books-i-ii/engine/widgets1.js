/* Book I widgets */
(function () {
'use strict';
const App = window.App, Core = window.Core, h = App.h, esc = App.esc, $ = App.$, $$ = App.$$;
const M = App.mounts;

/* ---------- shared drawing ---------- */
function pipeSvg(row, o) {
  o = o || {};
  const drip = (x, y) => `<ellipse cx="${x}" cy="${y}" rx="3" ry="4.5" fill="#3b7fc4"/>`;
  const pipe = (y, name, leak, tagged) => `
    <rect x="22" y="${y}" width="104" height="17" rx="4" fill="${leak ? '#d9e8f6' : '#ece8da'}" stroke="#46506a" stroke-width="1.4"/>
    <text class="t" x="8" y="${y + 13}">${name}</text>
    ${leak ? drip(60, y + 25) + drip(88, y + 30) : ''}
    ${tagged ? `<g><rect x="40" y="${y - 12}" width="72" height="12" rx="3" fill="#a4472b"/><text x="76" y="${y - 3}" font-size="9.5" fill="#fff" text-anchor="middle" style="font-family:system-ui">supply line</text></g>` : ''}`;
  return `<svg viewBox="0 0 140 ${o.h || 96}" width="100%" role="img" aria-label="pipes A and B"><rect width="140" height="${o.h || 96}" fill="none"/>
    ${pipe(18, 'A', row.lA, row.den === 'A')}${pipe(58, 'B', row.lB, row.den === 'B')}
    ${row.den === 'N' ? '<text class="ts" x="70" y="94" text-anchor="middle">no pipe is the supply line</text>' : ''}</svg>`;
}
App.pipeSvg = pipeSvg;

/* generic explanation of why a field moved or held */
function whyChange(prev, now, fmt) {
  // prev/now: {adm: [keys], ans: key->answer, field: [answers], kind}
  const pk = new Set(prev.adm), nk = new Set(now.adm);
  const removed = prev.adm.filter(k => !nk.has(k)), added = now.adm.filter(k => !pk.has(k));
  if (!removed.length && !added.length) return 'No admissible situation changed, so no answer could change.';
  const pf = new Set(prev.field), nf = new Set(now.field);
  const lost = [...pf].filter(a => !nf.has(a)), gained = [...nf].filter(a => !pf.has(a));
  let s = '';
  if (now.adm.length === 0) return `Every situation is now excluded: the family is empty. Nothing is certified, not even a determined answer.`;
  if (added.length) s += `The change re-admitted ${added.length} situation${added.length > 1 ? 's' : ''}. `;
  if (removed.length) s += `The change excluded ${removed.length} situation${removed.length > 1 ? 's' : ''}. `;
  if (!lost.length && !gained.length) {
    s += `The field held at ${App.fieldHTML([...nf])}: ` + (added.length ? 'every re-admitted situation answers something already possible.' : 'each answer that was possible still has an admitted member.');
  } else {
    if (lost.length) s += `No admitted situation answers ${lost.map(a => '<b>' + esc(a) + '</b>').join(', ')} any more` + (removed.length ? ` (the excluded ones were the only witnesses).` : '. ');
    if (gained.length) { const w = added.find(k => gained.includes(now.ans[k])); s += `${gained.map(a => '<b>' + esc(a) + '</b>').join(', ')} became possible` + (w && fmt ? `, witnessed by ${fmt(w)}.` : '.'); }
  }
  return s;
}
App.whyChange = whyChange;

/* ---------- Ch.1: draw the arrangements ---------- */
M.pipesDraw = function (el) {
  const rows = []; for (const den of ['A', 'B']) for (const lA of [0, 1]) for (const lB of [0, 1]) rows.push({ den, lA, lB });
  const sel = new Set();
  const grid = h('div', { class: 'grid8' }); const msg = h('div', { class: 'fb hide' });
  rows.forEach((r, i) => {
    const c = h('div', { class: 'cell', html: pipeSvg(r, { h: 84 }) + `<div>supply line = ${r.den} · A ${r.lA ? 'leaks' : 'dry'} · B ${r.lB ? 'leaks' : 'dry'}</div>` });
    c.addEventListener('click', () => { if (c.dataset.locked) return; sel.has(i) ? sel.delete(i) : sel.add(i); c.classList.toggle('sel'); });
    r.el = c; grid.append(c);
  });
  const btn = h('button', { class: 'btn pri', html: 'Check my picture', onclick: () => {
    let wrong = [], missed = [];
    rows.forEach((r, i) => {
      const fits = r.den === 'A' ? r.lA : r.lB; const s = sel.has(i);
      r.el.classList.remove('sel', 'good', 'bad'); r.el.dataset.locked = 1;
      if (fits) { r.el.classList.add(s ? 'good' : 'bad'); if (!s) missed.push(r); } else if (s) { r.el.classList.add('bad'); wrong.push(r); }
    });
    msg.classList.remove('hide'); msg.className = 'fb ' + (!wrong.length && !missed.length ? 'good' : 'bad');
    msg.innerHTML = (!wrong.length && !missed.length ? '<b>Exactly the four.</b> ' : '') +
      (wrong.length ? `<p><b>Wrongly kept (${wrong.length}):</b> in each, the pipe tagged “supply line” is dry. The inspector said the supply line leaks, so these do not fit.</p>` : '') +
      (missed.length ? `<p><b>Missed (${missed.length}):</b> the tagged pipe leaks, and the other pipe’s state is something the report says nothing about, so both of its states fit.</p>` : '') +
      `<p>Green outlines show the situations the record admits. Notice what the record does <i>not</i> settle: which pipe is tagged, and whether the other pipe leaks.</p>`;
  } });
  el.append(h('p', { class: 'small muted', html: 'Eight pictures: either pipe could be tagged “supply line”, and each pipe might leak or not. Click every picture that fits <i>“the supply line is leaking.”</i>' }), grid, h('div', { style: 'margin-top:10px' }, btn, h('span', { class: 'small muted', html: ' (you can’t undo a check; reload the slide to retry)' })), msg);
};

/* ---------- Ch.2-3: ask questions of the family; change the policy ---------- */
M.pipesLab = function (el, d) {
  const mode = d.mode || 'full'; // 'full' | 'policy'
  const st = { policy: 'strict', nothing: false, neither: false, q: 'supplyLeaks', dryA: false, extra: false };
  if (mode === 'policy') { st.nothing = true; st.policy = 'record'; }
  let prev = null;
  const QS = { supplyLeaks: 'Does the supply line leak?', aLeaks: 'Does pipe A leak?', bLeaks: 'Does pipe B leak?', isA: 'Is the supply line pipe A?', drain: 'Does the drain line leak?' };
  const root = h('div'); el.append(root);
  const snap = () => { const p = Core.pipes(st); const q = st.q === 'drain' ? 'supplyLeaks' : st.q; const key = r => [r.den, r.lA, r.lB, r.lC].join(''); const ans = {}; p.adm.forEach(r => ans[key(r)] = p.Q[q](r)); return { p, q, key, adm: p.adm.map(key), ans, field: p.field(q), verdict: p.verdict(q) }; };
  function draw(changed) {
    const now = snap(); const p = now.p;
    const drain = st.q === 'drain';
    const tog = (label, key, vals) => `<div class="tog"><span class="small muted" style="min-width:110px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${st[key] === v[0] ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
    root.innerHTML = `
      <div class="board">
        ${tog('Question', 'q', Object.entries(QS).filter(([k]) => mode === 'full' || k === 'supplyLeaks').map(([k, v]) => [k, v]))}
        ${tog('Source policy', 'policy', [['record', 'recorded only'], ['ifDenotes', 'if it denotes'], ['strict', 'strict']])}
        ${tog('Candidates', 'nothing', [[false, 'A or B'], [true, 'A, B, or <i>nothing</i>']])}
        ${mode === 'full' ? tog('Add evidence', 'neither', [[false, 'none'], [true, '“neither pipe leaks”']]) : ''}
        ${mode === 'full' ? tog('Add evidence', 'dryA', [[false, 'none'], [true, '“pipe A is dry”']]) : ''}
        <table class="tbl"><tr><th>supply line denotes</th><th>A leaks</th><th>B leaks</th><th>admissible?</th><th>answer</th></tr>
        ${p.rows.map(r => `<tr class="${r.ok ? 'in' : 'out'}"><td>${r.den === 'N' ? '<i>nothing</i>' : r.den}</td><td class="c">${r.lA ? 'yes' : 'no'}</td><td class="c">${r.lB ? 'yes' : 'no'}</td><td class="c">${r.ok ? '✓' : '✗'}</td><td>${drain ? '—' : esc(p.Q[now.q](r))}</td></tr>`).join('')}
        </table>
        <p style="margin:.7em 0 0">${drain ? '<span class="v ref">Refused: out of scope</span> <span class="small muted">“the drain line” is not a declared description. No family is consulted; the refusal says nothing about the pipes.</span>' : `<b>${QS[st.q]}</b> &nbsp; ${App.verdict(now.verdict)}`}</p>
      </div>`;
    if (prev && changed && !drain) {
      const w = whyChange(prev, now, k => 'the situation “denotes ' + k[0].replace('N', 'nothing') + ', A ' + (+k[1] ? 'leaks' : 'dry') + ', B ' + (+k[2] ? 'leaks' : 'dry') + '”');
      root.insertAdjacentHTML('beforeend', `<div class="diff"><div class="side"><h4>Before</h4>${App.verdict(prev.verdict)}<div class="small muted">${prev.adm.length} admissible situations</div></div><div class="side ${App.verdict(prev.verdict) !== App.verdict(now.verdict) ? 'changed' : ''}"><h4>After</h4>${App.verdict(now.verdict)}<div class="small muted">${now.adm.length} admissible situations</div></div></div><div class="why"><b>Why.</b> ${w}</div>`);
    }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => {
      const k = b.dataset.k; let v = b.dataset.v; if (v === 'true') v = true; else if (v === 'false') v = false;
      if (k === 'q') { if (!prev) prev = null; st.q = v; prev = null; draw(false); return; }
      prev = snap(); st[k] = v; draw(true);
    }));
  }
  draw(false);
};

/* ---------- Ch.1: co-reference can be certain while the bearer is open ---------- */
M.coref = function (el) {
  const wm = []; for (const a of [0, 1]) for (const b of [0, 1]) wm.push([a, b]);
  let coref = true;
  const root = h('div'); el.append(root);
  function draw() {
    const fam = wm.filter(([a, b]) => !coref || a === b);
    const cor = [...new Set(fam.map(([a, b]) => (a === b ? 'yes' : 'no')))], which = [...new Set(fam.map(([a]) => a === 0 ? 'pipe 0' : 'pipe 1'))];
    root.innerHTML = `<div class="board"><div class="tog"><span class="small muted">Constraint</span><button data-v="1" class="${coref ? 'on' : ''}">the two descriptions co-refer</button><button data-v="0" class="${!coref ? 'on' : ''}">no constraint</button></div>
      <p class="small">Descriptions: <b>d₁</b> “the supply line”, <b>d₂</b> “the line that feeds the heater”. Each may denote pipe 0 or pipe 1.</p>
      <table class="tbl"><tr><th>d₁ denotes</th><th>d₂ denotes</th><th>admissible</th></tr>${wm.map(([a, b]) => `<tr class="${(!coref || a === b) ? 'in' : 'out'}"><td>pipe ${a}</td><td>pipe ${b}</td><td class="c">${(!coref || a === b) ? '✓' : '✗'}</td></tr>`).join('')}</table>
      <p>“Do d₁ and d₂ co-refer?” ${App.verdict(cor.length === 1 ? { kind: 'determined', answer: cor[0] } : { kind: 'under', field: cor })}<br>
      “Which pipe does d₁ denote?” ${App.verdict(which.length === 1 ? { kind: 'determined', answer: which[0] } : { kind: 'under', field: which })}</p></div>`;
    $$('button', root).forEach(b => b.addEventListener('click', () => { coref = b.dataset.v === '1'; draw(); }));
  }
  draw();
};

/* ---------- Ch.4.4 expansion ---------- */
M.expansion = function (el) {
  const st = { partial: false, lawShut: false }; let prev = null; const root = h('div'); el.append(root);
  function draw() {
    const e = Core.expansion(st), pe = prev && Core.expansion(prev);
    const tog = (label, key, vals) => `<div class="tog"><span class="small muted" style="min-width:130px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${st[key] === v[0] ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
    const fmt = x => x.valve ? `${x.valve} (${x.state})` : '<i>denotes nothing</i>';
    root.innerHTML = `<div class="board">
      <p class="small">Three situations of one house. <b>s1</b>: shutoff valve V1, the supply leaks. <b>s2</b>: shutoff valve V2, the supply leaks. <b>s3</b>: no shutoff valve at all, no leak. Old question: <b>“Is there a leak?”</b></p>
      ${tog('New name “the valve”', 'partial', [[false, 'must denote a valve (total)'], [true, 'may denote nothing (partial)']])}
      ${tog('Also supply a law', 'lawShut', [[false, 'no law'], [true, '“the valve is shut”']])}
      <table class="tbl"><tr><th>old situation</th><th>old answer</th><th>its expansions (m, x) — x interprets “the valve”</th></tr>
      ${e.members.map(m => { const ps = e.pairs.filter(p => p.m === m); return `<tr class="${ps.length ? 'in' : 'out'}"><td>${m.id}</td><td>${m.leak}</td><td>${ps.length ? ps.map(p => fmt(p.x)).join('; ') : '<b>none: this situation has no expansion</b>'}</td></tr>`; }).join('')}</table>
      <p><b>Old question through the first projection:</b> field before expanding <span class="pill">${e.oldField.join(', ')}</span>, after <span class="pill">${e.newField.join(', ') || '—'}</span> ·
      the act is <b>${e.cls === 'conservative' ? 'conservative (trace image = the old family)' : e.cls === 'restricting' ? 'restricting (a member silently disappeared)' : 'emptying'}</b>.</p></div>`;
    if (prev) {
      const mk = (x, ee) => ee.newField.length === ee.oldField.length ? 'kept' : 'changed';
      const w = e.cls === 'conservative' ? 'Every old situation still has at least one expansion, so the old question, asked through the first projection, sees the whole old family: <b>coverage</b> holds.' :
        `Situation(s) ${e.members.filter(m => !e.image.includes(m)).map(m => '<b>' + m.id + '</b>').join(', ')} have no expansion. Asking the old question through the first projection only reaches members that have one, so their answer <b>${e.members.filter(m => !e.image.includes(m)).map(m => m.leak).join('/')}</b> has vanished and “Is there a leak?” has become <b>determined ${e.newField[0]}</b> without anyone accepting any evidence about leaks.`;
      root.insertAdjacentHTML('beforeend', `<div class="diff"><div class="side"><h4>Before the last change</h4>old field ${App.fieldHTML(pe.newField)}</div><div class="side ${pe.newField.join() !== e.newField.join() ? 'changed' : ''}"><h4>After</h4>old field ${App.fieldHTML(e.newField)}</div></div><div class="why"><b>Why.</b> ${w}</div>`);
    }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); st[b.dataset.k] = b.dataset.v === 'true'; draw(); }));
  }
  draw();
};

/* ---------- Ch.5: joint is not the product of its marginals (the linked valves) ---------- */
M.valves = function (el) {
  const st = { linked: true, leftOpen: false }; let prev = null; const root = h('div'); el.append(root);
  const cell = (p, inF) => `<div class="card" style="text-align:center;opacity:${inF ? 1 : .35}">${p[0] === 'open' ? '◖' : '◗'} ${p[0]} / ${p[1]}</div>`;
  function draw() {
    const v = Core.valves(st);
    const all = [['open', 'open'], ['open', 'closed'], ['closed', 'open'], ['closed', 'closed']];
    const inF = p => v.fam.some(q => q[0] === p[0] && q[1] === p[1]), inP = p => v.prod.some(q => q[0] === p[0] && q[1] === p[1]);
    const tog = (label, key, vals) => `<div class="tog"><span class="small muted" style="min-width:150px">${label}</span>${vals.map(x => `<button data-k="${key}" data-v="${x[0]}" class="${st[key] === x[0] ? 'on' : ''}">${x[1]}</button>`).join('')}</div>`;
    root.innerHTML = `<div class="board">
      ${tog('The linkage', 'linked', [[true, 'perfect: both open or both closed'], [false, 'no linkage supplied']])}
      ${tog('Evidence', 'leftOpen', [[false, 'none'], [true, 'left valve observed open']])}
      <div class="cmp"><div><div class="small muted">Joint family Γ (left / right)</div>${all.map(p => cell(p, inF(p))).join('')}</div>
      <div><div class="small muted">Product of the two marginals</div>${all.map(p => cell(p, inP(p))).join('')}</div></div>
      <p class="small" style="margin-top:.7em">Marginal fields: left ${App.fieldHTML(v.left)} · right ${App.fieldHTML(v.right)}</p>
      <p><b>“Is the left valve open and the right closed?”</b><br>over the joint family: ${v.fam.length ? App.verdict(v.joint.length === 1 ? { kind: 'determined', answer: v.joint[0] } : { kind: 'under', field: v.joint }) : '<span class="v emp">No admissible situation</span>'}<br>
      over the product of the marginals: ${App.verdict(v.product.length === 1 ? { kind: 'determined', answer: v.product[0] } : { kind: 'under', field: v.product })}</p></div>`;
    if (prev) {
      const pv = Core.valves(prev);
      root.insertAdjacentHTML('beforeend', `<div class="why"><b>Why.</b> ${st.linked !== prev.linked ? (st.linked ? 'The linkage removed the two mixed positions from the family. The product of marginals cannot see that, because each valve still can be open or closed on its own.' : 'Without a linkage supplied, all four positions are admissible, so the joint family <i>is</i> the product and the two readings agree.') : (st.leftOpen ? 'Observing the left valve open restricts the family. Over the linked family this fixes the right valve as well — an exact consequence that the product of marginals loses: it still treats the right valve as free after the observation.' : 'Retracting the observation re-admits the situations it excluded.')}</div>`);
    }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); st[b.dataset.k] = b.dataset.v === 'true'; draw(); }));
  }
  draw();
};

/* ---------- Ch.5: a chain is not a cycle ---------- */
M.ring = function (el) {
  let closed = false; const root = h('div'); el.append(root);
  function draw() {
    const r = Core.ring(closed);
    const svg = `<svg viewBox="0 0 220 120" width="100%"><g stroke="#46506a" stroke-width="2" fill="none"><line x1="40" y1="90" x2="110" y2="30"/><line x1="110" y1="30" x2="180" y2="90"/>${closed ? '<line x1="40" y1="90" x2="180" y2="90" stroke="#a4472b"/>' : '<line x1="40" y1="90" x2="180" y2="90" stroke="#ccc" stroke-dasharray="4 4"/>'}</g>
      ${[['v₀', 40, 90], ['v₁', 110, 30], ['v₂', 180, 90]].map(([t, x, y]) => `<circle cx="${x}" cy="${y}" r="15" fill="#fffdf8" stroke="#46506a" stroke-width="2"/><text class="t" x="${x}" y="${y + 4}" text-anchor="middle">${t}</text>`).join('')}
      <text class="ts" x="110" y="112" text-anchor="middle">each part is 0 or 1; joined neighbours must differ</text></svg>`;
    root.innerHTML = `<div class="board"><div class="tog"><button data-v="0" class="${!closed ? 'on' : ''}">a chain: v₀–v₁–v₂</button><button data-v="1" class="${closed ? 'on' : ''}">close it into a cycle: add v₂–v₀</button></div>${svg}
      <p><b>“Is v₀ equal to 1?”</b> ${r.adm.length ? App.verdict(r.field.length === 1 ? { kind: 'determined', answer: r.field[0] === 1 ? 'yes' : 'no' } : { kind: 'under', field: ['yes', 'no'] }) : App.verdict({ kind: 'empty' })}</p>
      <p class="small muted">Admissible assignments: ${r.adm.length ? r.adm.map(x => '(' + x.v.join(',') + ')').join(' ') : 'none — three values from {0,1} cannot pairwise differ'}</p></div>`;
    $$('button', root).forEach(b => b.addEventListener('click', () => { closed = b.dataset.v === '1'; draw(); }));
  }
  draw();
};

/* ---------- Ch.7: two searches ---------- */
M.hull = function (el) {
  const SETS = [[], ['ab'], ['bc'], ['ab', 'bc']]; const names = ['∅ (neither wire)', '{a–b}', '{b–c}', '{a–b, b–c}'];
  let on = [true, true, true, false]; const root = h('div'); el.append(root);
  const presets = [['Counterexample: ∅, {a–b}, {b–c}', [1, 1, 1, 0]], ['A whole interval (all four)', [1, 1, 1, 1]], ['Two members only: ∅ and both', [1, 0, 0, 1]], ['Just {a–b}, {a–b, b–c}', [0, 1, 0, 1]]];
  function draw() {
    const fam = SETS.filter((s, i) => on[i]); const r = Core.hull(fam);
    const edgeS = s => s.length ? '{' + s.map(e => e[0] + '–' + e[1]).join(', ') + '}' : '∅';
    root.innerHTML = `<div class="board">
      <p class="small">The wiring diagram has two uncertain wires, a–b and b–c. Pick which completions the record admits. Question (monotone: it stays true as wires are added): <b>“Is there a path from a to c?”</b></p>
      <div class="tog">${SETS.map((s, i) => `<button data-i="${i}" class="${on[i] ? 'on' : 'off'}">${names[i]}</button>`).join('')}</div>
      <div class="tog"><span class="small muted">presets</span>${presets.map((p, i) => `<button data-p="${i}">${p[0]}</button>`).join('')}</div>
      ${fam.length ? `<table class="tbl"><tr><th></th><th>the family’s own answer</th><th>what the two searches report</th></tr>
        <tr><td>Intersection ∩ = ${edgeS(r.inter)} · Union ∪ = ${edgeS(r.union)}</td><td colspan="2" class="small muted">the hull is the pair (∩, ∪)</td></tr>
        <tr><td>Is “path” possible somewhere?</td><td>${r.some ? 'yes: some member has a path' : 'no member has a path'}</td><td>search the union: ${r.hullSome ? 'path' : 'no path'} ${r.hullSome === r.some ? '<span class="tag-ok">✓ agrees</span>' : '<span class="tag-no">✗ wrong: the union has a path that no member has</span>'}</td></tr>
        <tr><td>Does “path” hold everywhere?</td><td>${r.every ? 'yes' : 'no'}</td><td>search the intersection: ${r.hullEvery ? 'path' : 'no path'} ${r.hullEvery === r.every ? '<span class="tag-ok">✓ agrees</span>' : '<span class="tag-no">✗ disagrees</span>'}</td></tr></table>
        <p>Does the family contain both its intersection and its union? <b class="${r.exact ? 'tag-ok' : 'tag-no'}">${r.exact ? 'Yes' : 'No'}</b> — so the theorem says two searches ${r.exact ? '<b>decide every monotone question</b> for this family.' : '<b>cannot be trusted</b> to decide every monotone question; here the question that exposes it is the path question' + (r.hullSome !== r.some || r.hullEvery !== r.every ? ' (it does).' : ' (this particular question happens to agree, but another monotone question would not).')}</p>` : '<p><span class="v emp">No admissible situation</span></p>'}</div>`;
    $$('button[data-i]', root).forEach(b => b.addEventListener('click', () => { on[+b.dataset.i] = !on[+b.dataset.i]; draw(); }));
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { on = presets[+b.dataset.p][1].map(Boolean); draw(); }));
  }
  draw();
};

/* ---------- Ch.7.3: inner and outer families ---------- */
M.bounds = function (el) {
  const presets = [['outer {1, 2, 3}', [1, 2, 3]], ['outer {1, 3}', [1, 3]], ['outer {1}', [1]], ['outer {2, 3} (inner not inside!)', [2, 3]]];
  let k = 0; const root = h('div'); el.append(root);
  const q = x => x % 2 ? 'yes' : 'no';
  function draw() {
    const inner = [1], outer = presets[k][1]; const b = Core.bounds(inner, outer, q);
    root.innerHTML = `<div class="board"><p class="small">Question: <b>“Is it odd?”</b> Inner family L = {1} (established, with a witness). Choose the outer family U (what is not excluded).</p>
      <div class="tog">${presets.map((p, i) => `<button data-i="${i}" class="${i === k ? 'on' : ''}">${p[0]}</button>`).join('')}</div>
      ${!b.innerInOuter ? '<p><span class="v emp">Bounds inconsistent</span> The inner family is not inside the outer one; the evaluator reports this before answering.</p>' : `
      <table class="tbl"><tr><th>inner field</th><th>outer field</th><th>what the bounds settle</th></tr><tr><td>${App.fieldHTML(b.fi)}</td><td>${App.fieldHTML(b.fo)}</td><td>${b.settled ? '<span class="v det">Settled</span> the target’s field must be ' + App.fieldHTML(b.fi) + ': determined <b>' + b.fi[0] + '</b> (the inner witness certifies the family is nonempty).' : '<span class="v und">Open</span> ' + b.fi.map(a => '<b>' + a + '</b> is possible (witnessed)').join('; ') + '; ' + b.fo.filter(a => !b.fi.includes(a)).map(a => '<b>' + a + '</b> is not excluded').join('; ') + '. Every set of answers between the two fields is the field of some family that fits the bounds.'}</td></tr></table>`}
      </div>`;
    $$('button', root).forEach(bn => bn.addEventListener('click', () => { k = +bn.dataset.i; draw(); }));
  }
  draw();
};

/* ---------- generic premise lab (supports, scope, landing) ---------- */
function labUI(el, cfg) {
  const lab = cfg.lab, n = lab.premises.length; const qi = cfg.qi || 0;
  let S = cfg.init; let prev = null; let status = cfg.statuses ? cfg.statuses.slice() : null; const root = h('div'); el.append(root);
  const STAT = ['recorded', 'justified', 'convention', 'hypothetical', 'untagged'];
  const ans = S_ => lab.verdict(S_, qi);
  const fmtW = r => r >= 0 ? cfg.fmt(lab.universe.at ? lab.universe.at(r) : lab.universe[r]) : '';
  function snapOf(S_) { const f = lab.field(S_, qi).map(x => x.a); return { adm: [...Array(0)], field: f, verdict: ans(S_), size: lab.size(S_), S: S_ }; }
  function why(pS, nS) {
    const pf = lab.field(pS, qi).map(x => x.a), nf = lab.field(nS, qi), nfa = nf.map(x => x.a);
    const added = lab.size(nS) > lab.size(pS), removed = lab.size(nS) < lab.size(pS);
    const ci = [...Array(n).keys()].filter(i => ((pS >> i) & 1) !== ((nS >> i) & 1))[0];
    const name = '“' + lab.premises[ci].name + '”';
    if (lab.size(nS) === 0) return `With ${name} accepted, no situation satisfies every accepted premise: the family is empty, which is not a vacuous certainty. Nothing is certified.`;
    const gained = nfa.filter(a => !pf.includes(a)), lost = pf.filter(a => !nfa.includes(a));
    if (added && gained.length) return `Dropping ${name} re-admits situations that it had excluded. Among them one answers <b>${esc(gained[0])}</b>: ${esc(fmtW(nf.find(x => x.a === gained[0]).witness))}. A premise can only widen the field when you remove it, and here it did.`;
    if (added) return `Dropping ${name} re-admits ${Math.round(lab.size(nS) - lab.size(pS)).toLocaleString()} situations, but every answer they give was already possible. The answer held, so this premise is not doing the work for this question on its own.`;
    if (removed && lost.length) return `Accepting ${name} excludes every situation that answered ${lost.map(a => '<b>' + esc(a) + '</b>').join(', ')}. The field shrank, which is what restriction does.`;
    if (removed) return `Accepting ${name} excluded ${Math.round(lab.size(pS) - lab.size(nS)).toLocaleString()} situations, yet each answer that was possible still has an admitted member. The field held.`;
    return 'That toggle changes no admissible situation.';
  }
  function draw(changedFrom) {
    const v = ans(S); const f = lab.field(S, qi);
    const premHTML = lab.premises.map((p, i) => {
      if (cfg.hidden && cfg.hidden.includes(i)) return '';
      const on = (S >> i) & 1;
      return `<label class="prem ${on ? '' : 'off'}" data-i="${i}"><input type="checkbox" ${on ? 'checked' : ''}><span><b>${esc(p.name)}.</b> ${esc(p.text)}</span>${status ? `<span class="st"><select data-s="${i}">${STAT.map(s => `<option ${status[i] === s ? 'selected' : ''}>${s}</option>`).join('')}</select></span>` : ''}</label>`;
    }).join('');
    let html = `<div class="board"><div class="small muted" style="margin-bottom:4px">Tick a premise to accept it; untick to delete it from the record.${cfg.variants ? '' : ''}</div>${premHTML}
      ${cfg.variants ? `<div class="tog"><span class="small muted">variant</span>${cfg.variants.map((x, i) => `<button data-var="${i}">${x.label}</button>`).join('')}</div>` : ''}
      <p style="margin:.7em 0 .2em"><b>${cfg.qtext}</b> &nbsp; ${App.verdict(v)}</p>
      ${v.kind !== 'empty' ? `<div class="small">${f.map(x => `<div style="margin:3px 0"><span class="pill">${esc(x.a)}</span> possible: <span class="muted">${esc(fmtW(x.witness))}</span></div>`).join('')}</div>` : ''}
      <p class="small muted">${Math.round(lab.size(S)).toLocaleString()} admitted situations in this finite model.</p></div>`;
    if (changedFrom != null) {
      const pv = ans(changedFrom);
      html += `<div class="diff"><div class="side"><h4>Before</h4>${App.verdict(pv)}</div><div class="side ${App.verdict(pv) !== App.verdict(v) ? 'changed' : ''}"><h4>After</h4>${App.verdict(v)}</div></div><div class="why"><b>Why.</b> ${why(changedFrom, S)}</div>`;
    }
    if (cfg.supports && v.kind === 'determined' || (cfg.supports && v.kind === 'empty')) {
      const X = cfg.X(lab, S, v); const sp = lab.supports(qi, X);
      const inside = sp.supports.filter(m => (m & ~S) === 0);
      const ess = [...Array(n).keys()].filter(i => ((S >> i) & 1) && lab.excludes(S, qi, X) && !lab.excludes(S & ~(1 << i), qi, X));
      const rel = [...Array(n).keys()].filter(i => inside.some(m => (m >> i) & 1));
      const nm = m => '{' + Core.bitsOf(m, n).map(i => lab.premises[i].name).join(', ') + '}';
      html += `<div class="board" style="margin-top:10px"><b>What the verdict rests on</b> <span class="small muted">(exclusion of ${X.map(a => '<i>' + a + '</i>').join(', ')})</span>
        <div class="small">Minimal supports among the accepted premises: ${inside.length ? inside.map(m => `<span class="pill">${esc(nm(m))}</span>`).join('') : '<i>none</i>'}</div>
        <div class="small">Essential (removing it alone reopens the answer): ${ess.length ? ess.map(i => '<b>' + esc(lab.premises[i].name) + '</b>').join(', ') : '<i>none</i>'} · Relevant (in some support): ${rel.length ? rel.map(i => esc(lab.premises[i].name)).join(', ') : '<i>none</i>'}</div>
        ${cfg.supportsNote ? `<div class="small muted" style="margin-top:4px">${cfg.supportsNote(inside, ess, rel, v)}</div>` : ''}</div>`;
    }
    if (status && v.kind === 'determined') {
      const rep = Core.scopeReport(lab, qi, status, S);
      const lab_ = { allWarranted: 'All premises warranted', warrantedSuffice: 'Warranted premises suffice', restsOnAdded: 'Rests on added supply', dependsUntagged: 'Depends on untagged premises' }[rep.kind];
      const vt = x => App.verdict(x).replace(/<\/span>/g, ' ').replace(/<[^>]+>/g, '').replace(/\s+/g, ' ').trim();
      const detail = rep.kind === 'allWarranted' ? 'Every accepted premise carries a recorded or justified status.' : rep.kind === 'warrantedSuffice' ? 'The question with only its warranted premises receives the same answer.' : rep.kind === 'restsOnAdded' ? 'Keeping the warranted and untagged premises but removing every added one (convention, hypothetical) gives a different answer: ' + vt(rep.vWU) + '.' : 'The warranted premises alone give a different answer (' + vt(rep.vW) + '); warranted plus untagged give this one, so the dependence turns on a status nobody supplied.';
      html += `<div class="board" style="margin-top:10px"><b>Scope report</b> <span class="v ${rep.kind === 'allWarranted' || rep.kind === 'warrantedSuffice' ? 'det' : 'und'}">${lab_}</span><div class="small">${detail}</div>
        ${rep.singles.length ? '<div class="small" style="margin-top:4px">Removing one non-warranted premise alone: ' + rep.singles.filter(s => !(cfg.hidden && cfg.hidden.includes(s.i))).map(s => `${esc(lab.premises[s.i].name)} → ${s.changes ? '<b>the answer changes</b> (' + vt(s.v) + ')' : 'the answer stays'}`).join(' · ') + '</div>' : ''}</div>`;
    }
    root.innerHTML = html;
    $$('label.prem', root).forEach(lb => lb.addEventListener('click', e => { if (e.target.tagName === 'SELECT' || e.target.tagName === 'OPTION') return; e.preventDefault(); const i = +lb.dataset.i; const pS = S; S = S ^ (1 << i); prev = pS; draw(pS); }));
    $$('select[data-s]', root).forEach(sel => sel.addEventListener('change', () => { status[+sel.dataset.s] = sel.value; draw(null); }));
    $$('button[data-var]', root).forEach(b => b.addEventListener('click', () => { const pS = S; S = cfg.variants[+b.dataset.var].mask; draw(pS); }));
  }
  draw(null);
}
App.labUI = labUI;

/* ---------- supports: three small examples ---------- */
M.supports = function (el) {
  const ex = {
    alt: { title: 'Alternatives', blurb: 'Three valves might be the stuck one: 0, 1 or 2. Two sources each say “not valve 2”; a third says “not valve 0”.',
      lab: Core.makeLab([0, 1, 2], [{ name: 'Source X', text: 'It is not valve 2.', pred: x => x !== 2 }, { name: 'Source Y', text: 'It is not valve 2.', pred: x => x !== 2 }, { name: 'Source Z', text: 'It is not valve 0.', pred: x => x !== 0 }], [{ id: 'is2', answers: ['yes', 'no'], f: x => x === 2 ? 'yes' : 'no' }]),
      qtext: 'Is it valve 2?', fmt: x => 'it is valve ' + x, note: (ins, ess) => ins.length === 2 ? 'Two alternative supports, {X} and {Y}. Neither premise is essential — remove X and Y still excludes — yet remove both and the exclusion is lost. “Removing a member changes the verdict” is true of a support, not of the catalogue. Source Z lies in no support: it can be dropped without cost.' : '' },
    syn: { title: 'Synergy', blurb: 'Two valves, left and right. One report says “right open ⇒ left open”; another says “left open ⇒ right open”. Question: are they in different positions?',
      lab: Core.makeLab([['open', 'open'], ['open', 'closed'], ['closed', 'open'], ['closed', 'closed']], [{ name: 'Report 1', text: 'If the right valve is open, so is the left.', pred: p => p[1] !== 'open' || p[0] === 'open' }, { name: 'Report 2', text: 'If the left valve is open, so is the right.', pred: p => p[0] !== 'open' || p[1] === 'open' }], [{ id: 'diff', answers: ['yes', 'no'], f: p => p[0] !== p[1] ? 'yes' : 'no' }]),
      qtext: 'Are the valves in different positions?', fmt: p => 'left ' + p[0] + ', right ' + p[1], note: (ins, ess) => ins.length === 1 && ins[0] === 3 ? 'One support, both reports: each is essential, yet neither excludes “different” alone. Together they are the linkage of the valve pair.' : '' },
    conf: { title: 'Emptiness', blurb: 'Two reports flatly disagree about which valve it is: “it is valve 0” and “it is valve 1”.',
      lab: Core.makeLab([0, 1, 2], [{ name: 'Report P', text: 'It is valve 0.', pred: x => x === 0 }, { name: 'Report Q', text: 'It is valve 1.', pred: x => x === 1 }], [{ id: 'is2', answers: ['yes', 'no'], f: x => x === 2 ? 'yes' : 'no' }]),
      qtext: 'Is it valve 2?', fmt: x => 'it is valve ' + x, note: () => 'Together, P and Q exclude every answer. A support of that exclusion must not be read as proof that the answer is <i>no</i>: a determination needs a member of the family, and there is none. Drop P or Q and the verdict returns to determined <i>no</i> with a witness.' },
  };
  const tabs = h('div', { class: 'tog' }); const holder = h('div'); el.append(tabs, holder);
  function show(k) {
    $$('button', tabs).forEach(b => b.classList.toggle('on', b.dataset.k === k)); holder.innerHTML = ''; const e = ex[k];
    holder.append(h('p', { class: 'small', html: e.blurb }));
    labUI(holder, { lab: e.lab, qi: 0, init: e.lab.full, qtext: e.qtext, fmt: e.fmt, supports: true, X: (lab, S, v) => v.kind === 'determined' ? lab.questions[0].answers.filter(a => a !== v.answer) : lab.questions[0].answers, supportsNote: e.note });
  }
  Object.keys(ex).forEach(k => tabs.append(h('button', { 'data-k': k, html: ex[k].title, onclick: () => show(k) })));
  show('alt');
};

/* ---------- scope statuses on the three-pipe example ---------- */
M.scope = function (el) {
  const U = ['A', 'B', 'C', 'other'].map(loc => ({ loc }));
  const lab = Core.makeLab(U, [{ name: 'A is dry', text: 'The inspector looked: pipe A shows no wetness.', pred: r => r.loc !== 'A' }, { name: 'B is dry', text: 'The inspector looked: pipe B shows no wetness.', pred: r => r.loc !== 'B' }, { name: 'Closure', text: 'The leak is in one of A, B, C and nowhere else.', pred: r => r.loc !== 'other' }], [{ id: 'inC', answers: ['yes', 'no'], f: r => r.loc === 'C' ? 'yes' : 'no' }]);
  labUI(el, { lab, qi: 0, init: 7, qtext: 'Is the leak in pipe C?', fmt: r => 'the leak is in ' + (r.loc === 'other' ? 'some pipe outside the list' : 'pipe ' + r.loc), statuses: ['recorded', 'recorded', 'convention'], supports: true, X: (l, S, v) => ['no'], supportsNote: () => 'Change the closure’s status and watch the report change; the answer does not.' });
};

/* ---------- Ch.14: a missing meaning is not a value ---------- */
M.adequacy = function (el) {
  const st = { T: true, form: 'plain' }; let prev = null; const root = h('div'); el.append(root);
  function draw() {
    const a = Core.adequacy(st);
    const tog = (label, key, vals) => `<div class="tog"><span class="small muted" style="min-width:170px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${String(st[key]) === String(v[0]) ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
    const field = f => App.fieldHTML(f);
    root.innerHTML = `<div class="board">
      <p class="small">One pipe; the question is <b>“Is it leaking?”</b> The constraint uses two domain words. <b>S</b>’s contract is open (any reading from false to true is faithful). <b>T</b>’s contract pins it to <b>true</b>: no faithful reading says false.</p>
      ${tog('How the constraint is written', 'form', [['plain', 'S ∨ T'], ['idle', 'S ∨ (T ∨ ¬T)']])}
      ${tog('The meaning supplied for T', 'T', [[true, 'T = true (within contract)'], [false, 'T = false (outside contract)']])}
      <table class="tbl"><tr><th>instance</th><th>needed? (essential at some member)</th></tr><tr><td>S</td><td>${a.essential.S ? 'yes' : 'no'}</td></tr><tr><td>T</td><td>${a.essential.T ? 'yes' : 'no'}</td></tr></table>
      <p><b>The supplied reading’s own verdict:</b> ${a.suppliedField.length === 1 ? App.verdict({ kind: 'determined', answer: a.suppliedField[0] }) : App.verdict({ kind: 'under', field: a.suppliedField })}</p>
      <p><b>What the procedure does:</b> ${a.status === 'refused' ? `<span class="v ref">Refused: unfaithful</span> The supplied meaning for <b>${a.culprits.join(', ')}</b> lies outside its contract where it is needed, so the supplied verdict is not entitled to be called the answer.` : a.status === 'adequate' ? `<span class="v det">Adequate</span> Every completion-relative reading within the contracts gives the same field, ${field(a.faithfulField)}, and the supplied verdict is that field.` : '<span class="v emp">Unresolved</span>'}</p>
      <p class="small muted">Every faithful reading — one that keeps T true — gives ${field(a.faithfulField)}. Possible answers ${field(a.possible)}; forced ${field(a.forced)}; invariant: ${a.invariant ? 'yes (every possible answer is forced)' : 'no'}.</p></div>`;
    if (prev) { const pa = Core.adequacy(prev); root.insertAdjacentHTML('beforeend', `<div class="diff"><div class="side"><h4>Before</h4>${pa.status}; supplied ${App.fieldHTML(pa.suppliedField)}</div><div class="side ${pa.status !== a.status ? 'changed' : ''}"><h4>After</h4>${a.status}; supplied ${App.fieldHTML(a.suppliedField)}</div></div><div class="why"><b>Why.</b> ${st.form === 'idle' ? 'Written as S ∨ (T ∨ ¬T), the constraint holds under every reading of both words, so neither is needed at any member: no meaning is demanded and nothing can be unfaithful. The two lists are <i>equivalent</i> only where T is read within its contract; the idle form is a different constraint on the unfaithful reading, which is why the procedure treats them differently exactly there.' : st.T ? 'T is read as its contract demands, so the supplied reading is faithful and the verdict equals every faithful reading’s.' : 'Supplying T = false makes the constraint S ∨ T hold only when the pipe leaks (S is read as the attribute). That filters out the non-leaking situation and manufactures <b>determined yes</b>. The meaning lies outside T’s contract, so this is not an answer: it is an artifact of the supply.'}</div>`); }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); const v = b.dataset.v; st[b.dataset.k] = v === 'true' ? true : v === 'false' ? false : v; draw(); }));
  }
  draw();
};

/* ---------- Ch.13: partial presentations and the sandwich ---------- */
M.sandwich = function (el, d) {
  const st = { cOpen: d.open === '1', closedDucts: false, scopeKnown: false, direct: 'none', len: 2 }; let prev = null; const root = h('div'); el.append(root);
  const PRE = [
    ['1 · the chase is a point', { cOpen: false, closedDucts: false, scopeKnown: false, direct: 'none', len: 2 }],
    ['2 · the chase is an undecomposed interior', { cOpen: true, closedDucts: false, scopeKnown: false, direct: 'none', len: 2 }],
    ['3 · claim the ducts’ boundaries closed', { cOpen: true, closedDucts: true, scopeKnown: false, direct: 'none', len: 2 }],
    ['4 · declare the crossings in scope', { cOpen: true, closedDucts: true, scopeKnown: true, direct: 'none', len: 2 }],
  ];
  function svg(r) {
    const box = (x, y, w, hh, t, o) => `<rect x="${x}" y="${y}" width="${w}" height="${hh}" rx="8" fill="${o.fill || '#fffdf8'}" stroke="${o.stroke || '#46506a'}" stroke-width="${o.sw || 1.6}" ${o.dash ? 'stroke-dasharray="6 4"' : ''}/><text class="t" x="${x + w / 2}" y="${y + 17}" text-anchor="middle">${t}</text>`;
    const arrow = (x1, y1, x2, y2, c, dash) => `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="${c || '#27476e'}" stroke-width="2" ${dash ? 'stroke-dasharray="5 4"' : ''} marker-end="url(#ah)"/>`;
    const R = box(10, 50, 120, 54, 'return duct R', { sw: st.closedDucts ? 3.5 : 1.6, stroke: st.closedDucts ? '#a4472b' : '#46506a' });
    const P = box(330, 50, 120, 54, 'supply plenum P', { sw: st.closedDucts ? 3.5 : 1.6, stroke: st.closedDucts ? '#a4472b' : '#46506a' });
    const C = box(170, 30, 120, 94, st.cOpen ? 'chase behind panel' : 'chase (a point)', { dash: st.cOpen, fill: st.cOpen ? '#f3efe2' : '#fffdf8' });
    const leaves = st.cOpen ? '<text class="ts" x="230" y="70" text-anchor="middle">open interior:</text><text class="ts" x="230" y="84" text-anchor="middle">any number of</text><text class="ts" x="230" y="98" text-anchor="middle">undeclared leaves</text>' : '<circle cx="230" cy="86" r="6" fill="#46506a"/><text class="ts" x="230" y="108" text-anchor="middle">exactly one leaf</text>';
    const known = (a, b, y) => arrow(a, y, b, y, st.scopeKnown || !st.closedDucts ? '#2f6b4a' : '#9a2f3b');
    const dir = st.direct === 'possible' ? `<path d="M 70 50 C 70 6, 390 6, 390 50" fill="none" stroke="#27476e" stroke-width="2" stroke-dasharray="5 4" marker-end="url(#ah)"/><text class="ts" x="230" y="12" text-anchor="middle">R→P declared possible</text>` : st.direct === 'excluded' ? `<path d="M 70 50 C 70 6, 390 6, 390 50" fill="none" stroke="#9a2f3b" stroke-width="2" stroke-dasharray="2 4"/><text class="ts" x="230" y="12" text-anchor="middle">R→P excluded</text>` : '';
    return `<svg viewBox="0 0 460 150" width="100%"><defs><marker id="ah" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M0,0 L8,4 L0,8 z" fill="#27476e"/></marker></defs>${dir}${R}${C}${P}${leaves}${known(130, 170, 78)}${known(290, 330, 78)}<text class="ts" x="150" y="70" text-anchor="middle">known</text><text class="ts" x="310" y="70" text-anchor="middle">known</text></svg>`;
  }
  function gsvg(r) {
    if (!r.top) return '';
    const node = (x, y, t, c) => `<circle cx="${x}" cy="${y}" r="11" fill="${c || '#fffdf8'}" stroke="#46506a" stroke-width="1.6"/><text class="ts" x="${x}" y="${y + 4}" text-anchor="middle" style="fill:#1c2230">${t}</text>`;
    const e = (a, b) => `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="#27476e" stroke-width="1.8" marker-end="url(#ah2)"/>`;
    const defs = '<defs><marker id="ah2" markerWidth="7" markerHeight="7" refX="12" refY="3.5" orient="auto"><path d="M0,0 L7,3.5 L0,7 z" fill="#27476e"/></marker></defs>';
    const pos = { R: [30, 40], C: [110, 40], P: [190, 40], H: [110, 10] };
    let top = defs; const seen = new Set();
    for (const a in r.top.adj) for (const b of r.top.adj[a]) { if (a === 'H' || b === 'H' || !((a === 'C' && b === 'R') || (a === 'P') || (a === 'C' && b === 'H'))) { /* draw route-relevant edges only */ } if (['R>C', 'C>P', 'R>P', 'R>H', 'H>P'].includes(a + '>' + b)) top += e(a === 'R' && b === 'P' ? [30, 52] : pos[a], a === 'R' && b === 'P' ? [190, 52] : pos[b]); }
    top += Object.entries(pos).filter(([k]) => k !== 'H' || ['R>H', 'H>P'].some(x => r.top.adj[x[0]] && r.top.adj[x[0]].includes(x[2]))).map(([k, p]) => node(p[0], p[1], k === 'H' ? 'out' : k)).join('');
    let bot = defs;
    if (st.cOpen) { bot += e([30, 30], [100, 14]) + e([120, 66], [190, 30]) + node(30, 30, 'R') + node(110, 14, 'C₁') + node(110, 66, 'C₂') + node(190, 30, 'P'); }
    else bot += e([30, 40], [100, 40]) + e([120, 40], [190, 40]) + node(30, 40, 'R') + node(110, 40, 'C') + node(190, 40, 'P');
    return `<div class="cmp"><div><div class="small muted">Top completion (every licensed connection; one leaf per holder)</div><svg viewBox="0 0 220 80" width="100%">${top}</svg></div>
      <div><div class="small muted">Bottom completion (only what the known connections force)</div><svg viewBox="0 0 220 80" width="100%">${bot}</svg></div></div>`;
  }
  function draw() {
    const r = Core.presentation(st); const tog = (label, key, vals) => `<div class="tog"><span class="small muted" style="min-width:150px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${String(st[key]) === String(v[0]) ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
    const verdictH = r.verdict === 'empty' ? App.verdict({ kind: 'empty' }) : r.verdict === 'under' ? App.verdict({ kind: 'under', field: r.field }) : App.verdict({ kind: 'determined', answer: r.field[0] });
    root.innerHTML = `<div class="board">
      <div class="tog"><span class="small muted">story</span>${PRE.map((p, i) => `<button data-pre="${i}">${p[0]}</button>`).join('')}</div>
      ${svg(r)}
      ${tog('Chase', 'cOpen', [[false, 'a point'], [true, 'open interior']])}
      ${tog('Ducts R and P', 'closedDucts', [[false, 'boundaries open'], [true, 'boundaries claimed closed']])}
      ${st.closedDucts ? tog('Crossings declared in scope', 'scopeKnown', [[false, 'no'], [true, 'yes (“possible”)']]) : ''}
      ${tog('A direct R→P duct', 'direct', [['none', 'not mentioned'], ['possible', 'declared possible'], ['excluded', 'excluded']])}
      ${tog('Question', 'len', [[1, 'Does R reach P in 1 connection?'], [2, 'Does R reach P within 2?']])}
      ${r.consistent ? gsvg(r) : '<p class="fb bad">The known connections cross a boundary claimed closed, and no “possible” declaration covers them. <b>Evidence grants no permission</b>: no completion exists.</p>'}
      <p><b>Verdict over every completion:</b> ${verdictH}
      ${r.consistent ? `<span class="small muted"> · yes is possible iff the route holds in the top (${r.topYes ? 'it does' : 'it does not'}); no is possible iff it fails in the bottom (${r.botYes ? 'it holds there' : 'it fails there'}).</span>` : ''}</p>
      <p class="small muted"><label><input type="checkbox" id="bf"> Check against brute force: ${r.consistent ? 'every completion with up to 3 leaves in an open chase and 0–1 outside leaves gives ' + App.fieldHTML(r.brute) + (r.brute.slice().sort().join() === r.field.slice().sort().join() ? ' — the same field.' : ' — MISMATCH') : 'no completion exists'}</label></p></div>`;
    $$('#bf', root).forEach(c => c.parentElement.parentElement.querySelectorAll('label').forEach(() => 0));
    if (prev && d.diff !== '0') { const pr = Core.presentation(prev); const pv = pr.verdict + ':' + (pr.field || []).join(); const nv = r.verdict + ':' + (r.field || []).join();
      let why = 'No change in the verdict.';
      if (pv !== nv) {
        if (!r.consistent) why = 'A known connection now crosses a closed boundary that no declaration of scope covers. Scope is not evidence, and evidence grants no permission, so the presentation has no completion: not “open”, but <b>no admissible situation</b>.';
        else if (!pr.consistent) why = 'The crossings are now licensed, so completions exist again.';
        else if (st.cOpen !== prev.cOpen) why = st.cOpen ? 'An undecomposed interior is open, not empty. The known connection from R lands on <i>some</i> leaf of the chase and the one to P leaves from <i>some</i> leaf — in the bottom completion they are different leaves, so the two steps do not compose. The top completion has one leaf, where they do. The two evaluations disagree, so the question is open.' : 'Declaring the chase a point gives it exactly one leaf. Both known connections then touch the same leaf, and the two steps compose in <i>every</i> completion.';
        else why = 'The change alters which connections are licensed, moving the top, the bottom, or both.';
      }
      root.insertAdjacentHTML('beforeend', `<div class="diff"><div class="side"><h4>Before</h4>${pr.verdict === 'empty' ? App.verdict({ kind: 'empty' }) : pr.verdict === 'under' ? App.verdict({ kind: 'under', field: pr.field }) : App.verdict({ kind: 'determined', answer: pr.field[0] })}</div><div class="side ${pv !== nv ? 'changed' : ''}"><h4>After</h4>${verdictH}</div></div><div class="why"><b>Why.</b> ${why}</div>`); }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); const v = b.dataset.v; st[b.dataset.k] = v === 'true' ? true : v === 'false' ? false : (b.dataset.k === 'len' ? +v : v); draw(); }));
    $$('button[data-pre]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); Object.assign(st, PRE[+b.dataset.pre][1]); draw(); }));
  }
  draw();
};

/* ---------- Ch.15: what counts as an answer ---------- */
M.sorting = function (el) {
  const items = [
    ['The family is empty: no admissible situation', 'family', 'A fact about the family: the record is inconsistent. Nothing is certified.'],
    ['Determined <i>inapplicable</i>', 'answer', 'An answer value: situations where the presupposition fails all answer it. It is not a <i>no</i>.'],
    ['“Out of scope: the drain line is not declared”', 'procedure', 'A refusal. It says nothing about the family: the same refusal is sound for a determined family and an open one.'],
    ['The search met its allowance', 'procedure', 'An exhausted search is a refusal of the resource kind. Reporting it as underdetermined would break the contract.'],
    ['“Yes, if anything is admissible,” from evaluating a superset', 'procedure', 'A one-sided answer. It cannot be upgraded to a verdict, because on an empty family the superset’s answer is wrong.'],
    ['Underdetermined: possible answers {yes, no}', 'answer', 'A verdict about the family: two members answer differently, each realized.'],
  ];
  const kinds = [['family', 'a fact about the family'], ['answer', 'an answer (a verdict value)'], ['procedure', 'a fact about the procedure']];
  const root = h('div', { class: 'board' }); el.append(root);
  items.forEach((it, i) => {
    const row = h('div', { style: 'margin:8px 0' }, h('div', { html: `<b>${it[0]}</b>` }));
    const tog = h('div', { class: 'tog' }); const fb = h('div', { class: 'fb hide' });
    kinds.forEach(k => tog.append(h('button', { html: k[1], onclick: () => { $$('button', tog).forEach(b => b.disabled = true); fb.classList.remove('hide'); const ok = k[0] === it[1]; fb.className = 'fb ' + (ok ? 'good' : 'bad'); fb.innerHTML = (ok ? '<b>Yes.</b> ' : '<b>No.</b> ') + it[2]; } })));
    row.append(tog, fb); root.append(row);
  });
};
})();

