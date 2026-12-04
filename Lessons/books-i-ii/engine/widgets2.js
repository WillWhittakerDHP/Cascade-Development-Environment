/* Book II widgets */
(function () {
'use strict';
const App = window.App, Core = window.Core, h = App.h, esc = App.esc, $ = App.$, $$ = App.$$, M = App.mounts;
const tog = (label, key, st, vals, w) => `<div class="tog"><span class="small muted" style="min-width:${w || 150}px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${String(st[key]) === String(v[0]) ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
const parse = v => v === 'true' ? true : v === 'false' ? false : v;

/* ---------- the gap Book I left: a supplier gives the words their meaning ---------- */
M.supplier = function (el) {
  const presets = [['Supplier 1', { A: 1, B: 0 }], ['Supplier 2', { A: 1, B: 1 }], ['Supplier 3', { A: 0, B: 0 }]];
  const st = { A: 1, B: 0 }; let prev = null; const root = h('div'); el.append(root);
  const verd = s => { const f = [...new Set(['A', 'B'].map(b => s[b] ? 'yes' : 'no'))].sort().reverse(); return f.length === 1 ? { kind: 'determined', answer: f[0] } : { kind: 'under', field: f }; };
  function draw() {
    root.innerHTML = `<div class="board"><p class="small">The record is fixed: <b>“the leaking pipe”</b> denotes pipe A or pipe B (strict report: it leaks). The question is <b>“Does the leaking pipe reach the furnace within two connections?”</b> “Reaches” is not defined by the record. A <i>supplier</i> says, for each candidate bearer, whether the relation holds.</p>
      <div class="tog"><span class="small muted">choose a supplier</span>${presets.map((p, i) => `<button data-p="${i}" class="${st.A === p[1].A && st.B === p[1].B ? 'on' : ''}">${p[0]}: A ${p[1].A ? 'reaches' : 'does not reach'}, B ${p[1].B ? 'reaches' : 'does not'}</button>`).join('')}</div>
      <p><b>Answer over the family:</b> ${App.verdict(verd(st))}</p></div>`;
    if (prev) root.insertAdjacentHTML('beforeend', `<div class="diff"><div class="side"><h4>Before</h4>${App.verdict(verd(prev))}</div><div class="side ${App.verdict(verd(prev)) !== App.verdict(verd(st)) ? 'changed' : ''}"><h4>After</h4>${App.verdict(verd(st))}</div></div><div class="why"><b>Why.</b> The record, the candidates and the policy did not change. Only the supplier did. Book I proves that the answer reads the supplier at the keys the question mentions and nowhere else; it does not say which supplier is faithful to the house. That is what Book II sets out to supply.</div>`);
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); Object.assign(st, presets[+b.dataset.p][1]); draw(); }));
  }
  draw();
};

/* ---------- incidence: four things “share” runs together ---------- */
M.incidence = function (el) {
  const W = ['W1', 'W2', 'W3', 'W4'], Pp = ['a', 'b', 'c', 'd'];
  const inc = { W1: new Set(['a', 'b']), W2: new Set(['b', 'c']), W3: new Set(['c', 'd']), W4: new Set() };
  const root = h('div'); el.append(root);
  function draw() {
    const ov = (x, y) => [...inc[x]].some(p => inc[y].has(p));
    const pairs = []; for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) pairs.push([W[i], W[j]]);
    const overl = pairs.filter(([x, y]) => ov(x, y));
    const same = pairs.filter(([x, y]) => [...inc[x]].sort().join() === [...inc[y]].sort().join());
    // connected through chains of overlaps (inhabited wholes)
    const comp = {}; W.forEach(w => comp[w] = w); const find = w => comp[w] === w ? w : (comp[w] = find(comp[w]));
    overl.forEach(([x, y]) => comp[find(x)] = find(y));
    const groups = {}; W.filter(w => inc[w].size).forEach(w => (groups[find(w)] = groups[find(w)] || []).push(w));
    root.innerHTML = `<div class="board"><p class="small">Click a cell to say that a participant takes part in a whole.</p>
      <table class="tbl"><tr><th></th>${Pp.map(p => `<th class="c">${p}</th>`).join('')}</tr>${W.map(w => `<tr><th>${w}</th>${Pp.map(p => `<td class="c" data-w="${w}" data-p="${p}" style="cursor:pointer;background:${inc[w].has(p) ? '#dfe9f6' : '#fff'}">${inc[w].has(p) ? '●' : ''}</td>`).join('')}</tr>`).join('')}</table>
      <table class="tbl" style="margin-top:8px"><tr><th>overlap (some participant of both)</th><td>${overl.length ? overl.map(p => p.join('∩')).join(', ') : 'none'}</td></tr>
      <tr><th>connected through chains of overlaps</th><td>${Object.values(groups).map(g => '{' + g.join(', ') + '}').join(' ') || 'none'}</td></tr>
      <tr><th>same contents</th><td>${same.length ? same.map(p => p.join(' = ')).join(', ') : 'none'}</td></tr>
      <tr><th>“same whole?” answerable from contents alone</th><td>${same.length ? '<span class="tag-no">no</span>: a pair with the same contents (' + same[0].join(', ') + ') may still be two wholes.' : '<span class="tag-ok">yes, here</span>: no two wholes share contents, so contents separate them (the incidence is extensional).'}</td></tr></table>
      <p class="small muted">Try: remove every dot in W3’s row. W3 and W4 now have the same (empty) contents. Overlap questions cannot tell them apart; neither can any question that reads only contents.</p></div>`;
    $$('td[data-w]', root).forEach(td => td.addEventListener('click', () => { const s = inc[td.dataset.w]; s.has(td.dataset.p) ? s.delete(td.dataset.p) : s.add(td.dataset.p); draw(); }));
  }
  draw();
};

/* ---------- constituent vs member in the heater ---------- */
M.heater = function (el) {
  const st = { mode: 'collapsed', ventEmpty: false }; let prev = null; const root = h('div'); el.append(root);
  const N = { g: 'Gas', e: 'Electric', a: 'Atmospheric', p: 'Power-vented' };
  function draw() {
    const r = Core.heater(st);
    const svg = `<svg viewBox="0 0 330 120" width="100%"><rect x="6" y="6" width="318" height="108" rx="10" fill="#fffdf8" stroke="#46506a" stroke-width="2"/><text class="t" x="165" y="24" text-anchor="middle" style="font-weight:700">heater</text>
      ${st.mode === 'orthogonal' ? '<line x1="165" y1="32" x2="165" y2="108" stroke="#a4472b" stroke-width="2" stroke-dasharray="6 4"/>' : ''}
      <rect x="18" y="38" width="${st.mode === 'orthogonal' ? 134 : 294}" height="66" rx="8" fill="#eef3ec" stroke="#46506a"/><text class="ts" x="${st.mode === 'orthogonal' ? 85 : 165}" y="52" text-anchor="middle">${st.mode === 'orthogonal' ? 'component: Fuel' : 'one component: everything'}</text>
      <text class="t" x="${st.mode === 'orthogonal' ? 55 : 60}" y="86" text-anchor="middle">Gas</text><text class="t" x="${st.mode === 'orthogonal' ? 115 : 130}" y="86" text-anchor="middle">Electric</text>
      ${st.mode === 'orthogonal' ? `<rect x="178" y="38" width="134" height="66" rx="8" fill="${st.ventEmpty ? '#f7e3e5' : '#eef3ec'}" stroke="#46506a"/><text class="ts" x="245" y="52" text-anchor="middle">component: Vent</text>${st.ventEmpty ? '<text class="t" x="245" y="86" text-anchor="middle">(empty)</text>' : '<text class="t" x="212" y="86" text-anchor="middle">Atmos.</text><text class="t" x="276" y="86" text-anchor="middle">Power</text>'}` : `<text class="t" x="200" y="86" text-anchor="middle">Atmospheric</text><text class="t" x="270" y="86" text-anchor="middle">Power-vented</text>`}</svg>`;
    root.innerHTML = `<div class="board">${tog('Heater drawn as', 'mode', st, [['collapsed', 'one component (a union)'], ['orthogonal', 'two orthogonal components']])}${st.mode === 'orthogonal' ? tog('The Vent component', 'ventEmpty', st, [[false, 'has its bearers'], [true, 'is empty']]) : ''}
      ${svg}
      <table class="tbl"><tr><th>question</th><th>answer</th></tr>
      <tr><td>Is <b>Gas</b> a constituent of the heater? <span class="small muted">(placed at an atomic blob at or below it)</span></td><td>${r.constituents.includes('g') ? '<span class="tag-ok">yes</span>' : 'no'} — in every drawing</td></tr>
      <tr><td>Is <b>Gas</b> a member of the heater? <span class="small muted">(an element of its meaning)</span></td><td>${r.isMember('g') ? '<span class="tag-ok">yes</span>' : '<span class="tag-no">no</span>'}</td></tr>
      <tr><td>What does the heater mean?</td><td>${r.meaning.length ? r.meaning.map(t => '(' + t.map(x => N[x]).join(', ') + ')').join(' ') : '<b>nothing at all</b>: a product with an empty factor is empty'}</td></tr></table></div>`;
    if (prev) { const pr = Core.heater(prev); root.insertAdjacentHTML('beforeend', `<div class="why"><b>Why.</b> ${st.mode !== prev.mode ? (st.mode === 'orthogonal' ? 'Partitioning turns the meaning into <i>tuples</i> with one entry per component, and no bearer is a tuple. Constituency reads only the nesting and the placement, so it is blind to the partition; membership is not.' : 'With one component the meaning is the union of the sub-blobs’ meanings, so each placed bearer is an element of it again: membership coincides with constituency when no blob is partitioned.') : (st.ventEmpty ? 'An empty component empties the whole product, however unrelated the other components are. Gas is still a constituent: the placement did not change.' : 'Restoring the Vent bearers restores the configurations.')}</div>`); }
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { prev = Object.assign({}, st); st[b.dataset.k] = parse(b.dataset.v); draw(); }));
  }
  draw();
};

/* ---------- four lifts of a relation between wholes ---------- */
M.lifts = function (el) {
  const A = ['a1', 'a2'], B = ['b1', 'b2']; let R = new Set(['a1|b1', 'a2|b1']);
  const presets = [['both attached to b1', ['a1|b1', 'a2|b1']], ['every pair', ['a1|b1', 'a1|b2', 'a2|b1', 'a2|b2']], ['one wire', ['a1|b1']], ['a clean pairing', ['a1|b1', 'a2|b2']]];
  const root = h('div'); el.append(root);
  function draw() {
    const L = Core.lifts(A, B, R); const yn = x => x ? '<span class="tag-ok">holds</span>' : '<span class="tag-no">fails</span>';
    root.innerHTML = `<div class="board"><p class="small">Zone A holds rooms a1, a2; zone B holds rooms b1, b2. The record says “zone A is attached to zone B.” Draw which rooms are actually attached.</p>
      <div class="tog">${A.map(a => B.map(b => `<button data-e="${a}|${b}" class="${R.has(a + '|' + b) ? 'on' : ''}">${a} — ${b}</button>`).join('')).join('')}</div>
      <div class="tog"><span class="small muted">presets</span>${presets.map((p, i) => `<button data-p="${i}">${p[0]}</button>`).join('')}</div>
      <table class="tbl"><tr><th>reading of “attached”</th><th>says</th><th></th></tr>
      <tr><td>some pair</td><td>some room of A is attached to some room of B</td><td>${yn(L.some)}</td></tr>
      <tr><td>every pair</td><td>every room of A is attached to every room of B</td><td>${yn(L.every)}</td></tr>
      <tr><td>coverage</td><td>each room of A is attached to some room of B</td><td>${yn(L.cov)}</td></tr>
      <tr><td>matching (Hall)</td><td>distinct partners: an injective assignment of related rooms</td><td>${yn(L.matching)}</td></tr></table>
      <p class="small muted">The record alone says none of these. Which lift “attached to” means is a supplied reading.</p></div>`;
    $$('button[data-e]', root).forEach(b => b.addEventListener('click', () => { R.has(b.dataset.e) ? R.delete(b.dataset.e) : R.add(b.dataset.e); draw(); }));
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { R = new Set(presets[+b.dataset.p][1]); draw(); }));
  }
  draw();
};

/* ---------- perspectives, cells, possibility ---------- */
M.cells = function (el) {
  const FU = ['Gas', 'Electric'], VE = ['Atmospheric', 'Power-vented'];
  const bearers = [{ id: 1, f: 0, v: 0 }, { id: 2, f: 1, v: 1 }, { id: 3, f: 0, v: 1 }];
  const root = h('div'); el.append(root); let tab = 'cells'; let rule = false;
  function cellsPane() {
    const sigs = {}; bearers.forEach(b => { const k = (b.f >= 0 ? FU[b.f] : '—') + ' & ' + (b.v >= 0 ? VE[b.v] : '—'); (sigs[k] = sigs[k] || []).push(b.id); });
    const missing = []; for (let f = 0; f < 2; f++) for (let v = 0; v < 2; v++) { const k = FU[f] + ' & ' + VE[v]; if (!sigs[k]) missing.push(k); }
    return `<p class="small">Each bearer is classified twice: by fuel and by venting. Change a classification and watch the cell organization.</p>
      <table class="tbl"><tr><th>bearer</th><th>fuel</th><th>venting</th></tr>${bearers.map((b, i) => `<tr><td>${b.id}</td><td><select data-i="${i}" data-w="f">${FU.map((x, j) => `<option value="${j}" ${b.f === j ? 'selected' : ''}>${x}</option>`).join('')}<option value="-1" ${b.f === -1 ? 'selected' : ''}>(no class)</option></select></td><td><select data-i="${i}" data-w="v">${VE.map((x, j) => `<option value="${j}" ${b.v === j ? 'selected' : ''}>${x}</option>`).join('')}<option value="-1" ${b.v === -1 ? 'selected' : ''}>(no class)</option></select></td></tr>`).join('')}</table>
      <p><b>Cells that exist</b> (a combination some bearer actually has): ${Object.entries(sigs).map(([k, v]) => `<span class="pill">${k} ← bearer ${v.join(', ')}</span>`).join('')}</p>
      <p class="small">Combinations <b>not</b> invented: ${missing.length ? missing.map(m => `<span class="pill">${m}</span>`).join('') : 'none missing here'}. A cell is placed below a class only if some bearer is in both; two classes share no cell otherwise. That is not the same as saying the combination is impossible.</p>`;
  }
  function possPane() {
    const sigs = ['000', '001', '010', '011', '100', '101', '110', '111'];
    const realized = new Set(['110', '011']); const allowed = s => (s.split('').reduce((a, c) => a + +c, 0) % 2) === 0;
    const status = s => realized.has(s) ? ['realized', 'det'] : rule ? (allowed(s) ? ['allowed, not yet realized', 'und'] : ['excluded', 'emp']) : ['not yet supplied', 'ref'];
    const pairOK = (i, j, a, b) => sigs.some(s => s[i] === a && s[j] === b && allowed(s));
    const pairs = []; const P = ['A', 'B', 'C'];
    for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) for (const a of ['0', '1']) for (const b of ['0', '1']) pairs.push([i, j, a, b]);
    const allPairs = pairs.every(p => pairOK(...p));
    return `<p class="small">Three perspectives A, B, C, each with classes 0 and 1. Two bearers are realized: signatures 110 and 011. Does anything else happen? Only if someone <i>supplies</i> which combinations are allowed.</p>
      ${tog('Allowability supply', 'rule', { rule }, [[false, 'none supplied'], [true, 'rule: an even number of classes “1”']], 150)}
      <div class="cmp">${sigs.map(s => { const [t, c] = status(s); return `<div class="card"><b>${s.split('').map((x, i) => P[i] + x).join(' ')}</b><br><span class="v ${c}">${t}</span></div>`; }).join('')}</div>
      ${rule ? `<p><b>Is every <i>pair</i> of classes allowed together?</b> ${allPairs ? '<span class="tag-ok">Yes</span>: for each pair of perspectives and each pair of classes, some allowed signature has both.' : 'No.'} <b>Is the <i>triple</i> A1, B1, C1 allowed?</b> <span class="tag-no">No</span> (111 has an odd count).<br><span class="small muted">Pairwise possibility is not joint possibility: the same pattern as pairwise consistent marginals with no joint.</span></p>` : '<p class="small muted">Without a supply, an unrealized combination is not excluded and not allowed: it is “not yet supplied.”</p>'}`;
  }
  function draw() {
    root.innerHTML = `<div class="board"><div class="tog"><button data-t="cells" class="${tab === 'cells' ? 'on' : ''}">Cells: what bearers have</button><button data-t="poss" class="${tab === 'poss' ? 'on' : ''}">Possibility: a separate supply</button></div>${tab === 'cells' ? cellsPane() : possPane()}</div>`;
    $$('button[data-t]', root).forEach(b => b.addEventListener('click', () => { tab = b.dataset.t; draw(); }));
    $$('select[data-i]', root).forEach(s => s.addEventListener('change', () => { bearers[+s.dataset.i][s.dataset.w] = +s.value; draw(); }));
    $$('button[data-k="rule"]', root).forEach(b => b.addEventListener('click', () => { rule = parse(b.dataset.v); draw(); }));
  }
  draw();
};

/* ---------- what an answer over a generated classification speaks of ---------- */
M.listing = function (el) {
  const st = { persp: 'Fuel', name: 'Gas', cand: [1, 2], list9: false };
  const root = h('div'); el.append(root);
  const classes = { Fuel: ['Gas', 'Electric'], Vent: ['Atm', 'Power'] };
  function draw() {
    const listed = [1, 2, 3, 4].concat(st.list9 ? [9] : []);
    const r = Core.listing({ listed, cls: { persp: st.persp, name: st.name }, candidates: st.cand });
    const mk = r.marker; const mtxt = mk.kind === 'listed' ? '<span class="v det">listed</span> the answer speaks of the classification, and is the same over every listing extension.' : mk.kind === 'unlisted' ? `<span class="v emp">unlisted ${mk.bs.join(', ')}</span> placed nowhere, so every structural atom about them is false by construction. A <i>no</i> about them speaks of the listing, not of the house.` : `<span class="v und">unclassified along ${st.persp}: ${mk.bs.join(', ')}</span> listed, but in none of that perspective’s classes. A <i>no</i> says only that the classification puts them in none.`;
    const meaning = b => !([1, 2, 3, 4].concat(st.list9 ? [9] : [])).includes(b) ? 'not listed: placed nowhere' : (r.table[b] && r.table[b][st.persp]) ? 'listed; the classification puts it in ' + r.table[b][st.persp] : 'listed; in no class of ' + st.persp;
    root.innerHTML = `<div class="board"><p class="small">Classification (listed bearers): 1 Gas/Atm · 2 Electric/Power · 3 Gas/Power · 4 Electric, <i>no venting class</i>. Bearer 9 is a candidate for the description but is not listed (unless you list it).</p>
      ${tog('Question: is it in', 'cls', { cls: st.persp + ':' + st.name }, [['Fuel:Gas', 'Fuel: Gas'], ['Fuel:Electric', 'Fuel: Electric'], ['Vent:Atm', 'Vent: Atmospheric']], 130)}
      <div class="tog"><span class="small muted" style="min-width:130px">“the unit” may be</span>${[1, 2, 3, 4, 9].map(b => `<button data-b="${b}" class="${st.cand.includes(b) ? 'on' : ''}">bearer ${b}</button>`).join('')}</div>
      ${tog('Bearer 9', 'list9', st, [[false, 'not listed'], [true, 'listed, in no class']], 130)}
      <table class="tbl"><tr><th>candidate</th><th>“in class?”</th><th>what the answer means</th></tr>${st.cand.map(b => `<tr><td>bearer ${b}</td><td>${r.inClass(b) ? 'yes' : 'no'}</td><td>${meaning(b)}</td></tr>`).join('')}</table>
      <p><b>Answer over the candidates:</b> ${App.verdict(r.ans.length === 1 ? { kind: 'determined', answer: r.ans[0] } : { kind: 'under', field: r.ans })}<br><b>Listing marker:</b> ${mtxt}</p></div>`;
    $$('button[data-k="cls"]', root).forEach(b => b.addEventListener('click', () => { [st.persp, st.name] = b.dataset.v.split(':'); draw(); }));
    $$('button[data-b]', root).forEach(b => b.addEventListener('click', () => { const x = +b.dataset.b; st.cand = st.cand.includes(x) ? st.cand.filter(y => y !== x) : st.cand.concat([x]).sort(); if (!st.cand.length) st.cand = [x]; draw(); }));
    $$('button[data-k="list9"]', root).forEach(b => b.addEventListener('click', () => { st.list9 = parse(b.dataset.v); draw(); }));
  }
  draw();
};

/* ---------- redescription: what survives ---------- */
M.redesc = function (el) {
  const CH = [
    { k: 'refine', t: 'Open the furnace’s place: add a blower, heat exchanger and controls; the furnace stays at one of them', cells: ['kept', 'kept', 'open', 'open'], why: 'Constituency corresponds on the furnace, so every question that reads organization only through constituency keeps its answer. Membership and reachability are outside the theorem: here no blob is partitioned, so membership happens to coincide with constituency, but the theorem does not say so.' },
    { k: 'orth', t: 'Refine the place by an orthogonal decomposition: heat path | controls', cells: ['kept', 'kept', 'changed', 'open'], why: 'Constituency still corresponds, yet the furnace is no longer an element of its place’s meaning, which is now pairs. Membership and component questions are exactly what a constituency correspondence does not preserve.' },
    { k: 'replace', t: 'Replace the furnace with a different one', cells: ['kept', 'lost', 'open', 'open'], why: 'Along any blob map whatsoever this is no constituency correspondence for the old furnace: it is a different bearer. It can still correspond on the other bearers. Reports follow descriptions, not bearers (next slide).' },
    { k: 'stud', t: 'Replace one stud in a wall', cells: ['kept', 'kept*', 'open', 'open'], why: 'Replacing a stud keeps the wall, the sheathing and the drywall where they were, so constituency corresponds <i>on those bearers</i> (*). The old stud is outside the correspondence.' },
  ];
  const Q = ['An attribute or reference question (“does the furnace leak?”)', 'A question reading organization through constituency (“is the furnace in the utility room?”)', 'A membership or component question', 'Reachability along edges'];
  let k = 0; const root = h('div'); el.append(root);
  const label = c => ({ kept: '<span class="v det">answer kept</span>', 'kept*': '<span class="v det">kept on the other bearers</span>', open: '<span class="v und">theorem silent: may change</span>', changed: '<span class="v emp">changes (this example)</span>', lost: '<span class="v emp">not preserved for the old bearer</span>' }[c]);
  function draw() {
    const ch = CH[k];
    root.innerHTML = `<div class="board"><div class="tog">${CH.map((c, i) => `<button data-i="${i}" class="${i === k ? 'on' : ''}" style="width:100%">${c.t}</button>`).join('')}</div>
      <table class="tbl"><tr><th>kind of question</th><th>after the change</th></tr>${Q.map((q, i) => `<tr><td>${q}</td><td>${label(ch.cells[i])}${i === 0 ? '<div class="small muted">holds under <i>every</i> organization: the facts belong to bearers</div>' : ''}</td></tr>`).join('')}</table>
      <div class="why"><b>Why.</b> ${ch.why}</div></div>`;
    $$('button[data-i]', root).forEach(b => b.addEventListener('click', () => { k = +b.dataset.i; draw(); }));
  }
  draw();
};

/* ---------- which reports follow which description after a replacement ---------- */
M.follows = function (el) {
  const st = { anchored: 'place' }; const root = h('div'); el.append(root);
  function draw() {
    const place = st.anchored === 'place';
    root.innerHTML = `<div class="board"><p class="small">Report: <b>“the furnace in the utility room is leaking.”</b> The old furnace (F₁) is replaced by a new one (F₂) at the same place.</p>
      ${tog('The description is fixed by', 'anchored', st, [['place', 'its place: “the furnace in the utility room”'], ['bearer', 'the old bearer: “that furnace, F₁”']], 150)}
      <table class="tbl"><tr><th></th><th>before the replacement</th><th>after the replacement</th></tr>
      <tr><th>the description denotes</th><td>F₁</td><td>${place ? '<b>F₂</b> (whatever is at the place)' : '<b>F₁</b> (still the old bearer)'}</td></tr>
      <tr><th>the leak report constrains</th><td>F₁</td><td>${place ? '<b>F₂</b>: the report <i>follows the place</i>' : '<b>F₁</b>: the report <i>stays with the old furnace</i>'}</td></tr>
      <tr><th>attribute values</th><td colspan="2">never transported: “leaking” belongs to a bearer, so F₂’s leaking is not inherited from F₁</td></tr></table>
      <p class="small muted">Whether two descriptions denote one bearer is decided by identity evidence, not by the organization. Merge two descriptions and conflicting strict reports leave <i>no admissible situation</i>; split them and the same reports are consistent.</p></div>`;
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { st.anchored = b.dataset.v; draw(); }));
  }
  draw();
};

/* ---------- the landing case ---------- */
function fmtLanding(w) {
  const nm = ['p1', 'p2', 'q', 'anonymous portion 1', 'anonymous portion 2'], cl = ['body', 'liner', 'exterior'];
  const inS = []; for (let i = 0; i < 5; i++) if ((w.s >> i) & 1) inS.push(['p1', 'p2', 'q', 'a1', 'a2'][i]);
  return `lands on ${nm[w.L]}; in S: ${inS.length ? inS.join(', ') : 'none'}; classes: ${['p1', 'p2', 'q', 'a1', 'a2'].map((n, i) => n + ' ' + cl[w.cls[i]]).join(', ')}; outside bit ${w.b}, readout ${nm[w.r]}`;
}
App.landingLab = null;
M.landing = function (el, d) {
  const L = App.landingLab || (App.landingLab = Core.landing());
  const lab = L.lab; const SIX = 63, VAR = 0b1001111;
  const prem = lab.premises.map((p, i) => i < 6 ? p : Object.assign({}, p));
  labUI();
  function labUI() {
    App.labUI(el, { lab, qi: 0, init: SIX, hidden: [6], qtext: 'Where does the occurrence from q land?', fmt: fmtLanding,
      statuses: ['recorded', 'convention', 'recorded', 'recorded', 'hypothetical', 'convention', 'recorded'],
      supports: true, X: (l, S, v) => v.kind === 'determined' ? l.questions[0].answers.filter(a => a !== v.answer) : l.questions[0].answers,
      supportsNote: (ins, ess) => ins.length === 1 && ins[0] === SIX ? 'The six premises form the only support: every one is essential. Delete any one and the landing reopens with an explicit witness.' : '',
      variants: [{ label: 'Variant: replace “interior” and “typed relation” by “p2 is not in S”', mask: VAR }, { label: 'Back to the six premises', mask: SIX }] });
  }
};
})();

