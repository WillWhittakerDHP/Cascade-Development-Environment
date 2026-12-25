/* Book II widgets, second set */
(function () {
'use strict';
const App = window.App, Core = window.Core, h = App.h, esc = App.esc, $$ = App.$$, M = App.mounts;
const tog = (label, key, st, vals, w) => `<div class="tog"><span class="small muted" style="min-width:${w || 150}px">${label}</span>${vals.map(v => `<button data-k="${key}" data-v="${v[0]}" class="${String(st[key]) === String(v[0]) ? 'on' : ''}">${v[1]}</button>`).join('')}</div>`;
const parse = v => v === 'true' ? true : v === 'false' ? false : v;
const yn = x => x ? '<span class="tag-ok">holds</span>' : '<span class="tag-no">fails</span>';
const setOf = a => '{' + a.join(', ') + '}';

/* ---------- §1.2 groupings: closure of a set of participants ---------- */
M.closure = function (el) {
  const W = { W1: ['a', 'b'], W2: ['b', 'c'], W3: ['c', 'd'], W4: ['a', 'b', 'c'] }, P = ['a', 'b', 'c', 'd'];
  let X = new Set(['a']); const root = h('div'); el.append(root);
  function draw() {
    const cont = Object.keys(W).filter(w => [...X].every(p => W[w].includes(p)));
    const cl = cont.length ? P.filter(p => cont.every(w => W[w].includes(p))) : P;
    root.innerHTML = `<div class="board"><p class="small">Wholes: ${Object.entries(W).map(([w, c]) => `<b>${w}</b> = ${setOf(c)}`).join(' · ')}. Pick a set of participants.</p>
      <div class="tog">${P.map(p => `<button data-p="${p}" class="${X.has(p) ? 'on' : ''}">${p}</button>`).join('')}</div>
      <table class="tbl"><tr><th>wholes that contain every chosen participant</th><td>${cont.length ? cont.join(', ') : '<i>none</i>'}</td></tr>
      <tr><th>the grouping (closure): participants that <i>every</i> such whole contains</th><td><b>${setOf(cl)}</b>${!cont.length ? ' <span class="small muted">(no whole contains the set, so the intersection of nothing is everything)</span>' : ''}</td></tr></table>
      <p class="small">${[...X].length && cl.length > X.size && cont.length ? 'The closure is <b>larger</b> than the set you chose: the incidence cannot separate ' + setOf([...X]) + ' from ' + setOf(cl) + '. Wherever the first is in a whole, so is the second.' : cont.length ? 'This set is already closed: the incidence can tell it apart from anything bigger.' : ''}</p></div>`;
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { X.has(b.dataset.p) ? X.delete(b.dataset.p) : X.add(b.dataset.p); draw(); }));
  }
  draw();
};

/* ---------- §1.3 an empty whole: invisible to overlap, visible to extensionality ---------- */
M.emptywhole = function (el) {
  const st = { extra: false }; const root = h('div'); el.append(root);
  function draw() {
    const W = { W1: ['a', 'b'], W2: ['b', 'c'], W3: [] }; if (st.extra) W.W4 = [];
    const ks = Object.keys(W), pairs = []; for (let i = 0; i < ks.length; i++) for (let j = i + 1; j < ks.length; j++) pairs.push([ks[i], ks[j]]);
    const ov = pairs.filter(([x, y]) => W[x].some(p => W[y].includes(p)));
    const same = pairs.filter(([x, y]) => W[x].join() === W[y].join());
    root.innerHTML = `<div class="board">${tog('Wholes', 'extra', st, [[false, 'W1, W2, and W3 (no participants)'], [true, 'add W4, also with no participants']])}
      <table class="tbl"><tr><th>overlapping pairs (positive existential: “some participant in both”)</th><td>${ov.length ? ov.map(p => p.join('∩')).join(', ') : 'none'}</td></tr>
      <tr><th>pairs with the same contents</th><td>${same.length ? same.map(p => p.join(' = ')).join(', ') : 'none'}</td></tr>
      <tr><th>extensional? (“no two distinct wholes have the same contents”: needs negation and a universal)</th><td>${same.length ? '<span class="tag-no">no</span>' : '<span class="tag-ok">yes</span>'}</td></tr></table></div>`;
    root.insertAdjacentHTML('beforeend', `<div class="why"><b>Why.</b> ${st.extra ? 'The overlap list did not move: an empty whole has no participant to overlap with, so every overlap question is blind to it. Extensionality flipped, because it is a sentence with negation and a universal quantifier and can see that two distinct wholes now have equal (empty) contents. This is the homomorphic-equivalence point of §1.3: structures that differ only by an empty whole answer every positive existential question alike.' : 'Only W3 is empty, so no two wholes share contents. Add another empty whole and watch which of the two lines moves.'}</div>`);
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { st.extra = parse(b.dataset.v); draw(); }));
  }
  draw();
};

/* ---------- §3.1 perspectives cannot be orthogonal components ---------- */
M.orthofail = function (el) {
  const B = [{ n: 1, f: 'Gas', v: 'Atmospheric' }, { n: 2, f: 'Electric', v: 'Power-vented' }, { n: 3, f: 'Gas', v: 'Power-vented' }];
  const st = { mode: 'orth', n3: true }; const root = h('div'); el.append(root);
  function draw() {
    const bs = B.filter(b => st.n3 || b.n !== 3);
    const bad = bs.filter(b => b.f && b.v);
    root.innerHTML = `<div class="board"><p class="small">Fuel and Vent classify the <b>same</b> heaters. Try drawing them as the two orthogonal components of one blob.</p>
      ${tog('Bearers listed', 'n3', st, [[false, '1 (Gas, Atmospheric) and 2 (Electric, Power-vented)'], [true, 'also 3 (Gas, Power-vented)']])}
      <table class="tbl"><tr><th>bearer</th><th>below Fuel’s class</th><th>below Vent’s class</th><th>Harel’s clause: components have disjoint strict descendants</th></tr>
      ${bs.map(b => `<tr class="${'out'}"><td>${b.n}</td><td>${b.f}</td><td>${b.v}</td><td><span class="tag-no">violated</span>: placed beneath both components</td></tr>`).join('')}</table>
      <p>${bad.length ? `Every bearer that has <i>both</i> a fuel class and a venting class lies below both components, so <b>no</b> bearer can be placed: the organization cannot even state the classification.` : ''}</p></div>
      <div class="why"><b>Why.</b> Orthogonality means the components are independent <i>parts</i>: different bearers in each, glued into tuples. A perspective is another <i>classification of the same bearers</i>. The two are different ideas, which is why §3.2 uses cells instead: classes under perspectives, and below them only the signatures some bearer has.</div>`;
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { st.n3 = parse(b.dataset.v); draw(); }));
  }
  draw();
};

/* ---------- §3.4 product meaning ---------- */
M.product = function (el) {
  const bs = [1, 2, 3, 4]; const st = { 1: 'F', 2: 'V', 3: 'F', 4: 'V' }; const root = h('div'); el.append(root);
  const L = { F: 'Fuel only', V: 'Vent only', B: 'both', N: 'neither' };
  function draw() {
    const F = bs.filter(b => st[b] === 'F' || st[b] === 'B'), V = bs.filter(b => st[b] === 'V' || st[b] === 'B');
    const wf = !bs.some(b => st[b] === 'B');
    const tuples = []; F.forEach(f => V.forEach(v => tuples.push('(' + f + ', ' + v + ')')));
    const cons = bs.filter(b => st[b] !== 'N');
    root.innerHTML = `<div class="board"><p class="small">Product meaning: a heater root with one orthogonal component per perspective. Say which perspective classifies each bearer.</p>
      <table class="tbl">${bs.map(b => `<tr><td>bearer ${b}</td><td>${['F', 'V', 'B', 'N'].map(k => `<button data-b="${b}" data-k="${k}" class="${st[b] === k ? 'on' : ''}" style="padding:2px 9px;margin-right:4px">${L[k]}</button>`).join('')}</td></tr>`).join('')}</table>
      <table class="tbl" style="margin-top:8px"><tr><th>well formed?</th><td>${wf ? '<span class="tag-ok">yes</span>: no bearer is classified by two perspectives' : '<span class="tag-no">no</span>: bearer(s) ' + bs.filter(b => st[b] === 'B').join(', ') + ' are classified by both perspectives, so the components would not be disjoint'}</td></tr>
      <tr><th>constituents of the root</th><td>${setOf(cons) || '∅'}</td></tr>
      <tr><th>members of the root (elements of its meaning)</th><td>${wf ? '<b>none</b>: the root means tuples, and no bearer is a tuple' : '—'}</td></tr>
      <tr><th>the root’s meaning</th><td>${!wf ? '—' : tuples.length ? tuples.join(' ') : '<b>empty</b>: a perspective with no bearers annihilates the product'}</td></tr></table></div>`;
    $$('button[data-b]', root).forEach(x => x.addEventListener('click', () => { st[x.dataset.b] = x.dataset.k; draw(); }));
  }
  draw();
};

/* ---------- §3.5 possibility: pairwise is not joint ---------- */
M.parity = function (el) {
  const P = ['A', 'B', 'C']; const sigs = ['000', '001', '010', '011', '100', '101', '110', '111'];
  const realized = new Set(['110', '011']); let supply = false; let allowed = new Set(sigs.filter(s => s.split('').reduce((a, c) => a + +c, 0) % 2 === 0));
  const root = h('div'); el.append(root);
  const presets = [['even parity', sigs.filter(s => s.split('').reduce((a, c) => a + +c, 0) % 2 === 0)], ['realized only', ['110', '011']], ['everything', sigs]];
  function draw() {
    const al = new Set([...allowed, ...realized]);
    const st = s => realized.has(s) ? ['realized', 'det'] : !supply ? ['not yet supplied', 'ref'] : al.has(s) ? ['allowed, unrealized', 'und'] : ['excluded', 'emp'];
    const pairOK = (i, j, a, b) => sigs.some(s => s[i] === a && s[j] === b && al.has(s));
    const pairsAll = []; for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) for (const a of '01') for (const b of '01') pairsAll.push([i, j, a, b]);
    const allPairs = pairsAll.every(p => pairOK(...p));
    const gaps = sigs.filter(s => !al.has(s) && pairOK(0, 1, s[0], s[1]) && pairOK(0, 2, s[0], s[2]) && pairOK(1, 2, s[1], s[2]));
    root.innerHTML = `<div class="board"><p class="small">Three perspectives, two classes each; two bearers are realized (110 and 011). Supply an allowability rule and click cells to allow or exclude them.</p>
      ${tog('Allowability supply', 'supply', { supply }, [[false, 'none'], [true, 'supplied']], 150)}
      <div class="tog"><span class="small muted">presets</span>${presets.map((p, i) => `<button data-p="${i}">${p[0]}</button>`).join('')}</div>
      <div class="cmp">${sigs.map(s => { const [t, c] = st(s); return `<div class="card" data-s="${s}" style="cursor:${supply && !realized.has(s) ? 'pointer' : 'default'}"><b>${s.split('').map((x, i) => P[i] + x).join(' ')}</b><br><span class="v ${c}">${t}</span></div>`; }).join('')}</div>
      ${supply ? `<p>Is every pair of classes allowed together? ${yn(allPairs)}<br>Signatures excluded <i>although</i> every one of their three pairs is allowed: ${gaps.length ? gaps.map(g => '<b>' + g + '</b>').join(', ') : '<i>none</i>'}.</p>
      <div class="why"><b>${gaps.length && allPairs ? 'This is pairwise consistency with no joint.' : ''}</b> ${gaps.length ? 'Each pair of classes shows up in some allowed signature, yet the triple does not. A check that looks only at pairs would call it possible. With even parity every pair is allowed and 111 is not (Book I §10.3 has the same shape for marginals).' : 'Here the allowed set is closed enough that pairs suffice. Try even parity.'}</div>` : '<p class="small muted">Without a supply, a combination nobody has is not excluded, not allowed: it is “not yet supplied”.</p>'}</div>`;
    $$('button[data-k="supply"]', root).forEach(b => b.addEventListener('click', () => { supply = parse(b.dataset.v); draw(); }));
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { supply = true; allowed = new Set(presets[+b.dataset.p][1]); draw(); }));
    $$('.card[data-s]', root).forEach(c => c.addEventListener('click', () => { if (!supply || realized.has(c.dataset.s)) return; allowed.has(c.dataset.s) ? allowed.delete(c.dataset.s) : allowed.add(c.dataset.s); draw(); }));
  }
  draw();
};

/* ---------- §3.6 a classification law about an unnamed bearer ---------- */
M.law = function (el) {
  const U = []; for (const cls of ['body', 'liner', 'exterior']) for (const s of [0, 1]) U.push({ cls, s });
  const lab = Core.makeLab(U, [
    { name: 'record', text: 'The unnamed portion is a liner.', pred: r => r.cls === 'liner' },
    { name: 'law', text: 'Law: every liner portion lies outside the air-supply whole S.', pred: r => r.cls !== 'liner' || r.s === 0 },
  ], [{ id: 'inS', answers: ['yes', 'no'], f: r => r.s ? 'yes' : 'no' }]);
  App.labUI(el, { lab, qi: 0, init: 3, qtext: 'Is the unnamed portion in S?', fmt: r => 'it is a ' + r.cls + ' portion and ' + (r.s ? 'is' : 'is not') + ' in S' });
};

/* ---------- §4.1 the four lifts: extended with coverage both ways and Hall ---------- */
M.lifts = function (el) {
  const B = ['b1', 'b2']; let nA = 2; let R = new Set(['a1|b1', 'a2|b1']);
  const root = h('div');el.append(root);
  const presets = [['both only to b1', ['a1|b1', 'a2|b1']], ['every pair', ['a1|b1', 'a1|b2', 'a2|b1', 'a2|b2', 'a3|b1', 'a3|b2']], ['one wire', ['a1|b1']], ['a clean assignment', ['a1|b1', 'a2|b2']], ['covered both sides, three rooms vs two', ['a1|b1', 'a2|b2', 'a3|b1']]];
  function draw() {
    const A = ['a1', 'a2', 'a3'].slice(0, nA); const Rr = new Set([...R].filter(x => A.includes(x.split('|')[0])));
    const nb = a => B.filter(b => Rr.has(a + '|' + b));
    const some = Rr.size > 0, every = A.every(a => B.every(b => Rr.has(a + '|' + b))), cov = A.every(a => nb(a).length > 0), covB = B.every(b => A.some(a => Rr.has(a + '|' + b)));
    let hall = true, viol = null;
    for (let m = 1; m < (1 << A.length); m++) { const S = A.filter((_, i) => (m >> i) & 1); const N = new Set(S.flatMap(nb)); if (N.size < S.length) { hall = false; viol = [S, [...N]]; break; } }
    root.innerHTML = `<div class="board"><p class="small">“Zone A is attached to zone B.” Zone B has rooms b1, b2. Which rooms of A are really attached to which?</p>
      ${tog('Zone A has', 'nA', { nA }, [[2, '2 rooms'], [3, '3 rooms']], 100)}
      <div class="tog">${A.map(a => B.map(b => `<button data-e="${a}|${b}" class="${Rr.has(a + '|' + b) ? 'on' : ''}">${a} — ${b}</button>`).join('')).join('')}</div>
      <div class="tog"><span class="small muted">presets</span>${presets.map((p, i) => `<button data-p="${i}">${p[0]}</button>`).join('')}</div>
      <table class="tbl"><tr><th>reading of “attached”</th><th>says</th><th></th></tr>
      <tr><td>some pair</td><td>some room of A is attached to some room of B</td><td>${yn(some)}</td></tr>
      <tr><td>every pair</td><td>every room of A is attached to every room of B</td><td>${yn(every)}</td></tr>
      <tr><td>coverage, A side</td><td>each room of A is attached to some room of B</td><td>${yn(cov)}</td></tr>
      <tr><td>coverage, both sides</td><td>…and each room of B has some room of A attached</td><td>${yn(cov && covB)}</td></tr>
      <tr><td>matching (injective)</td><td>distinct partners for the rooms of A</td><td>${yn(hall)}</td></tr></table>
      <p class="small">${hall ? 'Hall’s condition holds: every set of rooms of A has at least as many partners as members.' : `<b>Hall violation:</b> the rooms ${setOf(viol[0])} have only ${viol[1].length} partner${viol[1].length === 1 ? '' : 's'} (${setOf(viol[1])}) between them, so no injective assignment exists. Hall’s theorem is the exact criterion for finite carriers.`}${cov && covB && !hall ? ' <b>Two-sided coverage without a matching:</b> every room on both sides is attached to something, yet there are not enough distinct partners.' : ''}</p></div>`;
    $$('button[data-e]', root).forEach(b => b.addEventListener('click', () => { R.has(b.dataset.e) ? R.delete(b.dataset.e) : R.add(b.dataset.e); draw(); }));
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { R = new Set(presets[+b.dataset.p][1]); if (+b.dataset.p === 4 || +b.dataset.p === 1) nA = 3; draw(); }));
    $$('button[data-k="nA"]', root).forEach(b => b.addEventListener('click', () => { nA = +b.dataset.v; draw(); }));
  }
  draw();
};

/* ---------- §2.4 edges between blobs and link meanings ---------- */
M.edges = function (el) {
  const st = { link: 'none', bt: false, hb: false }; const root = h('div'); el.append(root);
  function draw() {
    const ans = st.link === 'none' ? null : st.link === 'every' ? 'yes' : st.bt ? 'yes' : 'no';
    root.innerHTML = `<div class="board"><p class="small">Blobs: <b>Furnace</b> (constituents: blower, heat exchanger) and <b>Duct system</b> (trunk, branch). The organization has an <b>edge</b> Furnace → Duct system.</p>
      ${tog('What the connection means for the things connected', 'link', st, [['none', 'nothing supplied'], ['every', 'every constituent to every constituent'], ['pairs', 'only the pairs drawn']], 220)}
      ${st.link === 'pairs' ? `<div class="tog"><span class="small muted" style="min-width:220px">pairs</span><button data-t="bt" class="${st.bt ? 'on' : ''}">blower — trunk</button><button data-t="hb" class="${st.hb ? 'on' : ''}">heat exchanger — branch</button></div>` : ''}
      <table class="tbl"><tr><th>question</th><th>answer</th></tr>
      <tr><td>Is the Furnace connected to the Duct system? (a question about blobs)</td><td><span class="v det">Determined yes</span> the edge says so</td></tr>
      <tr><td>Is the <b>blower</b> connected to the <b>trunk</b>? (a question about their constituents)</td><td>${ans === null ? '<span class="v ref">Refused: out of scope</span> the question needs a link meaning, and none was supplied. The edge says nothing about particular constituents.' : '<span class="v det">Determined ' + ans + '</span> by the supplied meaning'}</td></tr></table></div>`;
    root.insertAdjacentHTML('beforeend', `<div class="why"><b>Why.</b> An edge joins blobs, not their constituents. “Every constituent of one is connected to every constituent of the other” is a <i>meaning</i> someone supplies; so is “only these pairs”. The record alone does not choose, and the procedure refuses rather than guessing. (Harel’s own text, read as a definition, can fail exactly here: blobs with the same meaning but different edges.)</div>`);
    $$('button[data-k]', root).forEach(b => b.addEventListener('click', () => { st.link = b.dataset.v; draw(); }));
    $$('button[data-t]', root).forEach(b => b.addEventListener('click', () => { st[b.dataset.t] = !st[b.dataset.t]; draw(); }));
  }
  draw();
};

/* ---------- §4.2 composition through a middle whole ---------- */
M.middle = function (el) {
  const A = ['a1', 'a2'], Mm = ['m1', 'm2'], C = ['c1', 'c2']; let R1 = new Set(['a1|m1']), R2 = new Set(['m2|c1']); const root = h('div'); el.append(root);
  function draw() {
    const s1 = R1.size > 0, s2 = R2.size > 0;
    const comp = []; R1.forEach(x => { const [a, m] = x.split('|'); R2.forEach(y => { const [m2, c] = y.split('|'); if (m === m2) comp.push(a + '→' + m + '→' + c); }); });
    root.innerHTML = `<div class="board"><p class="small">Zone A is attached to zone M; zone M is attached to zone C. Draw which rooms really are, then ask whether A is attached to C <b>through M</b>.</p>
      <div class="tog"><span class="small muted">A–M</span>${A.map(a => Mm.map(m => `<button data-r="1" data-e="${a}|${m}" class="${R1.has(a + '|' + m) ? 'on' : ''}">${a}—${m}</button>`).join('')).join('')}</div>
      <div class="tog"><span class="small muted">M–C</span>${Mm.map(m => C.map(c => `<button data-r="2" data-e="${m}|${c}" class="${R2.has(m + '|' + c) ? 'on' : ''}">${m}—${c}</button>`).join('')).join('')}</div>
      <table class="tbl"><tr><th>“A is attached to M” (some pair)</th><td>${yn(s1)}</td></tr><tr><th>“M is attached to C” (some pair)</th><td>${yn(s2)}</td></tr>
      <tr><th>naive: both facts hold, so A reaches C</th><td>${s1 && s2 ? '<span class="tag-ok">says yes</span>' : '<span class="tag-no">says no</span>'}</td></tr>
      <tr><th>actual: some room m with a—m and m—c (the witnesses meet)</th><td>${comp.length ? '<span class="tag-ok">yes</span> via ' + comp.join(', ') : '<span class="tag-no">no</span>'}</td></tr></table>
      ${s1 && s2 && !comp.length ? '<div class="why"><b>Counterexample found.</b> Both whole-level facts hold, yet the A side lands on one room of M and the C side leaves from a different one. Composing whole-level facts without carrying the witness <b>invents a route</b>. The book’s middle exchange says the composite holds exactly when the middle witnesses meet.</div>' : comp.length ? '<div class="why"><b>Why.</b> The witnesses meet in a shared middle room, so the composite is real. This is the only case in which composing some-pair facts is safe.</div>' : ''}</div>`;
    $$('button[data-e]', root).forEach(b => b.addEventListener('click', () => { const S = b.dataset.r === '1' ? R1 : R2; S.has(b.dataset.e) ? S.delete(b.dataset.e) : S.add(b.dataset.e); draw(); }));
  }
  draw();
};

/* ---------- Ch.5 occurrences: one occurrence, one witness, one fitting ---------- */
M.occ = function (el) {
  const P = ['none', 'p1', 'p2']; const o = [{ l: 'p1', n: 'p1' }, { l: 'none', n: 'none' }];
  const presets = [['one fitting', [{ l: 'p1', n: 'p1' }, { l: 'none', n: 'none' }]], ['one occurrence, two portions', [{ l: 'p1', n: 'p2' }, { l: 'none', n: 'none' }]], ['one portion, two occurrences', [{ l: 'p1', n: 'none' }, { l: 'none', n: 'p1' }]], ['neither', [{ l: 'p1', n: 'none' }, { l: 'none', n: 'p2' }]]];
  const root = h('div'); el.append(root);
  function draw() {
    const oneOcc = o.some(x => x.l !== 'none' && x.n !== 'none');
    const oneWit = ['p1', 'p2'].some(p => o.some(x => x.l === p) && o.some(x => x.n === p));
    const oneFit = o.some(x => x.l !== 'none' && x.l === x.n);
    root.innerHTML = `<div class="board"><p class="small">Two occurrences; each may leak at a portion and may land on a portion. Edit them, or load a situation.</p>
      <div class="tog"><span class="small muted">presets</span>${presets.map((p, i) => `<button data-p="${i}">${p[0]}</button>`).join('')}</div>
      <table class="tbl"><tr><th></th><th>leaks at</th><th>lands on</th></tr>${o.map((x, i) => `<tr><td>occurrence ${i + 1}</td><td>${P.map(p => `<button data-i="${i}" data-w="l" data-v="${p}" class="${x.l === p ? 'on' : ''}" style="padding:2px 8px">${p}</button>`).join(' ')}</td><td>${P.map(p => `<button data-i="${i}" data-w="n" data-v="${p}" class="${x.n === p ? 'on' : ''}" style="padding:2px 8px">${p}</button>`).join(' ')}</td></tr>`).join('')}</table>
      <table class="tbl" style="margin-top:8px"><tr><th>one <b>occurrence</b> does both (somewhere)</th><td>${yn(oneOcc)}</td></tr><tr><th>one <b>witness</b>: a portion leaked at and landed on (by any occurrences)</th><td>${yn(oneWit)}</td></tr><tr><th>one <b>fitting</b>: one occurrence, at one portion, does both</th><td>${yn(oneFit)}</td></tr></table>
      <p class="small muted">A fitting implies both others. Neither of the other two implies a fitting, and neither implies the other.</p></div>`;
    $$('button[data-p]', root).forEach(b => b.addEventListener('click', () => { const s = presets[+b.dataset.p][1]; s.forEach((x, i) => Object.assign(o[i], x)); draw(); }));
    $$('button[data-i]', root).forEach(b => b.addEventListener('click', () => { o[+b.dataset.i][b.dataset.w] = b.dataset.v; draw(); }));
  }
  draw();
};

/* ---------- §6.4 existential and universal transport along a correspondence ---------- */
M.transport = function (el) {
  const F = ['f1', 'f2', 'f3', 'f4'], C = ['c1', 'c2']; let R = new Set(['f1|c1', 'f2|c1', 'f2|c2', 'f3|c2']); let SF = new Set(['f1']), SC = new Set(['c1']);
  const root = h('div'); el.append(root);
  const cs = f => C.filter(c => R.has(f + '|' + c)), fs = c => F.filter(f => R.has(f + '|' + c));
  const ex = S => C.filter(c => [...S].some(f => R.has(f + '|' + c)));
  const un = S => F.filter(f => cs(f).every(c => S.has(c)));
  function draw() {
    const covers = F.every(f => cs(f).length > 0);
    let adj = true; for (let m = 0; m < 16; m++) for (let n = 0; n < 4; n++) { const a = new Set(F.filter((_, i) => (m >> i) & 1)), b = new Set(C.filter((_, i) => (n >> i) & 1)); const l = ex(a).every(c => b.has(c)), r = [...a].every(f => un(b).includes(f)); if (l !== r) adj = false; }
    const co = []; C.forEach(c => { const x = fs(c); for (let i = 0; i < x.length; i++) for (let j = i + 1; j < x.length; j++) co.push(x[i] + '~' + x[j] + ' (via ' + c + ')'); });
    root.innerHTML = `<div class="board"><p class="small">A finer survey (f1–f4) and a coarser one (c1, c2) overlap: a fine element may take part in several coarse ones, or none. Draw the correspondence.</p>
      <div class="tog">${F.map(f => C.map(c => `<button data-e="${f}|${c}" class="${R.has(f + '|' + c) ? 'on' : ''}">${f}—${c}</button>`).join('')).join('')}</div>
      <div class="tog"><span class="small muted">fine set</span>${F.map(f => `<button data-f="${f}" class="${SF.has(f) ? 'on' : ''}">${f}</button>`).join('')}<span class="small muted" style="margin-left:14px">coarse set</span>${C.map(c => `<button data-c="${c}" class="${SC.has(c) ? 'on' : ''}">${c}</button>`).join('')}</div>
      <table class="tbl"><tr><th>existential transport of ${setOf([...SF])}: coarse elements related to <i>some</i> member</th><td><b>${setOf(ex(SF))}</b></td></tr>
      <tr><th>universal transport of ${setOf([...SC])}: fine elements <i>all</i> of whose coarse partners lie in it</th><td><b>${setOf(un(SC))}</b>${un(SC).filter(f => !cs(f).length).length ? ' <span class="small muted">(includes ' + un(SC).filter(f => !cs(f).length).join(', ') + ', which have no coarse partner: vacuously)</span>' : ''}</td></tr>
      <tr><th>the adjunction (∃F ⊆ C ⇔ F ⊆ ∀C), checked for all 16 × 4 pairs</th><td>${yn(adj)}</td></tr>
      <tr><th>the correspondence covers (every fine element has a coarse partner)</th><td>${yn(covers)}</td></tr>
      <tr><th>co-participation (two fine elements with a common coarse partner)</th><td>${co.length ? co.join(', ') : 'none'}</td></tr></table>
      <div class="why"><b>Why.</b> Co-participation is the middle identification here, and it is not the kernel of a map: f1~f2 does not make f1 and f2 the same element. That is why exactness of transported composites is the <i>exchange condition with co-participation</i> and not middle exchange proper; and why the back condition needs the correspondence to <i>cover</i>: an uncovered element like f4 is swept into every universal transport.</div></div>`;
    $$('button[data-e]', root).forEach(b => b.addEventListener('click', () => { R.has(b.dataset.e) ? R.delete(b.dataset.e) : R.add(b.dataset.e); draw(); }));
    $$('button[data-f]', root).forEach(b => b.addEventListener('click', () => { SF.has(b.dataset.f) ? SF.delete(b.dataset.f) : SF.add(b.dataset.f); draw(); }));
    $$('button[data-c]', root).forEach(b => b.addEventListener('click', () => { SC.has(b.dataset.c) ? SC.delete(b.dataset.c) : SC.add(b.dataset.c); draw(); }));
  }
  draw();
};

/* ---------- §6.5 a small model of why the section's licensing premise cannot be dropped ---------- */
M.section = function (el) {
  const st = { p1y: false, xp2: false }; const root = h('div'); el.append(root);
  function draw() {
    const fine = st.p1y || st.xp2;
    root.innerHTML = `<div class="board"><p class="small">A small model of the phenomenon in §6.5 (the book states it in prose; the numbers here are my own instance). A route x → y within 2 connections. <b>Coarse</b>: x, a single whole W, y; known x→W and W→y. <b>Fine</b>: W is split into two <i>closed</i> parts P₁ and P₂; known x→P₁ and P₂→y. The fine parts have part-level scope: only the connections you tick are licensed.</p>
      <div class="tog"><span class="small muted">fine licensing</span><button data-t="p1y" class="${st.p1y ? 'on' : ''}">P₁ → y licensed</button><button data-t="xp2" class="${st.xp2 ? 'on' : ''}">x → P₂ licensed</button></div>
      <table class="tbl"><tr><th>coarse family</th><td>W is one holder: a single leaf may be entered from x <i>and</i> leave to y, so a 2-step route <b>x → leaf → y is possible</b>.</td></tr>
      <tr><th>fine family</th><td>A leaf of P₁ (entered from x) leaves to y only if “P₁ → y” is licensed; a leaf of P₂ (leaving to y) is entered from x only if “x → P₂” is. Leaves of different parts are different leaves. So the 2-step route is ${fine ? '<b>possible</b>' : '<b>possible in no fine completion</b>'}.</td></tr>
      <tr><th>section’s licensing premise (every coarse-licensed connection is fine-licensed between the chosen holders)</th><td>${fine ? '<span class="tag-ok">holds</span> for the chosen holder' : '<span class="tag-no">fails</span>: W → y is licensed coarsely but not from the chosen part'}</td></tr>
      <tr><th>old-grain route field “x reaches y within 2”</th><td>coarse ${App.fieldHTML(['yes', 'no'])} · fine ${App.fieldHTML(fine ? ['yes', 'no'] : ['no'])} — ${fine ? '<span class="tag-ok">equal</span>' : '<span class="tag-no">different</span>'}</td></tr></table>
      <div class="why"><b>Why.</b> ${fine ? 'With the licensing premise in place, every coarse completion lifts to a fine one with the same route answers.' : 'The split is a sound coarsening in every other respect, yet the coarse family admits a route that no fine completion has. The part-level scope (“P₁ is closed except for what you ticked”) is <b>new supply</b>, not a redescription: you cannot get it by drawing the same facts at finer grain.'}</div></div>`;
    $$('button[data-t]', root).forEach(b => b.addEventListener('click', () => { st[b.dataset.t] = !st[b.dataset.t]; draw(); }));
  }
  draw();
};

/* ---------- §8.3 adding a connection is a homomorphism: what it carries and what it does not ---------- */
M.atmostone = function (el) {
  const S = [
    { t: 'There is a route from L to M', f: c => c.edges.includes('M'), pe: true },
    { t: 'There is a route from L to N', f: c => c.edges.includes('N'), pe: true },
    { t: 'At most one connection leaves L', f: c => c.edges.length <= 1, pe: false },
  ];
  const C = [{ n: 'Completion 1', edges: ['M'] }, { n: 'Completion 2 (adds a licensed connection L→N)', edges: ['M', 'N'] }];
  let k = 0; const root = h('div'); el.append(root);
  function draw() {
    root.innerHTML = `<div class="board"><p class="small">Completion 2 is completion 1 plus one more licensed connection; the identity map is a homomorphism from 1 to 2. Choose a sentence.</p>
      <div class="tog">${S.map((s, i) => `<button data-i="${i}" class="${i === k ? 'on' : ''}">${s.t}</button>`).join('')}</div>
      <table class="tbl"><tr>${C.map(c => `<th>${c.n}</th>`).join('')}</tr><tr>${C.map(c => `<td>${S[k].f(c) ? '<span class="tag-ok">true</span>' : '<span class="tag-no">false</span>'}</td>`).join('')}</tr></table>
      <div class="why"><b>Why.</b> ${S[k].pe ? 'A positive existential sentence true in completion 1 stays true in completion 2: homomorphisms carry such sentences forward. ' + (k === 1 ? 'Here it was false in 1 and becomes true in 2: carrying forward is one-directional.' : 'Both completions agree.') : 'A sentence like “at most one” needs inequality and a universal quantifier, so no homomorphism has to preserve it: adding a connection turns it from true to false. This is why “exactly one connection” is not expressible in a family closed under adding a licensed connection, and why the presentation semantics and the classification route can agree on positive existential answers yet separate on this sentence.'}</div></div>`;
    $$('button[data-i]', root).forEach(b => b.addEventListener('click', () => { k = +b.dataset.i; draw(); }));
  }
  draw();
};

/* ---------- §9.2 an observation schema: split, reduce, resolve, cover ---------- */
M.observations = function (el) {
  const sits = ['leak in A', 'leak in B', 'leak in C'];
  const outs = [
    { id: 'o1', t: 'pipe A shows wetness', f: s => s === 0 }, { id: 'o2', t: 'pipe B shows wetness', f: s => s === 1 },
    { id: 'o3', t: 'pipe C shows wetness', f: s => s === 2 }, { id: 'o4', t: 'the ceiling below is stained', f: s => true },
    { id: 'o5', t: 'A or B shows wetness', f: s => s !== 2 },
  ];
  let on = new Set(['o1']); const root = h('div'); el.append(root);
  function draw() {
    const sel = outs.filter(o => on.has(o.id));
    const fieldUnder = o => sits.filter((_, i) => o.f(i));
    const full = sits;
    const feasible = sel.filter(o => fieldUnder(o).length);
    const split = feasible.some(o => fieldUnder(o).length < full.length);
    const reduce = feasible.length > 0 && feasible.every(o => fieldUnder(o).length < full.length);
    const resolve = feasible.length > 0 && feasible.every(o => fieldUnder(o).length <= 1);
    const cover = sits.every(s => feasible.some(o => fieldUnder(o).includes(s)));
    root.innerHTML = `<div class="board"><p class="small">Question: <b>where is the leak?</b> Family: three situations, “leak in A”, “leak in B”, “leak in C”, so the field is {A, B, C}. Pick an observation schema (a list of outcomes; not necessarily exclusive or exhaustive).</p>
      <div class="tog">${outs.map(o => `<button data-o="${o.id}" class="${on.has(o.id) ? 'on' : ''}">${o.t}</button>`).join('')}</div>
      <table class="tbl"><tr><th>outcome</th><th>answers that survive when it is accepted</th></tr>${sel.map(o => `<tr><td>${o.t}</td><td>${App.fieldHTML(fieldUnder(o).map(s => s.slice(-1)))}</td></tr>`).join('') || '<tr><td colspan="2"><i>no outcomes chosen</i></td></tr>'}</table>
      <table class="tbl" style="margin-top:8px"><tr><th>splits (some feasible outcome excludes a possible answer)</th><td>${yn(split)}</td></tr><tr><th>reduces (every feasible outcome does)</th><td>${yn(reduce)}</td></tr><tr><th>resolves (every outcome leaves at most one answer)</th><td>${yn(resolve)}</td></tr><tr><th>covers (every possible answer survives under some outcome)</th><td>${yn(cover)}</td></tr></table>
      <p class="small muted">Try “the ceiling below is stained” alone: it is feasible in every situation and excludes nothing. Then add “pipe A shows wetness”: now it splits but does not reduce, because the stain leaves all three answers alive.</p></div>`;
    $$('button[data-o]', root).forEach(b => b.addEventListener('click', () => { on.has(b.dataset.o) ? on.delete(b.dataset.o) : on.add(b.dataset.o); draw(); }));
  }
  draw();
};

/* ---------- §9.3 the relevance closure must still check the remainder ---------- */
M.relevance = function (el) {
  const U = []; for (const loc of ['A', 'B']) for (const r of [0, 1]) U.push({ loc, r });
  const lab = Core.makeLab(U, [
    { name: 'report', text: 'The leak is in pipe B.', pred: x => x.loc === 'B' },
    { name: 'remote 1', text: 'A remote description’s record says its state is 0.', pred: x => x.r === 0 },
    { name: 'remote 2', text: 'A second record about the same remote description says its state is 1.', pred: x => x.r === 1 },
  ], [{ id: 'inB', answers: ['yes', 'no'], f: x => x.loc === 'B' ? 'yes' : 'no' }]);
  App.labUI(el, { lab, qi: 0, init: 7, qtext: 'Is the leak in pipe B?', fmt: x => 'the leak is in ' + x.loc + '; the remote state is ' + x.r });
};
/* ---------- §6.3 identity evidence merges or splits descriptions ---------- */
M.identity = function (el) {
  const U = []; for (const d1 of [1, 2]) for (const d2 of [1, 2]) for (const l1 of [0, 1]) for (const l2 of [0, 1]) U.push({ d1, d2, l: [0, l1, l2] });
  const lab = Core.makeLab(U, [
    { name: 'report 1', text: 'Strict report through d₁ (“the furnace in the utility room”): the bearer it denotes is leaking.', pred: x => x.l[x.d1] === 1 },
    { name: 'report 2', text: 'Strict report through d₂ (“the furnace the previous owner installed”): the bearer it denotes is dry.', pred: x => x.l[x.d2] === 0 },
    { name: 'identity evidence', text: 'Evidence says d₁ and d₂ denote the same furnace.', pred: x => x.d1 === x.d2 },
    { name: 'distinctness evidence', text: 'Evidence says d₁ and d₂ denote different furnaces.', pred: x => x.d1 !== x.d2 },
  ], [{ id: 'same', answers: ['yes', 'no'], f: x => x.d1 === x.d2 ? 'yes' : 'no' }]);
  App.labUI(el, { lab, qi: 0, init: 3, qtext: 'Do d₁ and d₂ denote the same furnace?', fmt: x => 'd₁ denotes furnace ' + x.d1 + ', d₂ denotes furnace ' + x.d2 + '; furnace 1 ' + (x.l[1] ? 'leaks' : 'is dry') + ', furnace 2 ' + (x.l[2] ? 'leaks' : 'is dry') });
};
})();

