/* Cascade Books I-II lesson: pure reasoning core (no DOM). Shared by the page and the Node tests. */
(function (root) {
'use strict';
const Core = {};

/* ---------- generic finite lab: premises restrict a universe; questions read answers ---------- */
Core.makeLab = function (universe, premises, questions) {
  const P = premises.length, Q = questions.length, nm = 1 << P;
  const count = new Float64Array(nm);
  const bits = questions.map(() => new Uint32Array(nm));
  const wit = questions.map(q => q.answers.map(() => new Int32Array(nm).fill(-1)));
  const aIdx = questions.map(q => { const m = {}; q.answers.forEach((a, i) => m[a] = i); return m; });
  const at = typeof universe.at === 'function' ? (i => universe.at(i)) : (i => universe[i]);
  for (let r = 0; r < universe.length; r++) {
    const row = at(r); let m = 0;
    for (let i = 0; i < P; i++) if (premises[i].pred(row)) m |= 1 << i;
    count[m]++;
    for (let qi = 0; qi < Q; qi++) {
      const lab = questions[qi].f(row), a = aIdx[qi][lab];
      if (a === undefined) throw new Error('unknown answer ' + lab + ' for ' + questions[qi].id);
      bits[qi][m] |= 1 << a;
      if (wit[qi][a][m] < 0) wit[qi][a][m] = r;
    }
  }
  const supers = [];
  for (let S = 0; S < nm; S++) { const l = []; for (let m = 0; m < nm; m++) if ((m & S) === S) l.push(m); supers.push(l); }
  const lab = {
    universe, premises, questions, nm, full: nm - 1,
    size(S) { let c = 0; for (const m of supers[S]) c += count[m]; return c; },
    field(S, qi) {
      let b = 0; for (const m of supers[S]) b |= bits[qi][m];
      const out = [];
      questions[qi].answers.forEach((a, i) => {
        if (b & (1 << i)) {
          let r = -1; for (const m of supers[S]) if (wit[qi][i][m] >= 0) { r = wit[qi][i][m]; break; }
          out.push({ a, witness: r });
        }
      });
      return out;
    },
    verdict(S, qi) {
      if (this.size(S) === 0) return { kind: 'empty', field: [] };
      const f = this.field(S, qi);
      return f.length === 1 ? { kind: 'determined', answer: f[0].a, field: f } : { kind: 'under', field: f };
    },
    excludes(S, qi, X) { // S excludes the answers X when no admitted situation answers in X
      for (const a of this.field(S, qi)) if (X.includes(a.a)) return false; return true;
    },
    supports(qi, X) { // all minimal excluding premise sets (bitmasks)
      const ex = []; for (let S = 0; S < nm; S++) ex[S] = this.excludes(S, qi, X);
      const out = [];
      for (let S = 0; S < nm; S++) {
        if (!ex[S]) continue; let minimal = true;
        for (let i = 0; i < P; i++) if ((S >> i) & 1) if (ex[S & ~(1 << i)]) { minimal = false; break; }
        if (minimal) out.push(S);
      }
      return { supports: out, ex };
    },
  };
  return lab;
};
Core.bitsOf = (S, n) => { const o = []; for (let i = 0; i < n; i++) if ((S >> i) & 1) o.push(i); return o; };
Core.sameVerdict = (a, b) => a.kind === b.kind && (a.kind !== 'determined' || a.answer === b.answer) &&
  (a.kind !== 'under' || a.field.map(x => x.a).join('|') === b.field.map(x => x.a).join('|'));

/* ---------- scope report (Book I section 15.5) ---------- */
// statuses: 'recorded' | 'justified' | 'convention' | 'hypothetical' | 'untagged'
Core.scopeReport = function (lab, qi, statuses, accepted) {
  const n = lab.premises.length, full = accepted != null ? accepted : lab.full;
  let Wm = 0, Am = 0, Um = 0;
  statuses.forEach((s, i) => { if (s === 'recorded' || s === 'justified') Wm |= 1 << i; else if (s === 'convention' || s === 'hypothetical') Am |= 1 << i; else Um |= 1 << i; });
  Wm &= full; Am &= full; Um &= full;
  const vFull = lab.verdict(full, qi);
  const rep = { reply: vFull, kind: null, singles: [] };
  if (vFull.kind !== 'determined') { rep.kind = 'noScope'; return rep; }
  const vW = lab.verdict(Wm, qi), vWU = lab.verdict(Wm | Um, qi);
  rep.vW = vW; rep.vWU = vWU;
  if ((Am | Um) === 0) rep.kind = 'allWarranted';
  else if (Core.sameVerdict(vW, vFull)) rep.kind = 'warrantedSuffice';
  else if (!Core.sameVerdict(vWU, vFull)) rep.kind = 'restsOnAdded';
  else rep.kind = 'dependsUntagged';
  for (let i = 0; i < n; i++) {
    if ((Wm >> i) & 1) continue;
    const v = lab.verdict(full & ~(1 << i), qi);
    rep.singles.push({ i, v, changes: !Core.sameVerdict(v, vFull) });
  }
  return rep;
};

/* ---------- Chapter 1-3: the two-pipe record ---------- */
Core.pipes = function (opts) {
  // opts: policy 'record'|'ifDenotes'|'strict', nothing (bool: 'nothing' is a candidate), neither (bool), extra (bool: pipe C candidate)
  const cands = ['A', 'B'].concat(opts.extra ? ['C'] : []).concat(opts.nothing ? ['N'] : []);
  const rows = [];
  for (const den of cands) for (const lA of [0, 1]) for (const lB of [0, 1]) {
    const lC = opts.extra ? [0, 1] : [0];
    for (const lc of lC) {
      const leaks = { A: lA, B: lB, C: lc };
      let ok = true;
      if (opts.policy === 'ifDenotes') ok = den === 'N' || !!leaks[den];
      else if (opts.policy === 'strict') ok = den !== 'N' && !!leaks[den];
      if (opts.neither && (lA || lB || lc)) ok = false;
      if (opts.dryA && lA) ok = false;
      rows.push({ den, lA, lB, lC: lc, ok });
    }
  }
  const adm = rows.filter(r => r.ok);
  const Q = {
    supplyLeaks: r => r.den === 'N' ? 'inapplicable' : (r['l' + r.den] ? 'yes' : 'no'),
    aLeaks: r => r.lA ? 'yes' : 'no',
    bLeaks: r => r.lB ? 'yes' : 'no',
    isA: r => r.den === 'N' ? 'inapplicable' : (r.den === 'A' ? 'yes' : 'no'),
  };
  const field = q => { const s = new Set(adm.map(Q[q])); return ['yes', 'no', 'inapplicable'].filter(a => s.has(a)); };
  const verdict = q => { if (!adm.length) return { kind: 'empty', field: [] }; const f = field(q); return f.length === 1 ? { kind: 'determined', answer: f[0], field: f } : { kind: 'under', field: f }; };
  return { rows, adm, Q, field, verdict };
};

/* ---------- Chapter 4.4: expansion ---------- */
Core.expansion = function (opts) {
  // members: s1 (valve V1, leaking), s2 (valve V2, leaking), s3 (no valve at all; no leak)
  const members = [
    { id: 's1', leak: 'yes', valve: 'V1' },
    { id: 's2', leak: 'yes', valve: 'V2' },
    { id: 's3', leak: 'no', valve: null },
  ];
  const pairs = [];
  for (const m of members) {
    const opts_ = [];
    if (m.valve) { opts_.push({ valve: m.valve, state: 'open' }); opts_.push({ valve: m.valve, state: 'shut' }); }
    else if (opts.partial) opts_.push({ valve: null, state: null });
    for (const x of opts_) {
      if (opts.lawShut && x.state !== 'shut') continue; // law: "the valve is shut" (false of a name that denotes nothing)
      pairs.push({ m, x });
    }
  }
  const image = members.filter(m => pairs.some(p => p.m === m));
  const oldField = new Set(members.map(m => m.leak)), newField = new Set(image.map(m => m.leak));
  const cls = image.length === members.length ? 'conservative' : (image.length === 0 ? 'empty' : 'restricting');
  return { members, pairs, image, oldField: ['yes', 'no'].filter(a => oldField.has(a)), newField: ['yes', 'no'].filter(a => newField.has(a)), cls };
};

/* ---------- Chapter 5: joint families ---------- */
Core.valves = function (opts) {
  const all = [['open', 'open'], ['open', 'closed'], ['closed', 'open'], ['closed', 'closed']];
  let fam = opts.linked ? all.filter(p => p[0] === p[1]) : all.slice();
  if (opts.leftOpen) fam = fam.filter(p => p[0] === 'open');
  if (opts.common) fam = fam.filter(p => p[0] === 'open'); // "common position retained as open"
  const uniq = a => [...new Set(a)];
  const left = uniq(fam.map(p => p[0])), right = uniq(fam.map(p => p[1]));
  const prod = []; for (const l of left) for (const r of right) prod.push([l, r]);
  const q = p => (p[0] === 'open' && p[1] === 'closed') ? 'yes' : 'no';
  const f = F => ['yes', 'no'].filter(a => F.some(p => q(p) === a));
  return { fam, left, right, prod, joint: fam.length ? f(fam) : [], product: prod.length ? f(prod) : [] };
};
Core.ring = function (closed) {
  // three parts with values {0,1}; neighbours must differ; optional closing edge v2-v0
  const rows = [];
  for (let a = 0; a < 2; a++) for (let b = 0; b < 2; b++) for (let c = 0; c < 2; c++) {
    let ok = a !== b && b !== c; if (closed) ok = ok && c !== a;
    rows.push({ v: [a, b, c], ok });
  }
  const adm = rows.filter(r => r.ok);
  return { rows, adm, field: [...new Set(adm.map(r => r.v[0]))].sort() };
};

/* ---------- Chapter 7: hulls and two searches ---------- */
Core.hull = function (family) {
  // family: array of sets over edges {ab, bc}; question: a path from a to c (monotone)
  const edges = ['ab', 'bc'];
  const inter = edges.filter(e => family.length && family.every(s => s.includes(e)));
  const union = edges.filter(e => family.some(s => s.includes(e)));
  const path = s => s.includes('ab') && s.includes('bc');
  const key = s => edges.filter(e => s.includes(e)).join(',');
  const has = s => family.some(m => key(m) === key(s));
  const some = family.some(path), every = family.length ? family.every(path) : null;
  const hullSome = family.length ? path(union) : false, hullEvery = family.length ? path(inter) : null;
  return { inter, union, some, every, hullSome, hullEvery,
    exact: family.length > 0 && has(inter) && has(union),
    yesSound: !hullSome ? !some : true, yesComplete: hullSome === some,
    everyComplete: hullEvery === every };
};
Core.bounds = function (inner, outer, q) {
  const f = S => [...new Set(S.map(q))].sort();
  const fi = f(inner), fo = f(outer);
  const settled = fi.join() === fo.join();
  return { fi, fo, settled, innerInOuter: inner.every(x => outer.includes(x)) };
};

/* ---------- Chapter 14: readings and adequacy (the two-slot example) ---------- */
Core.adequacy = function (opts) {
  // slots S (open: contract [0,1]; supplied as the attribute), T (contract pins it to 1; supplied value opts.T)
  // constraint form: 'S or T'  or  'S or (T or not T)'
  const members = [1, 0]; // leaking?
  const con = (S, T) => opts.form === 'idle' ? (S || (T || !T)) : (S || T);
  const contracts = { S: [0, 1], T: [1, 1] };
  const readings = { S: [0, 1], T: [1] };
  const bool = x => x ? 1 : 0;
  // essential instances at member x: two readings differing only there give different contribution
  const contrib = (x, S, T) => con(S, T) ? bool(x) : null; // answer if admitted else null
  const essential = { S: false, T: false };
  for (const x of members) for (const S of [0, 1]) for (const T of [0, 1]) {
    if (contrib(x, S, T) !== contrib(x, 1 - S, T)) essential.S = true;
    if (contrib(x, S, T) !== contrib(x, S, 1 - T)) essential.T = true;
  }
  const supplied = { S: x => x, T: () => opts.T ? 1 : 0 };
  const within = (slot, v) => v >= contracts[slot][0] && v <= contracts[slot][1];
  const culprits = [];
  for (const slot of ['S', 'T']) {
    if (!essential[slot]) continue;
    for (const x of members) if (!within(slot, supplied[slot](x))) { culprits.push(slot); break; }
  }
  // supplied verdict
  const admitted = members.filter(x => con(supplied.S(x), supplied.T(x)));
  const suppliedField = [...new Set(admitted.map(bool))].sort().map(v => v ? 'yes' : 'no');
  // completion-relative readings: choose, per member, any reading within the contracts
  const possible = new Set(), forced = new Set();
  for (const x of members) {
    const opts_ = []; for (const S of readings.S) for (const T of readings.T) opts_.push([S, T]);
    const adm = opts_.filter(([S, T]) => con(S, T));
    if (adm.length) possible.add(x ? 'yes' : 'no');
    if (adm.length === opts_.length) forced.add(x ? 'yes' : 'no');
  }
  const invariant = [...possible].every(a => forced.has(a));
  const faithfulField = [...possible].sort();
  return { essential, culprits, suppliedField, possible: [...possible].sort(), forced: [...forced].sort(), invariant, faithfulField,
    status: culprits.length ? 'refused' : (invariant ? 'adequate' : 'unresolved') };
};

/* ---------- Chapter 13: partial presentations, sandwich vs brute force ---------- */
// nodes: R (return duct, point), C (chase: point | open), P (supply plenum, point), H (outside).
// opts: cOpen, closedDucts (R and P boundaries claimed closed), scopeKnown (possible declared on R->C and C->P),
//       direct: 'none'|'possible'|'excluded' (R->P), len (1|2)
Core.presentation = function (o) {
  const closed = { R: !!o.closedDucts, P: !!o.closedDucts, C: false, H: false };
  const decl = { possible: new Set(), known: new Set(['R>C', 'C>P']), excluded: new Set() };
  if (o.scopeKnown) { decl.possible.add('R>C'); decl.possible.add('C>P'); }
  if (o.direct === 'possible') decl.possible.add('R>P');
  if (o.direct === 'excluded') decl.excluded.add('R>P');
  const licensed = (x, y) => {
    const k = x + '>' + y;
    if (decl.excluded.has(k)) return false;
    if ((closed[x] || closed[y]) && !decl.possible.has(k)) return false;
    return true;
  };
  const consistent = [...decl.known].every(k => licensed(k[0], k[2]));
  if (!consistent) return { verdict: 'empty', consistent: false, top: null, bot: null, brute: 'empty' };
  const within = (adj, from, to, L) => { // some leaf in `from` reaches some leaf in `to` by 1..L edges
    let frontier = new Set(from), seen = new Set(from);
    for (let step = 1; step <= L; step++) {
      const nxt = new Set();
      for (const u of frontier) for (const v of (adj[u] || [])) nxt.add(v);
      for (const v of nxt) if (to.includes(v)) return true;
      frontier = nxt;
    }
    return false;
  };
  // TOP: one leaf per holder, outside hub, every licensed connection
  const topAdj = {}; const addE = (adj, a, b) => { (adj[a] = adj[a] || []).push(b); };
  const topNodes = ['R', 'C', 'P', 'H'];
  for (const x of topNodes) for (const y of topNodes) if (x !== y && licensed(x, y)) addE(topAdj, x, y);
  const topYes = within(topAdj, ['R'], ['P'], o.len);
  // BOTTOM: settled points, one core leaf per holder, one attachment leaf per known connection at an open holder
  const botAdj = {};
  const leafOf = (ref, k) => (ref === 'C' && o.cOpen) ? 'C:' + k : ref; // point: one shared leaf
  addE(botAdj, leafOf('R', 'R>C'), leafOf('C', 'R>C'));
  addE(botAdj, leafOf('C', 'C>P'), leafOf('P', 'C>P'));
  const botYes = within(botAdj, ['R'], ['P'], o.len);
  const poss = { yes: topYes, no: !botYes };
  const field = []; if (poss.yes) field.push('yes'); if (poss.no) field.push('no');
  const verdict = field.length === 2 ? 'under' : ('determined ' + field[0]);
  // BRUTE FORCE over completions with up to 3 leaves for an open C and 0..1 outside leaves
  const bf = new Set();
  const kmax = o.cOpen ? 3 : 1;
  for (let k = 1; k <= kmax; k++) for (const hubN of [0, 1]) {
    const cl = []; for (let i = 0; i < k; i++) cl.push('C' + i);
    const E = []; // candidate edges
    for (const c of cl) { if (licensed('R', 'C')) E.push(['R', c]); if (licensed('C', 'P')) E.push([c, 'P']); }
    if (licensed('R', 'P')) E.push(['R', 'P']);
    if (hubN && licensed('R', 'H')) E.push(['R', 'H']);
    if (hubN && licensed('H', 'P')) E.push(['H', 'P']);
    for (let m = 0; m < (1 << E.length); m++) {
      const chosen = E.filter((_, i) => (m >> i) & 1);
      // known connections realized: some R leaf -> some C leaf; some C leaf -> P
      const knownRC = chosen.some(e => e[0] === 'R' && e[1].startsWith('C'));
      const knownCP = chosen.some(e => e[0].startsWith('C') && e[1] === 'P');
      if (!knownRC || !knownCP) continue;
      const adj = {}; for (const e of chosen) addE(adj, e[0], e[1]);
      bf.add(within(adj, ['R'], ['P'], o.len) ? 'yes' : 'no');
    }
  }
  const bruteField = [...bf].sort().reverse();
  return { verdict, consistent: true, field, poss, topYes, botYes, top: { adj: topAdj }, bot: { adj: botAdj }, brute: bruteField };
};

/* ---------- Book II: heater organization (constituent vs member) ---------- */
Core.heater = function (o) {
  // o.mode: 'collapsed' | 'orthogonal'; o.ventEmpty
  const fuel = ['g', 'e'], vent = o.ventEmpty ? [] : ['a', 'p'];
  const constituents = ['g', 'e'].concat(['a', 'p']);
  let meaning;
  if (o.mode === 'collapsed') meaning = fuel.concat(vent).map(x => [x]);
  else { meaning = []; for (const f of fuel) for (const v of vent) meaning.push([f, v]); }
  const isMember = b => meaning.some(t => t.length === 1 && t[0] === b);
  return { constituents, meaning, isMember, partitioned: o.mode === 'orthogonal' };
};

/* ---------- Book II: four lifts of a relation between wholes ---------- */
Core.lifts = function (A, B, R) {
  // R: set of 'ai|bj' strings
  const rel = (a, b) => R.has(a + '|' + b);
  const some = A.some(a => B.some(b => rel(a, b)));
  const every = A.every(a => B.every(b => rel(a, b)));
  const covAB = A.every(a => B.some(b => rel(a, b)));
  const covBA = B.every(b => A.some(a => rel(a, b)));
  // matching: injective assignment of each a in A to a related b (Hall); brute force
  let matching = false;
  const rec = (i, used) => { if (i === A.length) return true; for (const b of B) if (rel(A[i], b) && !used.has(b)) { used.add(b); if (rec(i + 1, used)) { used.delete(b); return true; } used.delete(b); } return false; };
  matching = rec(0, new Set());
  return { some, every, cov: covAB, covBack: covBA, matching };
};

/* ---------- Book II: perspectives, cells, listing marker ---------- */
Core.cells = function (bearers, classes) {
  // bearers: [{id, sig:[classIndexPerPerspective or -1]}]
  const sigs = new Set(); for (const b of bearers) sigs.add(b.sig.join(','));
  return [...sigs];
};
Core.listing = function (o) {
  // classification: perspectives Fuel {Gas, Electric}, Vent {Atm, Power}; listed bearers 1..5
  const table = { 1: { Fuel: 'Gas', Vent: 'Atm' }, 2: { Fuel: 'Electric', Vent: 'Power' }, 3: { Fuel: 'Gas', Vent: 'Power' }, 4: { Fuel: 'Electric' /* no Vent class */ } };
  const listed = new Set(o.listed);
  const cls = o.cls; // {persp, name}
  const cand = o.candidates;
  const unlisted = cand.filter(b => !listed.has(b));
  const unclass = cand.filter(b => listed.has(b) && !(table[b] && table[b][cls.persp]));
  let marker;
  if (unlisted.length) marker = { kind: 'unlisted', bs: unlisted };
  else if (unclass.length) marker = { kind: 'unclassifiedAlong', bs: unclass };
  else marker = { kind: 'listed' };
  const inClass = b => listed.has(b) && table[b] && table[b][cls.persp] === cls.name;
  const ans = [...new Set(cand.map(b => inClass(b) ? 'yes' : 'no'))].sort().reverse();
  return { marker, ans, inClass, table };
};

/* ---------- the landing case (Book II chapter 8) ---------- */
Core.landing = function () {
  const NAMES = ['p1', 'p2', 'q', 'a1', 'a2'];
  const CLASSES = ['body', 'liner', 'exterior'];
  const rows = {
    length: 5 * 32 * 243 * 5 * 2,
    at(i) {
      const b = i % 2; i = (i - b) / 2; const r = i % 5; i = (i - r) / 5; const c = i % 243; i = (i - c) / 243;
      const s = i % 32; const L = (i - s) / 32;
      const cls = []; let cc = c; for (let k = 0; k < 5; k++) { cls.push(cc % 3); cc = Math.floor(cc / 3); }
      return { L, s, cls, r, b };
    },
  };
  const inS = (row, i) => (row.s >> i) & 1;
  const premises = [
    { id: 'lic', name: 'licensing', text: 'The occurrence does not land on q.', pred: w => w.L !== 2 },
    { id: 'compat', name: 'compatibility', text: 'The outside’s readout is the landing, and its air-supply bit is the air-supply classification at the landing.', pred: w => w.r === w.L && w.b === inS(w, w.L) },
    { id: 'evid', name: 'outside evidence', text: 'The outside’s air-supply bit is set.', pred: w => w.b === 1 },
    { id: 'persp', name: 'perspective', text: 'p1 is not in the air-supply whole S.', pred: w => !inS(w, 0) },
    { id: 'interior', name: 'interior', text: 'Every anonymous portion of the region’s open interior is a liner.', pred: w => w.cls[3] === 1 && w.cls[4] === 1 },
    { id: 'typed', name: 'typed relation', text: 'The classes obey the typed relation: a liner is not in S; an exterior portion is.', pred: w => { for (let i = 0; i < 5; i++) { if (w.cls[i] === 1 && inS(w, i)) return false; if (w.cls[i] === 2 && !inS(w, i)) return false; } return true; } },
    // variant premise (not in the six): p2 is not in S
    { id: 'p2out', name: 'second non-membership', text: 'p2 is not in the air-supply whole S.', pred: w => !inS(w, 1) },
  ];
  const cat = w => (w.L < 3 ? NAMES[w.L] : 'unnamed');
  const questions = [{ id: 'land', answers: ['p1', 'p2', 'q', 'unnamed'], f: cat }];
  const lab = Core.makeLab(rows, premises, questions);
  return { lab, NAMES, CLASSES, rows };
};

if (typeof module !== 'undefined' && module.exports) module.exports = Core; else root.Core = Core;
})(typeof window !== 'undefined' ? window : globalThis);

