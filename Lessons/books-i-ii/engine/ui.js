/* UI engine: slides, navigation, predict blocks, quiz rounds, transfer exercises, Go deeper. */
(function () {
'use strict';
const App = window.App = { slides: [], acts: [], cases: {}, predicts: {}, rounds: {}, mounts: {}, score: {} };
const $ = (s, el) => (el || document).querySelector(s);
const $$ = (s, el) => Array.from((el || document).querySelectorAll(s));
App.$ = $; App.$$ = $$;
App.esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
App.h = function (tag, attrs, ...kids) {
  const e = document.createElement(tag);
  for (const k in (attrs || {})) { if (k === 'class') e.className = attrs[k]; else if (k.startsWith('on')) e.addEventListener(k.slice(2), attrs[k]); else if (k === 'html') e.innerHTML = attrs[k]; else e.setAttribute(k, attrs[k]); }
  for (const c of kids.flat()) if (c != null) e.append(c.nodeType ? c : document.createTextNode(c));
  return e;
};
const store = { get(k) { try { return localStorage.getItem('cascade-lesson:' + k); } catch (e) { return null; } }, set(k, v) { try { localStorage.setItem('cascade-lesson:' + k, v); } catch (e) { /* offline files may refuse storage */ } }, keys() { try { return Object.keys(localStorage).filter(k => k.startsWith('cascade-lesson:')).map(k => k.slice(15)); } catch (e) { return []; } }, del(k) { try { localStorage.removeItem('cascade-lesson:' + k); } catch (e) { /* ignore */ } } };
App.store = store;

/* ---- small vocabulary ---- */
const CHIPS = { p: 'Book proves', e: 'Example supplies', s: 'Supplied, not proved', o: 'Open / not established', m: 'My teaching reading' };
App.chip = k => `<span class="chip ${k}">${CHIPS[k]}</span>`;
App.claim = (k, html) => `<div class="claim">${App.chip(k)} ${html}</div>`;
const fieldNames = f => f.map(x => (typeof x === 'string' ? x : (x.a !== undefined ? x.a : String(x))));
App.verdict = function (v, opts) {
  opts = opts || {};
  const L = x => '<b>' + App.esc(x) + '</b>';
  if (v.kind === 'empty') return '<span class="v emp">No admissible situation</span>';
  if (v.kind === 'refused') return '<span class="v ref">Refused: ' + App.esc(v.reason || 'out of scope') + '</span>';
  if (v.kind === 'determined') return '<span class="v det">Determined ' + L(v.answer) + '</span>';
  const f = fieldNames(v.field);
  return '<span class="v und">Underdetermined</span> <span class="muted small">possible: ' + f.map(x => '<span class="pill">' + App.esc(x) + '</span>').join('') + '</span>';
};
App.fieldHTML = f => '{' + fieldNames(f).map(App.esc).join(', ') + '}';
App.src = function (items) { return '<p class="srcs"><b>Where in the book.</b> ' + items.join(' · ') + '</p>'; };
App.c = n => '<code>' + n + '</code>';

/* ---- slide registry ---- */
App.act = (id, title) => App.acts.push({ id, title });
App.slide = function (s) { App.slides.push(s); return s; };

/* ---- predict blocks: a question, options with the reason each tempts, and content revealed afterwards ---- */
App.predict = function (id, q, options, cfg) {
  App.predicts[id] = { q, options, cfg: cfg || {} };
  return `<div class="predict" data-pid="${id}"><div class="say q">${q}</div><div class="opts"></div><div class="fb hide"></div></div>`;
};
function mountPredicts(root) {
  $$('.predict', root).forEach(box => {
    if (box.dataset.ready) return; box.dataset.ready = 1;
    const p = App.predicts[box.dataset.pid]; const opts = $('.opts', box), fb = $('.fb', box);
    p.options.forEach((o, i) => {
      const b = App.h('button', { class: 'opt', html: o.t });
      b.addEventListener('click', () => {
        $$('.opt', box).forEach((x, j) => { x.disabled = true; if (p.options[j].ok) x.classList.add('ok'); });
        if (!o.ok) b.classList.add('no');
        fb.className = 'fb ' + (o.ok ? 'good' : 'bad'); fb.innerHTML = (o.ok ? '<b>Yes.</b> ' : '<b>Not quite.</b> ') + o.why + (p.cfg.after ? '<div style="margin-top:.4em">' + p.cfg.after + '</div>' : '');
        box.dataset.done = 1; App.store.set('pred:' + box.dataset.pid, String(i));
        $$('[data-after="' + box.dataset.pid + '"]', root).forEach(e => e.classList.remove('hide'));
        if (p.cfg.onPick) p.cfg.onPick(o.ok, i);
      });
      opts.append(b);
    });
  });
}
App.mountPredicts = mountPredicts;

/* ---- Go deeper ---- */
App.deeper = function (html) {
  return `<div class="deeper"><button type="button"><span>Go deeper: exact sources and formal detail</span><span class="car">▾</span></button><div class="in">${html}</div></div>`;
};

/* ---- quiz rounds ---- */
App.round = function (id, cfg) { App.rounds[id] = cfg; return `<div class="round" data-rid="${id}"></div>`; };
function mountRound(box) {
  const cfg = App.rounds[box.dataset.rid]; const st = { i: 0, res: [] };
  const n = cfg.qs.length;
  function draw() {
    box.innerHTML = '';
    const hd = App.h('div', { class: 'hd' }, App.h('div', { html: `<span class="kicker">Quiz round · ${n} connected questions</span><h2 style="margin:.1em 0">${cfg.title}</h2>` }),
      App.h('div', { class: 'pips' }, cfg.qs.map((q, k) => App.h('span', { class: 'pip ' + (st.res[k] === true ? 'ok' : st.res[k] === false ? 'no' : '') + (k === st.i ? ' cur' : '') }))));
    box.append(hd);
    if (st.i >= n) return summary();
    const q = cfg.qs[st.i];
    if (st.i === 0 && cfg.intro) box.append(App.h('p', { class: 'muted', html: cfg.intro }));
    box.append(App.h('div', { class: 'kicker', html: `Question ${st.i + 1} of ${n} · ${q.kind}` }));
    if (q.transfer) return transfer(q);
    box.append(App.h('div', { class: 'say q', html: q.prompt }));
    if (q.setup) box.append(App.h('div', { class: 'board', html: q.setup }));
    const opts = App.h('div', { class: 'opts predict' }); const fb = App.h('div', { class: 'fb hide' });
    q.options.forEach(o => {
      const b = App.h('button', { class: 'opt', html: o.t });
      b.addEventListener('click', () => {
        $$('.opt', opts).forEach((x, j) => { x.disabled = true; if (q.options[j].ok) x.classList.add('ok'); });
        if (!o.ok) b.classList.add('no');
        st.res[st.i] = !!o.ok; fb.className = 'fb ' + (o.ok ? 'good' : 'bad');
        fb.innerHTML = (o.ok ? '<b>Right.</b> ' : '<b>That one is tempting, and here is why it fails.</b> ') + o.why + (q.explain ? '<p>' + q.explain + '</p>' : '');
        next.classList.remove('hide'); hd.querySelectorAll('.pip')[st.i].className = 'pip ' + (o.ok ? 'ok' : 'no') + ' cur';
      });
      opts.append(b);
    });
    const next = App.h('button', { class: 'btn pri hide', html: st.i + 1 < n ? 'Next question →' : 'See the round →', onclick: () => { st.i++; draw(); } });
    box.append(opts, fb, App.h('div', { style: 'margin-top:10px' }, next));
  }
  function transfer(q) {
    const c = App.cases[q.transfer];
    box.append(App.h('p', { class: 'muted', html: q.lead }));
    const holder = App.h('div'); box.append(holder);
    App.mountTransfer(holder, c);
    const next = App.h('button', { class: 'btn pri', style: 'margin-top:12px', html: 'Finish the round →', onclick: () => { st.res[st.i] = null; st.i++; draw(); } });
    box.append(next);
  }
  function summary() {
    const scored = cfg.qs.map((q, k) => [q, st.res[k]]).filter(([q]) => !q.transfer);
    const good = scored.filter(([, r]) => r === true).length;
    const missed = scored.filter(([, r]) => r === false);
    box.append(App.h('p', { class: 'lede', html: `<b>${good} of ${scored.length}</b> predictions held. The transfer exercise is not scored: its point is the reading you wrote against mine.` }));
    if (missed.length) box.append(App.h('div', { class: 'board', html: '<b>Worth another look:</b><ul>' + missed.map(([q]) => `<li>${q.revisit}</li>`).join('') + '</ul>' }));
    else box.append(App.h('p', { html: 'Nothing to revisit. Carry the transfer exercise forward: the question to keep asking of any record is <i>which premise is doing the work, and who supplied it?</i>' }));
    box.append(App.h('button', { class: 'btn', html: 'Retake the round', onclick: () => { st.i = 0; st.res = []; draw(); } }));
    App.score[box.dataset.rid] = { good, of: scored.length };
  }
  draw();
}

/* ---- transfer exercise: original and a neutral question first, my reading afterwards ---- */
App.mountTransfer = function (el, c) {
  const key = c.id;
  const mk = (k, label) => `<label class="small"><b>${label}</b></label><textarea class="ta" data-k="${k}" placeholder="Write it down before you open my reading."></textarea>`;
  el.innerHTML = `
    <div class="board">
      <div class="small muted">Case bank record <code>${c.id}</code> · family <code>${c.family}</code> · slot “${c.slot}” · batch ${c.batch}</div>
      <h3 style="margin-top:.3em">The original, as the bank holds it</h3>
      <div class="orig">${App.esc(c.original)}</div>
      <h3>A neutral question</h3>
      <p class="say q">Taking only what the record gives you, write down <b>what follows</b>, <b>what remains open</b>, and <b>a plausible rival reading</b>. If another fact is needed to settle something, say which. That is a good answer.</p>
      ${mk('follows', 'What follows')}${mk('open', 'What remains open (and which further fact would settle it)')}${mk('rival', 'A plausible rival reading')}
      <p><button type="button" class="btn pri" data-reveal>Reveal my reading</button> <span class="small muted">Your notes stay in this browser only.</span></p>
    </div>
    <div class="reading hide"></div>`;
  $$('.ta', el).forEach(t => { const v = store.get('ta:' + key + ':' + t.dataset.k); if (v) t.value = v; t.addEventListener('input', () => store.set('ta:' + key + ':' + t.dataset.k, t.value)); });
  $('[data-reveal]', el).addEventListener('click', () => {
    const r = $('.reading', el); r.classList.remove('hide');
    r.innerHTML = `<div class="board" style="margin-top:12px">
      <div class="kicker">My reading of ${c.id}</div>
      <p>${App.chip('m')} <span class="small">Translated by hand from the books’ definitions. I did not run the Lean library, so none of this is output of <code>Cascade.ask</code>. Facts I introduced are listed, each with its source.</span></p>
      ${c.reading}
    </div>`;
    r.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
  });
};

/* ---- shell ---- */
let cur = -1;
function slideEl(i) { return document.getElementById('sl-' + App.slides[i].id); }

/* ---- reader notes: per-slide text and quick tags, kept in this browser, exportable as Markdown ---- */
const NOTE_TAGS = [['rough', 'Rough or confusing'], ['wrong', 'Looks wrong'], ['slow', 'Too dense'], ['thin', 'Too thin'], ['good', 'Works well']];
function getNote(id) { try { return JSON.parse(store.get('note:' + id) || 'null') || { t: '', tags: [] }; } catch (e) { return { t: '', tags: [] }; } }
function setNote(id, n) { if (!n.t.trim() && !n.tags.length) store.del('note:' + id); else { n.at = Date.now(); store.set('note:' + id, JSON.stringify(n)); } updateNoteCount(); schedulePush(); }
function noteIds() { return App.slides.map(s => s.id).filter(id => { const n = getNote(id); return n.t.trim() || n.tags.length; }); }
function updateNoteCount() { const b = $('#btn-notes'); if (b) b.textContent = 'Notes (' + noteIds().length + ')'; }

/* ---- shared feedback: when the published artifact can reach its database, each reader's notes are also sent
   (debounced) to feedback/<their id>, which only Will can read in full. Offline copies and view-only readers fall back
   to local notes plus copy-as-Markdown. ---- */
const Sync = { db: null, ref: null, uid: null, admin: false, state: 'local', when: '', t: null, busy: false, dirty: false, exists: false };
function syncText() {
  return { local: 'Saved in this browser only. This copy cannot send to Will: open Notes and use “Copy all as Markdown”.',
    ready: 'Your notes are sent to Will automatically as you write.',
    sending: 'Sending to Will…',
    ok: '✓ Sent to Will' + (Sync.when ? ' at ' + Sync.when : '') + '. Still saved here too.',
    readonly: 'Saved in this browser only. Your access here is view-only, so it cannot send to Will: open Notes and use “Copy all as Markdown”.',
    error: 'Could not reach the server just now. Kept in this browser; will retry.' }[Sync.state];
}
function paintSync() { $$('.syncline').forEach(e => { e.textContent = syncText(); }); }
function setSync(st, when) { Sync.state = st; if (when) Sync.when = when; paintSync(); }
function schedulePush() {
  if (!Sync.ref || Sync.state === 'readonly') return;
  Sync.dirty = true; clearTimeout(Sync.t); Sync.t = setTimeout(pushNow, 1500);
}
async function pushNow() {
  if (!Sync.ref || !Sync.dirty) return;
  if (Sync.busy) { Sync.t = setTimeout(pushNow, 800); return; }
  const ids = noteIds();
  if (!ids.length && !Sync.exists) { Sync.dirty = false; return; }
  Sync.busy = true; Sync.dirty = false; setSync('sending');
  const notes = {};
  ids.forEach(id => { const n = getNote(id), i = App.slides.findIndex(s => s.id === id); notes[id] = { t: n.t, tags: n.tags, at: n.at || 0, n: i + 1, title: App.slides[i].title.replace(/<[^>]+>/g, '') }; });
  try {
    await Sync.ref.set({ v: 1, name: store.get('note-name') || '', count: ids.length, updatedAt: new Date().toISOString(), notes });
    Sync.exists = true; setSync('ok', new Date().toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' }));
  } catch (e) {
    if (e && e.code === 'invalid_argument') setSync('readonly');
    else { Sync.dirty = true; setSync('error'); clearTimeout(Sync.t); Sync.t = setTimeout(pushNow, 15000); }
  }
  Sync.busy = false;
}
async function syncInit() {
  try {
    if (!window.claude || typeof claude.use !== 'function') return;
    const [db, user] = await Promise.all([claude.use('db'), claude.use('user')]);
    if (!db || !user) return;
    const uid = await user.id(); if (!uid) return;
    Sync.db = db; Sync.uid = uid; Sync.ref = db.doc('feedback/' + uid);
    try { Sync.admin = !!(await user.canEdit()); } catch (e) { /* not told */ }
    let cw = null; try { cw = await user.can('data.write'); } catch (e) { /* not told */ }
    let snap = null; try { snap = await Sync.ref.get(); } catch (e) { /* offline or unreadable */ }
    if (snap && snap.exists) {
      Sync.exists = true;
      const d = snap.data() || {}, rn = d.notes || {}; let pulled = false;
      if (d.name && !store.get('note-name')) store.set('note-name', d.name);
      Object.keys(rn).forEach(id => {
        if (!App.slides.some(s => s.id === id)) return;
        const l = getNote(id), r = rn[id] || {};
        if (!(l.t.trim() || l.tags.length) || (r.at || 0) > (l.at || 0)) { store.set('note:' + id, JSON.stringify({ t: r.t || '', tags: r.tags || [], at: r.at || 0 })); pulled = true; }
      });
      if (pulled) { updateNoteCount(); $$('.notes').forEach(b => mountNotes(b, b.dataset.notes)); }
    }
    if (cw === false) { setSync('readonly'); return; }
    setSync('ready');
    if (noteIds().length) { Sync.dirty = true; pushNow(); }
  } catch (e) { /* stay local */ }
}
async function loadInbox(box) {
  box.innerHTML = '<p class="small muted">Loading partner feedback…</p>';
  let docs = [];
  try { const q = await Sync.db.collection('feedback').get(); docs = q.docs.filter(d => d.exists).map(d => ({ id: d.id, d: d.data() || {} })); }
  catch (e) { box.innerHTML = '<p class="small muted">Could not load partner feedback just now.</p>'; return; }
  docs.sort((a, b) => String(b.d.updatedAt || '').localeCompare(String(a.d.updatedAt || '')));
  const md = () => { const out = ['# Partner feedback on the Cascade Books I–II lesson', '']; docs.forEach(x => { out.push('## ' + (x.d.name || '(no name)') + (x.id === Sync.uid ? ' (you)' : '') + ' · ' + String(x.d.updatedAt || '').slice(0, 10), '');
    Object.values(x.d.notes || {}).sort((a, b) => (a.n || 0) - (b.n || 0)).forEach(n => { out.push('### ' + n.n + '. ' + n.title); if ((n.tags || []).length) out.push('Flags: ' + n.tags.map(k => (NOTE_TAGS.find(t => t[0] === k) || [0, k])[1]).join(', ')); if ((n.t || '').trim()) out.push('', n.t.trim()); out.push(''); }); }); return out.join('\n'); };
  box.innerHTML = `<h4 style="margin:.6em 0 .2em">Partner feedback (${docs.length} reader${docs.length === 1 ? '' : 's'})</h4><p class="small muted">Only you can see this section.</p>` +
    (docs.length ? `<div style="margin:6px 0"><button class="btn sm" id="inb-copy">Copy all partner feedback as Markdown</button> <span class="small muted" id="inb-msg"></span></div>` : '<p class="small muted">Nothing has arrived yet. A partner’s notes reach this box only if they are signed in to Claude and you have shared the artifact with them as a Contributor.</p>') +
    docs.map(x => { const ns = Object.values(x.d.notes || {}).sort((a, b) => (a.n || 0) - (b.n || 0));
      return `<div class="card" style="margin:6px 0"><b>${App.esc(x.d.name || '(no name)')}</b>${x.id === Sync.uid ? ' <span class="pill">you</span>' : ''} <span class="small muted">· ${ns.length} note${ns.length === 1 ? '' : 's'} · ${App.esc(String(x.d.updatedAt || '').replace('T', ' ').slice(0, 16))} UTC</span>` +
        ns.map(n => { const sl = App.slides[(n.n || 1) - 1], id = sl && sl.title.replace(/<[^>]+>/g, '') === n.title ? sl.id : (App.slides.find(s => s.title.replace(/<[^>]+>/g, '') === n.title) || {}).id;
          return `<div style="margin:6px 0 0 8px"><a href="#${id || ''}" ${id ? `data-go="${id}"` : ''}><b>${n.n}. ${App.esc(n.title)}</b></a> ${(n.tags || []).map(k => `<span class="pill">${App.esc((NOTE_TAGS.find(t => t[0] === k) || [0, k])[1])}</span>`).join('')}<div class="small">${App.esc(n.t || '').replace(/\n/g, '<br>')}</div></div>`; }).join('') + '</div>'; }).join('');
  $$('a[data-go]', box).forEach(a => a.addEventListener('click', e => { e.preventDefault(); $('.notespanel').classList.remove('open'); App.goId(a.dataset.go); }));
  const c = $('#inb-copy', box); if (c) c.onclick = () => { const m = $('#inb-msg', box), text = md(); try { navigator.clipboard.writeText(text).then(() => { m.textContent = 'Copied.'; }, () => { m.textContent = 'Copy blocked here.'; }); } catch (e) { m.textContent = 'Copy blocked here.'; } };
}
function mountNotes(box, id) {
  const n = getNote(id);
  box.innerHTML = `<div class="small"><b>✎ Your notes on this slide</b></div>
    <div class="small muted syncline">${syncText()}</div>${store.get('note-name') ? '' : '<div class="small" style="margin:4px 0"><input class="nm" style="padding:4px 6px;width:min(280px,90%)" placeholder="Your name, so Will knows who wrote this"></div>'}
    <div class="tog">${NOTE_TAGS.map(([k, l]) => `<button type="button" data-tag="${k}" class="${n.tags.includes(k) ? 'on' : ''}">${l}</button>`).join('')}</div>
    <textarea class="ta" rows="3" placeholder="What did you think? Where did you get lost, or disagree? Be as blunt as you like."></textarea>`;
  const ta = $('textarea', box); ta.value = n.t;
  const nm = $('input.nm', box); if (nm) nm.addEventListener('input', () => { store.set('note-name', nm.value); Sync.dirty = true; schedulePush(); });
  ta.addEventListener('input', () => { const c = getNote(id); c.t = ta.value; setNote(id, c); });
  $$('button[data-tag]', box).forEach(b => b.addEventListener('click', () => { const c = getNote(id); const k = b.dataset.tag; c.tags = c.tags.includes(k) ? c.tags.filter(x => x !== k) : c.tags.concat([k]); setNote(id, c); b.classList.toggle('on'); }));
}
function notesMarkdown() {
  const who = ($('#note-name') && $('#note-name').value.trim()) || '(no name)';
  const out = ['# Notes on the Cascade Books I–II lesson', '', 'From: ' + who, 'Date: ' + new Date().toISOString().slice(0, 10), ''];
  const ids = noteIds(); if (!ids.length) out.push('(no notes yet)');
  ids.forEach(id => { const i = App.slides.findIndex(s => s.id === id), s = App.slides[i], n = getNote(id);
    out.push('## ' + (i + 1) + '. ' + s.title.replace(/<[^>]+>/g, '') + '  (#' + id + ')');
    if (n.tags.length) out.push('Flags: ' + n.tags.map(k => NOTE_TAGS.find(t => t[0] === k)[1]).join(', '));
    if (n.t.trim()) out.push('', n.t.trim()); out.push(''); });
  return out.join('\n');
}
function openNotesPanel() {
  const p = $('.notespanel'); p.classList.add('open');
  const ids = noteIds();
  p.innerHTML = `<div style="display:flex;justify-content:space-between;align-items:center"><h3 style="margin:0">Your notes</h3><button class="btn sm" id="np-close">Close</button></div>
    <p class="small muted">Write notes under any slide (“✎ Your notes on this slide”, at the bottom) and flag rough spots with the buttons. Put your name below. Where this page can reach its server, your notes go to Will by themselves; otherwise copy everything and paste it into a message to Will.</p>
    <p class="small syncline muted">${syncText()}</p>
    <input id="note-name" class="ta" style="min-height:0;padding:6px" placeholder="Your name" value="${App.esc(store.get('note-name') || '')}">
    <div style="margin:8px 0"><button class="btn pri" id="np-copy">Copy all as Markdown</button> <span class="small muted" id="np-msg"></span></div>
    <div>${ids.length ? ids.map(id => { const i = App.slides.findIndex(s => s.id === id), n = getNote(id); return `<div class="card" style="margin:6px 0"><a href="#${id}" data-go="${id}"><b>${i + 1}. ${App.slides[i].title.replace(/<[^>]+>/g, '')}</b></a> ${n.tags.map(k => `<span class="pill">${NOTE_TAGS.find(t => t[0] === k)[1]}</span>`).join('')}<div class="small">${App.esc(n.t).replace(/\n/g, '<br>')}</div></div>`; }).join('') : '<p class="muted">No notes yet.</p>'}</div>
    <textarea id="np-text" class="ta hide" rows="8" readonly></textarea>
    <div id="np-inbox"></div>`;
  if (Sync.admin && Sync.db) loadInbox($('#np-inbox'));
  $('#np-close').onclick = () => p.classList.remove('open');
  $('#note-name').addEventListener('input', e => { store.set('note-name', e.target.value); Sync.dirty = true; schedulePush(); });
  $$('a[data-go]', p).forEach(a => a.addEventListener('click', e => { e.preventDefault(); p.classList.remove('open'); App.goId(a.dataset.go); }));
  $('#np-copy').onclick = () => {
    const md = notesMarkdown(); const m = $('#np-msg'); const ta = $('#np-text');
    const manual = () => { ta.classList.remove('hide'); ta.value = md; ta.focus(); ta.select(); m.textContent = 'Copy blocked here: the text is selected below, press Ctrl/Cmd+C.'; };
    try { navigator.clipboard.writeText(md).then(() => { m.textContent = 'Copied. Paste it into a message to Will.'; }, manual); } catch (e) { manual(); }
  };
}
App.openNotes = openNotesPanel;
function fillSlide(sec, s) {
  const html = typeof s.html === 'function' ? s.html() : s.html;
  sec.innerHTML = `<div class="kicker">${App.acts.find(a => a.id === s.act).title}${s.kicker ? ' · ' + s.kicker : ''}<button type="button" class="btn sm rst" style="float:right" data-reset="${s.id}" title="Clear this slide’s answers and notes, and start it over">↺ Reset this slide</button></div><h2>${s.title}</h2>${html}${s.deeper ? App.deeper(s.deeper) : ''}<div class="notes" data-notes="${s.id}"></div>`;
  (App.mountFeedback || mountNotes)($('.notes', sec), s.id);   // hosted: reader feedback (feedback.js)
  $$('.deeper > button', sec).forEach(b => b.addEventListener('click', () => { const d = b.parentElement; d.classList.toggle('open'); $('.car', b).textContent = d.classList.contains('open') ? '▴' : '▾'; }));
  $('[data-reset]', sec).addEventListener('click', () => resetSlides([s.id], true));
}
function slideKeys(sec) {
  const k = [];
  $$('.predict[data-pid]', sec).forEach(p => k.push('pred:' + p.dataset.pid));
  $$('.round[data-rid]', sec).forEach(r => { const cfg = App.rounds[r.dataset.rid]; cfg.qs.forEach(q => { if (q.transfer) ['follows', 'open', 'rival'].forEach(t => k.push('ta:' + q.transfer + ':' + t)); }); });
  if ($('#explain-ta', sec)) k.push('explain');
  return k;
}
function resetSlides(ids, stay) {
  ids.forEach(id => {
    const i = App.slides.findIndex(s => s.id === id); const sec = slideEl(i);
    slideKeys(sec).forEach(k => store.del(k));
    sec.dataset.mounted = ''; delete sec.dataset.mounted; fillSlide(sec, App.slides[i]);
    if (i === cur) mountSlide(i);
  });
  if (stay) window.scrollTo(0, 0);
}
function resetPart(actId) { resetSlides(App.slides.filter(s => s.act === actId).map(s => s.id)); }
function resetAll() { App.slides.forEach((s, i) => { slideKeys(slideEl(i)).forEach(k => store.del(k)); }); store.keys().filter(k => /^(pred|ta|explain)/.test(k)).forEach(k => store.del(k)); resetSlides(App.slides.map(s => s.id)); go(0); }
function dialog(msg, onYes) {
  const d = App.h('div', { class: 'toc open', style: 'position:fixed;inset:0;margin:auto;max-width:420px;height:fit-content;z-index:50;padding:18px;border:2px solid var(--ink,#222)' }, App.h('p', { html: msg }),
    App.h('button', { class: 'btn pri', html: 'Yes, reset', onclick: () => { d.remove(); onYes(); } }), ' ', App.h('button', { class: 'btn', html: 'Cancel', onclick: () => d.remove() }));
  document.body.append(d);
}
App.resetPart = resetPart;
function render() {
  const main = $('main'); main.innerHTML = '';
  App.slides.forEach((s, i) => { const sec = App.h('section', { class: 'slide', id: 'sl-' + s.id }); main.append(sec); fillSlide(sec, s); });
  // acts chips
  const acts = $('.acts'); acts.innerHTML = '';
  App.acts.forEach(a => { const first = App.slides.findIndex(s => s.act === a.id); acts.append(App.h('button', { class: 'act', 'data-act': a.id, title: a.title, onclick: () => go(first), html: a.short || a.title })); });
  // toc
  const toc = $('.toc'); toc.innerHTML = '';
  toc.append(App.h('button', { class: 'btn sm', html: '↺ Reset the whole lesson', onclick: () => dialog('Clear <b>all</b> answers and exercise notes and return to the start? (Your reader notes for Will are kept.)', resetAll) }));
  App.acts.forEach(a => { toc.append(App.h('h4', { html: a.title + ' ' }, App.h('button', { class: 'btn sm', style: 'margin-left:6px', html: '↺ reset part', onclick: () => dialog('Clear answers and exercise notes for <b>' + a.title + '</b> and start it over?', () => resetPart(a.id)) }))); App.slides.forEach((s, i) => { if (s.act === a.id) toc.append(App.h('a', { href: '#' + s.id, 'data-i': i, html: s.title.replace(/<[^>]+>/g, ''), onclick: e => { e.preventDefault(); go(i); toc.classList.remove('open'); } })); }); });
}
function mountSlide(i) {
  const el = slideEl(i), s = App.slides[i]; if (el.dataset.mounted) return; el.dataset.mounted = 1; mountPredicts(el);
  $$('.round', el).forEach(mountRound);
  $$('[data-widget]', el).forEach(w => { const m = App.mounts[w.dataset.widget]; if (!m) { w.textContent = 'missing widget ' + w.dataset.widget; return; } try { m(w, w.dataset); } catch (e) { w.innerHTML = '<div class="fb bad">Widget error: ' + App.esc(e.message) + '</div>'; console.error(e); } });
  if (s.mount) s.mount(el);
}
function go(i, noHash) {
  i = Math.max(0, Math.min(App.slides.length - 1, i));
  if (cur >= 0) slideEl(cur).classList.remove('on');
  cur = i; const el = slideEl(i), s = App.slides[i]; el.classList.add('on');
  mountSlide(i);
  $('#prev').disabled = i === 0; $('#next').disabled = i === App.slides.length - 1;
  $('.counter').textContent = (i + 1) + ' / ' + App.slides.length;
  $('.bar i').style.width = (100 * (i + 1) / App.slides.length) + '%';
  const idx = App.acts.findIndex(a => a.id === s.act);
  $$('.act').forEach((b, k) => { b.classList.toggle('on', k === idx); b.classList.toggle('done', k < idx); });
  $$('.toc a').forEach(a => a.classList.toggle('cur', +a.dataset.i === i));
  if (!noHash) { try { history.replaceState(null, '', '#' + s.id); } catch (e) { location.hash = s.id; } }
  window.scrollTo(0, 0); store.set('last', s.id);
}
App.go = go;
App.goId = id => { const i = App.slides.findIndex(s => s.id === id); if (i >= 0) go(i); };
App.start = function () {
  render();
  $('#prev').addEventListener('click', () => go(cur - 1)); $('#next').addEventListener('click', () => go(cur + 1));
  $('#btn-legend').addEventListener('click', () => $('.legend').classList.toggle('open'));
  if (App.mountFeedback) { $('#btn-notes').remove(); App.feedbackStart(); }
  else { $('#btn-notes').addEventListener('click', openNotesPanel); updateNoteCount(); syncInit(); }
  $('#btn-toc').addEventListener('click', () => $('.toc').classList.toggle('open'));
  document.addEventListener('keydown', e => {
    const t = e.target.tagName; if (t === 'TEXTAREA' || t === 'INPUT' || t === 'SELECT' || e.metaKey || e.ctrlKey || e.altKey) return;
    if (e.key === 'ArrowRight' || e.key === 'PageDown') go(cur + 1); else if (e.key === 'ArrowLeft' || e.key === 'PageUp') go(cur - 1);
  });
  window.addEventListener('hashchange', () => { const id = location.hash.slice(1); const i = App.slides.findIndex(s => s.id === id); if (i >= 0 && i !== cur) go(i, true); });
  const h = location.hash.slice(1); let i = App.slides.findIndex(s => s.id === h);
  go(i >= 0 ? i : 0, i < 0);
};
})();

