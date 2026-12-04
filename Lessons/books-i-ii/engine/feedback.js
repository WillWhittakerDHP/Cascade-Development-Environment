/* Reader feedback for the hosted lesson: at each station, "Did this land?" with four answers, an optional "Where?"
   when the answer is "Lost me", and an optional comment. Answers go to /_lesson/answer with the reader's invite
   cookie; a reader can change an answer, and the server keeps every earlier one.
   Loaded after ui.js and before the content. Without the site's server (a local copy), no controls are shown. */
(function () {
'use strict';
const App = window.App, $ = App.$, $$ = App.$$, esc = App.esc;
const meta = n => { const m = document.querySelector('meta[name="' + n + '"]'); return m ? m.content : ''; };
const LESSON = meta('lesson-id'), VERSION = meta('lesson-version');
const ANSWERS = [['got', 'Got it'], ['mostly', 'Mostly'], ['lost', 'Lost me'], ['skipped', 'Didn’t read it']];
const F = { state: 'loading', answers: {}, timers: {} };

/* ---- the blocks a reader can point at: stable ids from their text, so a revision elsewhere keeps them ---- */
function hash(s) { let x = 0x811c9dc5; for (let i = 0; i < s.length; i++) { x ^= s.charCodeAt(i); x = Math.imul(x, 0x01000193) >>> 0; } return 'b' + x.toString(36); }
const norm = s => (s || '').replace(/\s+/g, ' ').trim();
const SEL = '[data-widget], .say, .claim, .step, .premrow, p, li, tr, h3, h4';
function blocks(sec) {
  const out = [], seen = new Set();
  $$(SEL, sec).forEach(el => {
    if (el.closest('.landbox, .notes, .fb, .kicker') || !el.offsetParent) return;
    if (el.closest('.deeper') && !el.closest('.deeper.open')) return;
    for (let a = el.parentElement; a && a !== sec; a = a.parentElement) if (a.matches(SEL)) return;   // inside a block already listed
    const text = norm(el.textContent); if (text.length < 8) return;
    const id = hash(text); if (seen.has(id)) return; seen.add(id);
    const lead = el.matches('[data-widget]') ? 'Interactive: ' : el.matches('.say.q') ? 'Question: ' : el.matches('.step') ? 'Step: ' : '';
    out.push({ id, text: (lead + text).slice(0, 160) + (lead.length + text.length > 160 ? '…' : '') });
  });
  return out.slice(0, 60);
}

/* ---- server ---- */
async function post(station, a) {
  const res = await fetch('/_lesson/answer', { method: 'POST', credentials: 'same-origin',
    headers: { 'Content-Type': 'application/json', 'X-Lesson-Reader': '1' },
    body: JSON.stringify({ lesson: LESSON, version: VERSION, station, answer: a.answer, where: a.where || [], comment: a.comment || '' }) });
  let j = {}; try { j = await res.json(); } catch (e) { /* empty */ }
  if (res.status === 403) { F.state = 'revoked'; paintAll(); }
  if (!res.ok) throw new Error(j.error || ('HTTP ' + res.status));
  return j.saved;
}
async function load() {
  if (!LESSON || !VERSION || location.protocol === 'file:') { F.state = 'off'; return; }
  try {
    const res = await fetch('/_lesson/state?lesson=' + encodeURIComponent(LESSON) + '&version=' + encodeURIComponent(VERSION), { credentials: 'same-origin' });
    if (res.status === 403) { F.state = 'revoked'; return; }
    if (!res.ok) { F.state = 'off'; return; }
    F.answers = (await res.json()).answers || {}; F.state = 'ready';
  } catch (e) { F.state = 'off'; }
}

/* ---- the control under each station ---- */
function paint(box) {
  const id = box.dataset.station, a = F.answers[id] || {};
  if (F.state === 'off') { box.innerHTML = ''; box.classList.add('hide'); return; }
  box.classList.remove('hide');
  if (F.state === 'revoked') { box.innerHTML = '<p class="small muted">Your invitation has been withdrawn, so answers can’t be sent from here.</p>'; return; }
  if (F.state === 'loading') { box.innerHTML = '<p class="small muted">…</p>'; return; }
  const picked = new Set((a.where || []).map(w => w.id));
  box.innerHTML = `<div class="small"><b>Did this land?</b></div>
    <div class="tog">${ANSWERS.map(([k, l]) => `<button type="button" data-ans="${k}" class="${a.answer === k ? 'on' : ''}">${l}</button>`).join('')}</div>
    <div class="where ${a.answer === 'lost' ? '' : 'hide'}"><div class="small"><b>Where?</b> <span class="muted">(optional; choose any)</span></div><div class="wlist"></div></div>
    <textarea class="ta" rows="2" placeholder="Anything to add? (optional)">${esc(a.comment || '')}</textarea>
    <div class="small"><button type="button" class="btn sm" data-send>Send comment</button> <span class="muted st">${a.at ? 'Saved.' : ''}</span></div>`;
  if (a.answer === 'lost') fillWhere(box, picked);
  $$('button[data-ans]', box).forEach(b => b.addEventListener('click', () => {
    const cur = F.answers[id] || {}; cur.answer = b.dataset.ans; if (cur.answer !== 'lost') cur.where = [];
    F.answers[id] = cur; $$('button[data-ans]', box).forEach(x => x.classList.toggle('on', x === b));
    $('.where', box).classList.toggle('hide', cur.answer !== 'lost');
    if (cur.answer === 'lost') fillWhere(box, new Set((cur.where || []).map(w => w.id)));
    send(box, 0);
  }));
  $('[data-send]', box).addEventListener('click', () => send(box, 0));
  $('textarea', box).addEventListener('input', () => { $('.st', box).textContent = 'Comment not sent yet.'; });
}
function fillWhere(box, picked) {
  const sec = box.closest('.slide'), list = $('.wlist', box), id = box.dataset.station;
  const items = blocks(sec);
  // keep earlier choices even if that block is not on screen now
  ((F.answers[id] || {}).where || []).forEach(w => { if (!items.some(x => x.id === w.id)) items.push(w); });
  list.innerHTML = items.map(w => `<label class="wopt"><input type="checkbox" value="${w.id}" ${picked.has(w.id) ? 'checked' : ''}> <span>${esc(w.text)}</span></label>`).join('')
    || '<p class="small muted">Nothing to point at here; say where in the comment.</p>';
  $$('input', list).forEach(cb => cb.addEventListener('change', () => {
    const cur = F.answers[id] || {}; cur.where = items.filter(w => $(`input[value="${w.id}"]`, list).checked);
    F.answers[id] = cur; send(box, 1500);
  }));
}
function send(box, delay) {
  const id = box.dataset.station; clearTimeout(F.timers[id]);
  F.timers[id] = setTimeout(async () => {
    const cur = F.answers[id] || {}, st = $('.st', box);
    cur.comment = $('textarea', box).value;
    if (!cur.answer) { st.textContent = 'Choose an answer above first.'; return; }
    st.textContent = 'Sending…';
    try { cur.at = await post(id, cur); F.answers[id] = cur; st.textContent = 'Saved.'; }
    catch (e) { if (F.state !== 'revoked') st.textContent = 'Not sent: ' + e.message + '. Try again in a moment.'; }
  }, delay);
}
function paintAll() { $$('.landbox').forEach(paint); }

App.mountFeedback = function (box, stationId) {
  box.classList.add('landbox'); box.dataset.station = stationId; paint(box);
};
App.feedbackStart = function () { load().then(paintAll); };

const css = document.createElement('style');
css.textContent = `.landbox{margin-top:18px;border-top:1px solid var(--line);padding-top:10px}
.landbox .wlist{max-height:260px;overflow:auto;border:1px solid var(--line2);border-radius:8px;padding:4px 8px;margin:4px 0 8px;background:var(--paper)}
.landbox .wopt{display:flex;gap:8px;align-items:flex-start;font-size:14px;padding:3px 0;cursor:pointer}
.landbox .wopt input{margin-top:4px}`;
document.head.appendChild(css);
})();
