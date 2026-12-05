// Run a built lesson headless (jsdom) and report, per station, what it cites and whether it ran.
//   node Lessons/check/extract.js BUILT_INDEX_HTML  →  JSON on stdout
// Every station is opened, and every question option, toggle, checkbox and select in it is used twice (so revealed
// content and its widgets run too). Script errors are recorded against the station they happened in.
'use strict';
const fs = require('fs');
const { JSDOM, VirtualConsole } = require('jsdom');

const errors = [];
const vc = new VirtualConsole();
vc.on('jsdomError', e => errors.push(String((e && e.message) || e)));
vc.on('error', (...a) => errors.push('console.error: ' + a.join(' ')));
const dom = new JSDOM(fs.readFileSync(process.argv[2], 'utf8'), {
  runScripts: 'dangerously', pretendToBeVisual: true, url: 'https://lessons.invalid/', virtualConsole: vc,
  beforeParse(w) { w.scrollTo = () => {}; w.HTMLElement.prototype.scrollIntoView = () => {}; w.alert = () => {}; w.confirm = () => true; },
});
const w = dom.window, A = w.App;
if (!A || !A.slides || !A.slides.length) { console.log(JSON.stringify({ fatal: 'the lesson did not start', errors })); process.exit(0); }

const REF = /(?:Book\s+(I{1,2})\s+)?§\s*(\d+(?:\.\d+)*)(?:\s*[–-]\s*(?:§\s*)?(\d+(?:\.\d+)*))?/g;
const NAME = /\bCascade(?:\.[A-Za-z_][\w']*)+/g;
const strip = h => String(h || '').replace(/<[^>]+>/g, '').replace(/\s+/g, ' ').trim();

function textNodes(root, skip) {
  const out = [], it = w.document.createTreeWalker(root, w.NodeFilter.SHOW_TEXT);
  for (let n = it.nextNode(); n; n = it.nextNode()) if (!(n.parentElement && n.parentElement.closest(skip))) out.push(n.nodeValue);
  return out;
}

const stations = [];
let clicks = 0;
A.slides.forEach((s, i) => {
  const before = errors.length;
  try { A.go(i); } catch (e) { errors.push(String(e)); }
  const sec = w.document.getElementById('sl-' + s.id);
  for (let pass = 0; pass < 2 && sec; pass++) {
    sec.querySelectorAll('button, input[type=checkbox], select').forEach(el => {
      if (el.closest('.landbox, .notes') || el.matches('[data-reset]')) return;
      try {
        if (el.tagName === 'SELECT') { el.selectedIndex = (el.selectedIndex + 1) % Math.max(1, el.options.length); el.dispatchEvent(new w.Event('change', { bubbles: true })); }
        else el.click();
        clicks++;
      } catch (e) { errors.push(String(e)); }
    });
  }
  const act = A.acts.find(a => a.id === s.act) || { title: '' };
  const sources = sec ? Array.from(sec.querySelectorAll('.srcs')).flatMap(p =>
    strip(p.textContent).replace(/^Where in the book\.\s*/, '').split(' · ').map(x => x.trim()).filter(Boolean)) : [];
  const inline = [], names = new Set();
  if (sec) textNodes(sec, '.srcs, .kicker, .landbox, .notes').forEach(t => {
    for (const m of t.matchAll(REF)) {
      // "the Book I phenomenon (§5.4, §10.4)": a book named shortly before, in the same text, governs the reference
      const before = t.slice(Math.max(0, m.index - 80), m.index), b = [...before.matchAll(/Book\s+(I{1,2})\b/g)].pop();
      inline.push(m[1] || !b ? m[0].trim() : 'Book ' + b[1] + ' ' + m[0].trim());
    }
    for (const m of t.matchAll(NAME)) names.add(m[0]);
  });
  stations.push({
    n: i + 1, id: s.id, title: strip(s.title), act: act.title,
    book: /^I ·/.test(act.title) ? 'Book I' : /^II ·/.test(act.title) ? 'Book II' : null,
    kicker: strip(s.kicker), sources, inline, names: [...names].sort(),
    errors: errors.slice(before),
  });
});
console.log(JSON.stringify({ stations, clicks, errors: errors.length }));
