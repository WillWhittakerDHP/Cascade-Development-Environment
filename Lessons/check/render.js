// A station as a reader meets it, in Markdown, for a pull request.
//   node Lessons/check/render.js BUILT_INDEX_HTML STATION_ID [STATION_ID…]
// Questions list their options; what a station shows only after an answer is marked; interactives are named, not drawn.
'use strict';
const fs = require('fs');
const { JSDOM } = require('jsdom');
const dom = new JSDOM(fs.readFileSync(process.argv[2], 'utf8'), {
  runScripts: 'dangerously', pretendToBeVisual: true, url: 'https://lessons.invalid/',
  beforeParse(w) { w.scrollTo = () => {}; w.HTMLElement.prototype.scrollIntoView = () => {}; },
});
const w = dom.window, A = w.App;
const t = el => el.textContent.replace(/\s+/g, ' ').trim();
const BLOCK = 'h2, h3, h4, p, li, .say, .claim, .step, .premrow, table, [data-widget], .predict, .srcs';

function render(id) {
  const i = A.slides.findIndex(s => s.id === id);
  if (i < 0) return `## (no station "${id}")\n`;
  A.go(i);
  const s = A.slides[i], sec = w.document.getElementById('sl-' + id), out = [];
  out.push(`## Station ${i + 1}: ${t(sec.querySelector('h2'))}`, `*${t(sec.querySelector('.kicker')).replace(/↺.*$/, '').trim()}* · \`${id}\``, '');
  sec.querySelectorAll(BLOCK).forEach(el => {
    if (el.closest('.landbox, .notes, .kicker') || el.matches('h2')) return;
    for (let a = el.parentElement; a && a !== sec; a = a.parentElement) if (a.matches(BLOCK)) return;
    const after = el.closest('[data-after]') ? ' *(shown after the question is answered)*' : '';
    const deeper = el.closest('.deeper') ? '> ' : '';
    if (el.matches('.predict')) {
      const q = A.predicts[el.dataset.pid] || { q: t(el), options: [] };
      out.push(`${deeper}**Question.** ${q.q.replace(/<[^>]+>/g, '')}`);
      q.options.forEach(o => out.push(`${deeper}- ${o.ok ? '✔ ' : ''}${o.t.replace(/<[^>]+>/g, '')} — *${(o.why || '').replace(/<[^>]+>/g, '')}*`));
    } else if (el.matches('[data-widget]')) {
      out.push(`${deeper}[interactive: ${el.dataset.widget}]${after}`);
    } else if (el.matches('table')) {
      el.querySelectorAll('tr').forEach((r, k) => {
        out.push(deeper + '| ' + Array.from(r.children).map(c => t(c)).join(' | ') + ' |');
        if (k === 0) out.push(deeper + '|' + Array.from(r.children).map(() => ' --- |').join(''));
      });
    } else {
      const head = el.matches('h3, h4') ? '### ' : el.matches('li') ? '- ' : el.matches('.say') ? '> ' : '';
      const chip = el.matches('.claim') && el.querySelector('.chip');
      const body = chip ? `[${t(chip)}] ` + t(el).slice(t(chip).length).trim() : t(el);
      out.push(`${deeper}${head}${body}${after}`);
    }
    out.push('');
  });
  return out.join('\n').replace(/\n{3,}/g, '\n\n');
}
console.log(process.argv.slice(3).map(render).join('\n---\n\n'));
