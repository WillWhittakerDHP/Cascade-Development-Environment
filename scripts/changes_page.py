#!/usr/bin/env python3
"""Render a research_changes result as one standalone HTML page: how an area of research memory changed.

    python3 scripts/changes_page.py RESULT.json [--out PAGE.html] [--max-panels 8]

RESULT.json is the JSON research_changes returned (schema cascade.changes/1), unchanged; the page embeds its original
bytes (base64), parses its display from them and offers exactly those bytes back. The page replays the recorded events over the result's starting state. Consecutive commits under one
commission form a stage, and each panel shows the area after a stage, on one fixed layout, with what that stage
added, removed or re-qualified marked. Commits made outside the service are marked as unattributed. The result's
history_limits are shown first: where the record of change runs out. Standard library only; no network.
"""
import argparse
import base64
import html
import json
import sys

SCHEMA = "cascade.changes/1"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("result")
    ap.add_argument("--out")
    ap.add_argument("--max-panels", type=int, default=8)
    ap.add_argument("--atlas", default="https://cascadelab.dev/atlas/", help="the card atlas's address: each event "
                    "links to the atlas at its commit (\"none\": no links)")
    a = ap.parse_args()
    data = open(a.result, "rb").read()
    raw = data.decode("utf-8")
    res = json.loads(raw)
    if res.get("schema") != SCHEMA:
        sys.exit(f"not a {SCHEMA} result (schema={res.get('schema')!r})")
    title = "How " + json.dumps(res["query"]["focus"]) + " changed"
    page = (TEMPLATE.replace("__RESULT_B64__", base64.b64encode(data).decode("ascii")).replace("__TITLE__", html.escape(title))
            .replace("__MAXP__", str(max(1, a.max_panels)))
            .replace("__ATLAS__", json.dumps("" if a.atlas in ("", "none") else a.atlas.rstrip("/") + "/").replace("</", "<\\/")))
    out = a.out or a.result.rsplit(".", 1)[0] + ".html"
    open(out, "w", encoding="utf-8").write(page)
    print(out)


TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>__TITLE__</title>
<style>
:root{--ink:#1f2328;--mute:#666b72;--line:#dcd8cf;--add:#1f7a3a;--rem:#b3261e;--q:#8a5a00;--f:#2f6db5;--o:#9aa0a6}
*{box-sizing:border-box}body{margin:0;font:14px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Helvetica,Arial,sans-serif;color:var(--ink);background:#fbfaf7}
header{padding:14px 20px 8px;border-bottom:1px solid var(--line)}h1{font-size:18px;margin:0 0 4px}.meta,.note{color:var(--mute);font-size:12.5px}
main{padding:10px 18px}.limits{border:1px solid var(--rem);border-radius:6px;background:#fff;padding:8px 12px;margin:8px 0}
.panels{display:grid;grid-template-columns:repeat(auto-fill,minmax(440px,1fr));gap:12px}.p{background:#fff;border:1px solid var(--line);border-radius:6px;padding:6px 8px}
.p h4{margin:2px 0;font-size:13px}.p .s{font-size:11.5px;color:var(--mute)}svg{width:100%;height:auto}
.e{stroke:#b9b5ac;stroke-width:1}.e.relates{stroke-dasharray:3 2}.e.add{stroke:var(--add);stroke-width:2.2}.e.q{stroke:var(--q);stroke-width:2.2}.e.rem{stroke:var(--rem);stroke-width:1.8;stroke-dasharray:2 3}
.n text{font-size:9.5px}.ev{font-size:12px;border-bottom:1px solid #eee;padding:3px 0}.tag{display:inline-block;font-size:11px;padding:0 5px;border-radius:3px;background:#eee;margin-right:4px}
.un{background:#fde7e5}details{margin:4px 0}summary{cursor:pointer;font-size:12.5px}code{font-size:11.5px}
</style></head><body>
<header><h1>__TITLE__</h1><div class="meta" id="meta"></div></header>
<main><div class="limits" id="limits"></div><div class="panels" id="panels"></div>
<p class="note">Green = relation added in that stage, amber = re-qualified (its note, section or preservation changed), dashed red = removed; ring = card created in that stage; grey card = outside the focus. <a id="dl" download="changes-result.json">The result this page shows (unchanged JSON)</a></p></main>
<script id="result-b64" type="text/plain">__RESULT_B64__</script>
<script>
const BYTES=Uint8Array.from(atob(document.getElementById("result-b64").textContent.trim()),c=>c.charCodeAt(0)),RAW=new TextDecoder("utf-8").decode(BYTES),R=JSON.parse(RAW),MAXP=__MAXP__,ATLAS=__ATLAS__;
const esc=s=>String(s??"").replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c])),short=(t,n)=>t&&t.length>n?t.slice(0,n-1)+"…":(t||"");
document.getElementById("dl").href=URL.createObjectURL(new Blob([BYTES],{type:"application/json"}));
const T=id=>(R.cards[id]||{}).title||(R.start.cards[id]||{}).title||id;
document.getElementById("meta").innerHTML=`focus ${esc(R.focus.members.length)} cards${R.focus.predecessors.length?` + ${R.focus.predecessors.length} predecessors`:""}${R.focus.neighbours.length?` + ${R.focus.neighbours.length} neighbours`:""} · ${R.range.commits_read} commits read${R.range.truncated?" (truncated)":""} · until <code>${esc(R.head.slice(0,12))}</code> · reproduce: <code>research_changes(${esc(JSON.stringify(R.query))})</code>`;
document.getElementById("limits").innerHTML=`<b>Where the record of change runs out</b>`+(R.history_limits.length?"<ul>"+R.history_limits.map(l=>`<li class="note"><b>${esc(l.where)}</b>${l.record?": "+esc(short(T(l.record),70)):""}${l.commits?": "+l.commits.length+" commit(s)":""} — ${esc(l.reading)}</li>`).join("")+"</ul>":`<p class="note">Nothing: every event in range is attributed.</p>`);
// stages: consecutive events from commits under one commission label
const label=e=>e.commission||(e.attributed?"informal":"unattributed");
const stages=[];R.events.forEach(e=>{const L=label(e);const last=stages[stages.length-1];if(!last||last.label!==L)stages.push({label:L,events:[]});stages[stages.length-1].events.push(e)});
// merge the smallest stages until at most MAXP remain (merged stages list every label they contain)
while(stages.length>MAXP){let k=0,best=1e9;for(let i=0;i<stages.length-1;i++){const n=stages[i].events.length+stages[i+1].events.length;if(n<best){best=n;k=i}}
 const a=stages[k],b=stages[k+1];stages.splice(k,2,{label:a.label===b.label?a.label:a.label+" + "+b.label,events:a.events.concat(b.events)})}
// replay
const K=a=>a.source+"|"+a.verb+"|"+a.target;let arcs=new Map(R.start.arcs.map(a=>[K(a),a]));let cards=new Set(Object.keys(R.start.cards));
const snaps=[{label:"Start",when:R.range.start_state_at,arcs:new Map(arcs),cards:new Set(cards),added:new Set(),removed:new Map(),qual:new Set(),created:new Set(),events:[]}];
stages.forEach(st=>{const added=new Set(),removed=new Map(),qual=new Set(),created=new Set();
 st.events.forEach(e=>{if(e.event==="created"){cards.add(e.record);created.add(e.record)}else if(e.event==="deleted"){cards.delete(e.record)}
  else if(e.event==="relation added"){const a={source:e.source,verb:e.verb,target:e.target,...(e.meta||{})};arcs.set(K(a),a);added.add(K(a));cards.add(e.source);cards.add(e.target)}
  else if(e.event==="relation removed"){const k=K(e);removed.set(k,{source:e.source,verb:e.verb,target:e.target});arcs.delete(k);added.delete(k)}
  else if(e.event==="relation qualified"){const a={source:e.source,verb:e.verb,target:e.target,...(e.after||{})};arcs.set(K(a),a);qual.add(K(a))}});
 const first=st.events[0],last=st.events[st.events.length-1];
 snaps.push({label:st.label,when:first.at+" → "+last.at,arcs:new Map(arcs),cards:new Set(cards),added,removed,qual,created,events:st.events})});
// one layout for every panel: deterministic force layout over the union
const all=[...new Set(snaps.flatMap(s=>[...s.cards,...[...s.arcs.values()].flatMap(a=>[a.source,a.target]),...[...s.removed.values()].flatMap(a=>[a.source,a.target])]))].sort();
const idx=new Map(all.map((x,i)=>[x,i])),P=all.map((x,i)=>[Math.cos(i*2.399)*(40+8*Math.sqrt(i)),Math.sin(i*2.399)*(40+8*Math.sqrt(i))]);
const E=[...new Set(snaps.flatMap(s=>[...s.arcs.values()].map(a=>idx.get(a.source)+"-"+idx.get(a.target))))].map(x=>x.split("-").map(Number));
for(let it=0;it<300;it++){const F=P.map(()=>[0,0]);for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){let dx=P[i][0]-P[j][0],dy=P[i][1]-P[j][1],d2=dx*dx+dy*dy+.01,f=900/d2;F[i][0]+=dx*f;F[i][1]+=dy*f;F[j][0]-=dx*f;F[j][1]-=dy*f}
 E.forEach(([i,j])=>{const dx=P[j][0]-P[i][0],dy=P[j][1]-P[i][1];F[i][0]+=dx*.02;F[i][1]+=dy*.02;F[j][0]-=dx*.02;F[j][1]-=dy*.02});
 P.forEach((p,i)=>{p[0]+=Math.max(-5,Math.min(5,F[i][0]-p[0]*.01));p[1]+=Math.max(-5,Math.min(5,F[i][1]-p[1]*.01))})}
const xs=P.map(p=>p[0]),ys=P.map(p=>p[1]),x0=Math.min(...xs),x1=Math.max(...xs),y0=Math.min(...ys),y1=Math.max(...ys),W=520,H=380;
const pos=id=>{const p=P[idx.get(id)];return [50+(p[0]-x0)/((x1-x0)||1)*(W-100),30+(p[1]-y0)/((y1-y0)||1)*(H-60)]};
const inFocus=id=>(R.cards[id]||{}).in_focus||R.focus.members.includes(id)||R.focus.predecessors.includes(id);
document.getElementById("panels").innerHTML=snaps.map((s,n)=>{let g=`<svg viewBox="0 0 ${W} ${H}">`;
 [...s.arcs.values()].forEach(a=>{const p=pos(a.source),q=pos(a.target),k=K(a);g+=`<line class="e ${a.verb==="relates"?"relates":""} ${s.added.has(k)?"add":s.qual.has(k)?"q":""}" x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}"><title>${esc(a.verb)}${a.note?" — "+esc(a.note):""}</title></line>`});
 [...s.removed.values()].forEach(a=>{const p=pos(a.source),q=pos(a.target);g+=`<line class="e rem" x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}"><title>removed: ${esc(a.verb)}</title></line>`});
 s.cards.forEach(id=>{const [x,y]=pos(id);const lab=s.created.has(id)||n===0&&inFocus(id);g+=`<g class="n">${s.created.has(id)?`<circle cx="${x}" cy="${y}" r="9" fill="none" stroke="var(--add)" stroke-width="1.6"/>`:""}<circle cx="${x}" cy="${y}" r="5" fill="${inFocus(id)?"var(--f)":"var(--o)"}"><title>${esc(T(id))}</title></circle>${lab?`<text x="${x}" y="${y+16}" text-anchor="middle">${esc(short(T(id),26))}</text>`:""}</g>`});
 g+="</svg>";const un=s.events.filter(e=>!e.attributed).length;
 const evs=s.events.map(e=>`<div class="ev ${e.attributed?"":"un"}"><span class="tag">${esc(e.event)}</span>${e.record?esc(short(T(e.record),60)):`${esc(short(T(e.source),34))} <b>${esc(e.verb)}</b> → ${esc(short(T(e.target),34))}`}${e.event==="relation qualified"?` <span class="note">${esc(JSON.stringify(e.before))} → ${esc(JSON.stringify(e.after))}</span>`:""}${e.changes?` <span class="note">${esc(Object.keys(e.changes).join(", "))}</span>`:""}<div class="note">${esc(e.at)} · ${e.attributed?esc((e.commission||"informal")+(e.participant?" · "+e.participant:"")+" · "+e.op):"<b>unattributed</b>: "+esc(e.subject||"")} · <code>${esc(e.commit.slice(0,10))}</code>${ATLAS?` · <a target="_blank" rel="noopener" href="${esc(ATLAS+"e/"+e.commit+"/#card="+encodeURIComponent(e.record||e.source||""))}">atlas at this commit</a>`:""}</div></div>`).join("");
 return `<div class="p"><h4>${n===0?"Start":"After "+esc(s.label)}</h4><div class="s">${n===0?"the focus at "+esc((s.when||"").slice(0,12)):esc(s.when)} · ${s.cards.size} cards · ${s.arcs.size} links${n?` · +${s.added.size} −${s.removed.size} ~${s.qual.size}`:""}${un?` · ${un} unattributed`:""}</div>${g}${n?`<details><summary>${s.events.length} recorded events</summary>${evs}</details>`:""}</div>`}).join("");
</script></body></html>
"""

if __name__ == "__main__":
    main()
