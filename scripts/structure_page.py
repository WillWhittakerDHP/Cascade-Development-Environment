#!/usr/bin/env python3
"""Render a structural-search result as one standalone HTML page.

    python3 scripts/structure_page.py RESULT.json [--route ROUTE.json] [--out PAGE.html]

RESULT.json is the JSON research_between or research_partners returned (schema cascade.structure/1), unchanged. The
page embeds the file's original bytes (base64, so no character in a note can disturb the page), parses its display
from them, and offers exactly those bytes back as a download, so a reader can check that the page shows that result
and nothing else. Standard library only; the page needs no network.

ROUTE.json is optional and is the teacher's (or anyone's) reading of the result: where to begin, which witnesses to
walk through in what order, which card is the illuminating example, and what still needs mathematical judgment.
It cites the result; it never changes it:

    {"title": "...",
     "start": "<card id>",
     "steps": [{"view": "all" | "specific",
                "witness": ["direct" | "paths", <index>]   (research_between)
                         | ["partner", <index>]            (research_partners),
                "say": "what this step shows"}],
     "example": {"card": "<card id>", "say": "why this one"},
     "open": ["what still needs judgment", ...]}

Every card and witness the route names must exist in the result; the script refuses a route that cites anything else.
"""
import argparse
import base64
import html
import json
import sys

SCHEMA = "cascade.structure/1"


def check_route(res, route):
    errs = []
    cards = res.get("cards", {})
    if route.get("start") and route["start"] not in cards:
        errs.append(f"start {route['start']!r} is not a card of the result")
    ex = route.get("example") or {}
    if ex.get("card") and ex["card"] not in cards:
        errs.append(f"example {ex['card']!r} is not a card of the result")
    for n, st in enumerate(route.get("steps") or []):
        v = st.get("view", "all")
        if v not in res.get("views", {}):
            errs.append(f"step {n}: no view {v!r}")
            continue
        w = st.get("witness")
        if w is None:
            continue
        kind, i = w
        view = res["views"][v]
        pool = view.get("partners", []) if kind == "partner" else view.get("witnesses", {}).get(kind, [])
        if not isinstance(i, int) or not 0 <= i < len(pool):
            errs.append(f"step {n}: no {kind} witness {i} in the {v} view")
    return errs


ATLAS = "https://cascadelab.dev/atlas/"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("result")
    ap.add_argument("--route")
    ap.add_argument("--out")
    ap.add_argument("--atlas", default=ATLAS, help="the card atlas's address; each card links into it at the memory "
                    "commit this result read (\"none\": no links)")
    a = ap.parse_args()
    data = open(a.result, "rb").read()
    raw = data.decode("utf-8")
    res = json.loads(raw)
    if isinstance(res, dict) and "result" in res and "schema" not in res:   # an MCP envelope {"ok":…, "result":…}
        sys.exit("pass the result object itself (the value of 'result'), unchanged")
    if res.get("schema") != SCHEMA:
        sys.exit(f"not a {SCHEMA} result (schema={res.get('schema')!r})")
    if res.get("mode") not in ("between", "partners"):
        sys.exit(f"mode {res.get('mode')!r}: this page draws research_between and research_partners results; "
                 "research_view returns unlinked and outrun as Markdown alongside their JSON")
    route = json.load(open(a.route, encoding="utf-8")) if a.route else None
    if route:
        errs = check_route(res, route)
        if errs:
            sys.exit("route refused:\n  " + "\n  ".join(errs))
    safe = lambda s: s.replace("</", "<\\/")  # noqa: E731
    atlas = "" if a.atlas in ("", "none") else a.atlas.rstrip("/") + "/"
    page = (TEMPLATE.replace("__RESULT_B64__", base64.b64encode(data).decode("ascii")).replace("__ROUTE__", safe(json.dumps(route) if route else "null"))
            .replace("__ATLAS__", safe(json.dumps(atlas)))
            .replace("__TITLE__", html.escape((route or {}).get("title") or
                                              ("How " + str(res["query"].get("a")) + " connects to " + str(res["query"].get("b"))
                                               if res["mode"] == "between" else "Beside " + str(res["query"].get("seed"))))))
    out = a.out or a.result.rsplit(".", 1)[0] + ".html"
    open(out, "w", encoding="utf-8").write(page)
    print(out)


TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>__TITLE__</title>
<style>
:root{--bg:#fbfaf7;--ink:#1f2328;--mute:#666b72;--line:#dcd8cf;--a:#2f6db5;--b:#b9621a;--mid:#5f7a2e;--hi:#b3261e}
*{box-sizing:border-box}body{margin:0;font:14px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Helvetica,Arial,sans-serif;color:var(--ink);background:var(--bg)}
header{padding:14px 20px 8px;border-bottom:1px solid var(--line)}h1{font-size:18px;margin:0 0 4px}.meta{color:var(--mute);font-size:12.5px}
main{display:grid;grid-template-columns:minmax(0,1fr) 400px;min-height:calc(100vh - 80px)}@media(max-width:900px){main{grid-template-columns:1fr}}
#left{padding:10px 14px}#side{border-left:1px solid var(--line);background:#fff;padding:12px 14px;overflow:auto;max-height:calc(100vh - 80px)}
.bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:4px 0 8px}.seg button{border:1px solid var(--line);background:#fff;padding:5px 10px;cursor:pointer;font-size:13px}
.seg button:first-child{border-radius:5px 0 0 5px}.seg button:last-child{border-radius:0 5px 5px 0}.seg button.on{background:var(--ink);color:#fff;border-color:var(--ink)}
svg{width:100%;height:auto;background:#fff;border:1px solid var(--line);border-radius:6px}
.n{cursor:pointer}.n text{font-size:10px;pointer-events:none}.e{stroke:#9aa0a6;stroke-width:1.2;fill:none}.e.relates{stroke:#c9c5bb;stroke-dasharray:3 2}
.e.hi{stroke:var(--hi);stroke-width:2.6;stroke-dasharray:none}.dim{opacity:.12}
h2{font-size:15px;margin:6px 0}h3{font-size:12px;margin:14px 0 4px;color:var(--mute);text-transform:uppercase;letter-spacing:.05em}
.kv{display:grid;grid-template-columns:auto 1fr;gap:2px 10px;font-size:12.5px}.kv b{color:var(--mute);font-weight:600}
.w{border:1px solid var(--line);border-radius:5px;padding:6px 8px;margin:5px 0;font-size:12.5px;background:#fff;cursor:pointer}.w:hover{border-color:var(--ink)}
.s{color:var(--mute);font-size:11.5px}.v{font-family:ui-monospace,Menlo,monospace;font-size:11.5px;background:#f1efe9;padding:0 3px;border-radius:3px}
.A{color:var(--a)}.B{color:var(--b)}.M{color:var(--mid)}.route{border-left:3px solid var(--hi);padding:2px 0 2px 10px;margin:8px 0}
.note{font-size:12px;color:var(--mute)}a{color:var(--a)}code{font-size:11.5px}
</style></head><body>
<header><h1 id="h1"></h1><div class="meta" id="meta"></div></header>
<main><section id="left"><div class="bar"><span class="seg" id="views"></span><span class="note" id="vnote"></span></div><div id="graph"></div>
<p class="note">Colour: <span class="A">■ first subject / seed</span> <span class="B">■ second subject / partner</span> <span class="M">■ connecting card</span> · dashed = <span class="v">relates</span> · click a card or a witness.
<a id="dl" download="structure-result.json">The result this page shows (unchanged JSON)</a></p></section>
<aside id="side"></aside></main>
<script id="result-b64" type="text/plain">__RESULT_B64__</script>
<script id="route" type="application/json">__ROUTE__</script>
<script>
const BYTES=Uint8Array.from(atob(document.getElementById("result-b64").textContent.trim()),c=>c.charCodeAt(0)),RAW=new TextDecoder("utf-8").decode(BYTES), R=JSON.parse(RAW), ROUTE=JSON.parse(document.getElementById("route").textContent);
const ATLAS=__ATLAS__;
const $=s=>document.querySelector(s), esc=s=>String(s??"").replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
const short=(t,n=48)=>t&&t.length>n?t.slice(0,n-1)+"…":(t||""), T=id=>(R.cards[id]||{}).title||id;
$("#dl").href=URL.createObjectURL(new Blob([BYTES],{type:"application/json"}));
$("#h1").textContent=document.title;
$("#meta").innerHTML=`${esc(R.mode)} · memory head <code>${esc(String(R.head).slice(0,12))}</code>${ATLAS?` (<a target="_blank" rel="noopener" href="${esc(ATLAS+"e/"+String(R.query&&R.query.at||R.head)+"/")}">this memory in the atlas</a>)`:""} · release ${esc(R.active_release)} · schema ${esc(R.schema)} · reproduce: <code>${esc(R.mode==="between"?"research_between":"research_partners")}(${esc(JSON.stringify(Object.assign({},R.query)))})</code>`;
let view="all";
const sideA=new Set(R.mode==="between"?R.subjects.a.members:R.subjects.seed.members), sideB=new Set(R.mode==="between"?R.subjects.b.members:[]);
function partnerSet(v){return new Set(R.mode==="partners"?R.views[v].partners.map(p=>p.partner):[])}
function role(id,v){return sideA.has(id)?"A":sideB.has(id)||partnerSet(v).has(id)?"B":"M"}
function inView(v){ // cards and arcs this view's witnesses and middles touch
 const ids=new Set(),arcs=new Set();const V=R.views[v];
 if(R.mode==="between"){for(const k of ["direct","paths"])for(const w of V.witnesses[k]){w.path.forEach(x=>ids.add(x));w.steps.flat().forEach(i=>arcs.add(i))}
  V.middles.forEach(m=>{ids.add(m.card);m.reaches_a.forEach(x=>ids.add(x));m.reaches_b.forEach(x=>ids.add(x))});
 }else{R.subjects.seed.members.forEach(x=>ids.add(x));V.partners.forEach(p=>{ids.add(p.partner);p.via.forEach(w=>{ids.add(w.card);w.seed_steps.forEach(i=>arcs.add(i));w.partner_steps.forEach(i=>arcs.add(i))})})}
 R.arcs.forEach((a,i)=>{if(ids.has(a.source)&&ids.has(a.target)&&(v==="all"||a.verb!=="relates"))arcs.add(i)});
 for(const i of [...arcs]) if(v==="specific"&&R.arcs[i].verb==="relates")arcs.delete(i);
 return {ids:[...ids].filter(x=>R.cards[x]).sort(),arcs:[...arcs].sort((x,y)=>x-y)};}
function layout(ids,v){ // deterministic: columns by role (between) or rings (partners)
 const W=900,H=Math.max(420,Math.ceil(ids.length/3)*46+80),pos={};
 if(R.mode==="between"){const col={A:[],M:[],B:[]};ids.forEach(id=>col[role(id,v)].push(id));
  const X={A:110,M:W/2,B:W-110};for(const k of ["A","M","B"]){const L=col[k];L.forEach((id,i)=>{const n=L.length;pos[id]=[X[k]+(k==="M"?((i%3)-1)*150:0),60+(H-110)*(n<2?0.5:i/(n-1))]})}
  return {pos,W,H};}
 const seeds=ids.filter(x=>sideA.has(x)),parts=ids.filter(x=>role(x,v)==="B"),mids=ids.filter(x=>role(x,v)==="M");const cx=W/2,cy=H/2;
 seeds.forEach((id,i)=>pos[id]=[cx+(i-(seeds.length-1)/2)*40,cy]);
 mids.forEach((id,i)=>{const t=2*Math.PI*i/Math.max(1,mids.length);pos[id]=[cx+190*Math.cos(t),cy+(H/2-90)*0.55*Math.sin(t)]});
 parts.forEach((id,i)=>{const t=2*Math.PI*(i+.5)/Math.max(1,parts.length);pos[id]=[cx+390*Math.cos(t),cy+(H/2-50)*Math.sin(t)]});
 return {pos,W,H};}
function draw(){const {ids,arcs}=inView(view);const {pos,W,H}=layout(ids,view);
 let s=`<svg viewBox="0 0 ${W} ${H}"><defs><marker id="ah" viewBox="0 0 10 10" refX="10" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,0L10,5L0,10z" fill="#9aa0a6"/></marker></defs>`;
 arcs.forEach(i=>{const a=R.arcs[i],p=pos[a.source],q=pos[a.target];if(!p||!q)return;
  s+=`<line class="e ${a.verb==="relates"?"relates":""}" data-i="${i}" x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}" marker-end="url(#ah)"><title>${esc(a.verb)}${a.part?" §"+esc(a.part):""}${a.note?" — "+esc(a.note):""}</title></line>`});
 const col={A:"var(--a)",B:"var(--b)",M:"var(--mid)"};
 ids.forEach(id=>{const [x,y]=pos[id];const c=R.cards[id];const r=5+Math.min(7,Math.sqrt(c.degree[view]||1));
  s+=`<g class="n" data-id="${esc(id)}"><circle cx="${x}" cy="${y}" r="${r}" fill="${col[role(id,view)]}" fill-opacity=".85"/><text x="${x}" y="${y+r+11}" text-anchor="middle">${esc(short(c.title,30))}</text><title>${esc(c.title)}</title></g>`});
 $("#graph").innerHTML=s+"</svg>";
 document.querySelectorAll(".n").forEach(n=>n.onclick=()=>card(n.dataset.id));}
function hl(path,arcIdx){const set=new Set(path),A=new Set(arcIdx);
 document.querySelectorAll(".n").forEach(n=>n.classList.toggle("dim",path.length>0&&!set.has(n.dataset.id)));
 document.querySelectorAll(".e").forEach(e=>{const on=A.has(+e.dataset.i);e.classList.toggle("hi",on);e.classList.toggle("dim",A.size>0&&!on)});}
function arcLine(i,from){const a=R.arcs[i];const meta=["part","into","preserves","because","bridge"].filter(k=>a[k]).map(k=>`${k}: ${esc(typeof a[k]==="string"?a[k]:JSON.stringify(a[k]))}`).join(" · ");
 return `<div class="s"><span class="${role(a.source,view)}">${esc(short(T(a.source),40))}</span> <span class="v">${esc(a.verb)}</span> → <span class="${role(a.target,view)}">${esc(short(T(a.target),40))}</span>${meta?"<br>"+meta:""}${a.note?`<br>“${esc(a.note)}”`:""}</div>`;}
function stepsHtml(steps){return steps.map(st=>st.map(i=>arcLine(i)).join("")).join("")}
function atlasLink(id){const at=String(R.query&&R.query.at||R.head);return ATLAS+"e/"+encodeURIComponent(at)+"/#card="+encodeURIComponent(id)+"&view=neighbourhood"+(view==="all"?"":"&relates=0")}
function card(id){const c=R.cards[id];const rel=R.arcs.map((a,i)=>[a,i]).filter(([a])=>(a.source===id||a.target===id)&&(view==="all"||a.verb!=="relates"));
 $("#side").innerHTML=`<h3>Card</h3><h2>${esc(c.title)}</h2><div class="kv"><b>id</b><span><code>${esc(id)}</code>${ATLAS?` · <a target="_blank" rel="noopener" href="${esc(atlasLink(id))}">open in the atlas</a>`:""}</span><b>kind</b><span>${esc(c.kind)}${c.grade?" · "+esc(c.grade):""}${c.state?" · "+esc(c.state):""}</span><b>version</b><span>${esc(c.version)} (${esc(c.version_flag)})</span><b>origin</b><span>${esc((c.origin_commissions||[]).join(", ")||"—")}</span><b>degree</b><span>${c.degree.all} (${c.degree.specific} without relates)</span><b>concepts</b><span>${esc((c.concepts||[]).join(" · "))}</span></div><h3>Its relations in this result (${rel.length})</h3>${rel.map(([a,i])=>`<div class="w" data-arc="${i}">${arcLine(i)}</div>`).join("")||'<p class="note">none in this view</p>'}<p class="note">Full record: <code>research_get("${esc(id)}")</code></p><p><a href="#" id="back">← back</a></p>`;
 hl([id],rel.map(x=>x[1]));$("#back").onclick=e=>{e.preventDefault();summary()};}
function between(){const V=R.views[view],c=V.counts,o=R.views[view==="all"?"specific":"all"].counts;let h="";
 h+=`<div class="kv"><b>first</b><span class="A">${esc(JSON.stringify(R.query.a))} — ${R.subjects.a.members.length} cards</span><b>second</b><span class="B">${esc(JSON.stringify(R.query.b))} — ${R.subjects.b.members.length} cards</span>${R.subjects.both.members.length?`<b>in both</b><span>${R.subjects.both.members.length}, set aside</span>`:""}<b>paths ≤${R.query.max_len}</b><span><b>${c.paths}</b> (${Object.entries(c.by_length).map(([k,n])=>`${n} of length ${k}`).join(", ")}) · ${view==="all"?`${o.paths} without relates`:`${o.paths} with relates`}</span><b>end pairs</b><span>${c.endpoint_pairs}</span><b>disjoint</b><span>${c.disjoint_witnesses_greedy} (greedy, a lower bound)</span>${V.dominant_interior?`<b>busiest card</b><span>${esc(short(T(V.dominant_interior.card),60))}: on ${V.dominant_interior.on_paths} paths (${Math.round(100*V.dominant_interior.share)}%); without it ${V.dominant_interior.paths_without_it}</span>`:""}</div>`;
 h+=`<h3>Direct links (${V.witnesses.direct.length})</h3>`+V.witnesses.direct.map((w,k)=>`<div class="w" data-kind="direct" data-k="${k}">${stepsHtml(w.steps)}</div>`).join("");
 h+=`<h3>Connecting cards (${c.middles})</h3><p class="note">Adjacent to both subjects, most specific first: specificity divides a card's contacts with both sides by what its degree alone would give. It orders reading; it is not a probability.</p>`+V.middles.map(m=>`<div class="w" data-card="${esc(m.card)}"><b class="M">${esc(short(T(m.card),80))}</b><div class="s">degree ${m.degree} · touches ${m.reaches_a.length} + ${m.reaches_b.length} · specificity ${m.specificity}</div></div>`).join("");
 h+=`<h3>Witness paths</h3>`+(V.witnesses.paths.map((w,k)=>`<div class="w" data-kind="paths" data-k="${k}"><div class="s">length ${w.length}</div>${stepsHtml(w.steps)}</div>`).join("")||'<p class="note">none longer than one step</p>');
 h+=`<h3>Relation sequences</h3>`+V.verb_sequences.map(x=>`<div class="s">${x.paths} × <span class="v">${esc(x.sequence)}</span></div>`).join("");return h;}
function partners(){const V=R.views[view],c=V.counts,o=R.views[view==="all"?"specific":"all"].counts;
 let h=`<div class="kv"><b>seed</b><span class="A">${esc(R.subjects.seed.members.map(T).join("; "))}</span><b>partners</b><span><b>${c.partners}</b> with ≥${c.min_shared} shared neighbours · ${view==="all"?`${o.partners} without relates`:`${o.partners} with relates`}</span></div><h3>Partners, best first</h3>`;
 h+=V.partners.map((p,k)=>`<div class="w" data-kind="partner" data-k="${k}"><b class="B">${esc(short(T(p.partner),90))}</b><div class="s">${p.shared} shared · score ${p.score}</div>${p.via.map(w=>`<div class="s">via <span class="M">${esc(short(T(w.card),50))}</span> (degree ${w.degree}, ${esc(w.shape)}, origin ${esc((R.cards[w.card].origin_commissions||[]).join(", ")||"—")})</div>`).join("")}</div>`).join("");return h;}
function witness(kind,k,v){const V=R.views[v||view];
 if(kind==="partner"){const p=V.partners[k];return {path:[...R.subjects.seed.members,p.partner,...p.via.map(w=>w.card)],arcs:p.via.flatMap(w=>[...w.seed_steps,...w.partner_steps])}}
 const w=V.witnesses[kind][k];return {path:w.path,arcs:w.steps.flat()};}
function showWitness(kind,k){const w=witness(kind,k);hl(w.path,w.arcs);
 if(kind==="partner"){const p=R.views[view].partners[k];$("#detail").innerHTML=`<h3>Through which neighbours</h3>`+p.via.map(v=>`<div class="w"><b class="M">${esc(T(v.card))}</b><div class="s">${esc(v.shape)} · degree ${v.degree}</div>${v.seed_steps.map(i=>arcLine(i)).join("")}${v.partner_steps.map(i=>arcLine(i)).join("")}</div>`).join("");}}
function summary(){hl([],[]);let h="";
 if(ROUTE){h+=`<h3>A route through it</h3>`;if(ROUTE.start)h+=`<div class="route w" data-card="${esc(ROUTE.start)}">Begin with <b>${esc(T(ROUTE.start))}</b></div>`;
  (ROUTE.steps||[]).forEach((s,n)=>{h+=`<div class="route w" data-route="${n}">${esc(s.say||"")}${s.witness?`<div class="s">${esc(s.view||"all")} view · ${esc(s.witness[0])} ${s.witness[1]}</div>`:""}</div>`});
  if(ROUTE.example)h+=`<div class="route w" data-card="${esc(ROUTE.example.card)}">Example: <b>${esc(T(ROUTE.example.card))}</b><div class="s">${esc(ROUTE.example.say||"")}</div></div>`;
  if((ROUTE.open||[]).length)h+=`<h3>Still needs mathematical judgment</h3><ul>`+ROUTE.open.map(x=>`<li>${esc(x)}</li>`).join("")+`</ul>`;
  h+=`<h3>The evidence</h3>`;}
 h+=(R.mode==="between"?between():partners())+`<div id="detail"></div><p class="note">${esc(R.reading)}</p>`;
 $("#side").innerHTML=h;
 document.querySelectorAll("#side [data-kind]").forEach(e=>e.onclick=()=>showWitness(e.dataset.kind,+e.dataset.k));
 document.querySelectorAll("#side [data-card]").forEach(e=>e.onclick=()=>card(e.dataset.card));
 document.querySelectorAll("#side [data-route]").forEach(e=>e.onclick=()=>{const s=ROUTE.steps[+e.dataset.route];if(s.view&&s.view!==view){setView(s.view,true)}if(s.witness){const w=witness(s.witness[0],s.witness[1],s.view);hl(w.path,w.arcs)}});}
function setView(v,keep){view=v;document.querySelectorAll("#views button").forEach(b=>b.classList.toggle("on",b.dataset.v===v));
 $("#vnote").textContent=v==="specific"?"relates links removed: what remains rests on typed relations":"";draw();if(!keep)summary();}
$("#views").innerHTML=`<button data-v="all">All relations</button><button data-v="specific">Without relates</button>`;
document.querySelectorAll("#views button").forEach(b=>b.onclick=()=>setView(b.dataset.v));
setView("all");
</script></body></html>
"""

if __name__ == "__main__":
    main()
