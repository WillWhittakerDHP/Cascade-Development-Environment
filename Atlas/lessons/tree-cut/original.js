function treeCut() {
  const data = {
  "def": {
    "name": "Cascade.TreeFamily.Tree.fieldEq_cut",
    "url": "https://github.com/WillWhittakerDHP/Cascade/blob/v1.0.1/NATIVE/LEAN/Cascade/Assembly/JoinTree.lean",
    "line": 93,
    "end_line": 98
  },
  "amalg": {
    "name": "Cascade.TreeFamily.Tree.amalg_cut",
    "url": "https://github.com/WillWhittakerDHP/Cascade/blob/v1.0.1/NATIVE/LEAN/Cascade/Assembly/JoinTree.lean",
    "line": 59,
    "end_line": 74
  },
  "eq": {
    "name": "Cascade.Assembly.FieldEq",
    "url": "https://github.com/WillWhittakerDHP/Cascade/blob/v1.0.1/NATIVE/LEAN/Cascade/Assembly.lean",
    "line": 163,
    "end_line": 167
  },
  "equiv": {
    "name": "Cascade.Assembly.fieldEq_iff_amalg",
    "url": "https://github.com/WillWhittakerDHP/Cascade/blob/v1.0.1/NATIVE/LEAN/Cascade/Assembly.lean",
    "line": 174,
    "end_line": 196
  }
};
  const state = {mode:0,node:0,step:0,lamp:0};
const ext=(url,t)=>'<a target="_blank" rel="noopener" href="'+esc(url)+'">'+t+' ↗</a>';
const cite=(k,t)=>ext(data[k].url+'#L'+data[k].line+'-L'+data[k].end_line,t);
const btn=(key,i,t,on,cls='')=>'<button data-key="'+key+'" data-index="'+i+'" class="'+cls+'"'+(on===undefined?'':' aria-pressed="'+on+'"')+'>'+t+'</button>';
const page=(i,t)=>btn('view',i,t,undefined,'go');
const K=t=>'<div class="kicker">'+t+'</div>';
const paths=[
 [['amalg_cut','Same module','Inside and outside fit','The proof splits the labelled subtrees of two valid assignments with equal root values. It takes the first inside and the second outside and joins them into a valid assignment.','amalg'],['fieldEq_iff_amalg','Assembly','From gluing to the field equation','The proof uses the reverse direction of this equivalence. Once gluing is established, the field equation follows for any inside and outside evidence.','equiv']],
 [['FieldEq','Assembly','What equality says','On the left are the inside possibilities under both pieces of evidence. On the right are the inside possibilities grouped by root values that the outside still allows.','eq'],['Tree.cut','JoinTree','Where the cut is made','The root’s ordered list of subtrees is divided immediately after the first group. Both sides retain the root value.','def']],
 [['Cascade.Assembly','Imported module','The general construction','This file supplies the general field equation and its equivalence with amalgamation. The import makes the module available to the file.','equiv'],['Cascade.TreeFamily','Imported module','The underlying tree family','The file imports the tree family definitions. To find which declarations this theorem refers to, inspect the compiled references.','def']]
];
function lean(){
 let m=state.mode,n=state.node,arr=paths[m],[name,mod,t,p,key]=arr[n];
 const more = m===2 ? '<p>'+ext(data.def.url+'#L1-L2','Read both import lines')+'</p>'
    : '<p>'+cite(key,'Read the source')+'</p>';
 return '<div class="panel stack">'+K('Proof guide · Cascade 1.0.1')+'<h2>Follow a dependency</h2><div class="row">'+['Proof','Statement','Imports'].map((x,i)=>btn('mode',i,x,i===m)).join('')+'</div><div class="theorem"><code>'+(m===2?'Cascade.Assembly.JoinTree':data.def.name)+'</code></div><svg class="fork" aria-hidden="true" viewBox="0 0 400 46" preserveAspectRatio="none"><path d="M200 0V18H98V41M200 18H302V41M93 35L98 42L103 35M297 35L302 42L307 35" fill="none" stroke="#618e7c" stroke-width="1.7"/></svg><div class="split" style="margin-top:0">'+arr.map(([a,b],i)=>btn('node',i,'<small>'+b+'</small><strong>'+a+'</strong>',n===i,'pick')).join('')+'</div><p class="note">'+['The proof directly references two Cascade theorems. Other references include definitions, types and Lean core.','Two selected names from the theorem’s type. ','Both direct imports of the source file. This view describes the entire module.'][m]+'</p><p>'+cite('def','Open the root theorem')+'</p></div><div class="panel stack">'+K(['Proof reference','Statement reference','Module import'][m])+'<h3>'+t+'</h3><p>'+p+'</p>'+more+'<hr><p class="note">This guide follows the proof in Cascade 1.0.1 with Lean 4.36.0. The citations below belong to the selected card edition.</p><div class="row">'+btn('root',0,'← Card')+page(2,'Read the entry →')+'</div></div>';
}
const rows=[['A','Off or green','White'],['B','Amber','Blue']];
function table(sel=0,lit=false){return '<table><thead><tr><th>Switch</th><th>Left lamp</th><th>Right lamp</th></tr></thead><tbody>'+rows.map((row,i)=>'<tr class="'+(sel===0?'':sel===i+1?'focus':'dim')+'">'+row.map(c=>'<td>'+(lit&&c==='Off or green'?'<s>Off</s> green':c)+'</td>').join('')+'</tr>').join('')+'</tbody></table>'}
function book(){
 return '<article class="panel stack book">'+K('Teaching edition · Cascade 1.0.1 · Draft')+'<h2>Which inside states remain possible?</h2><p>Split the branches of a tree into two groups at the root. Each side includes the root. Suppose we know something about each side and want all the possible states of the inside.</p><h3>What the outside must tell us</h3><p>List the root values compatible with the outside evidence. For each value on that list, collect the inside states with that value that meet the inside evidence. Their union is exactly the set of inside states compatible with both pieces of evidence.</p><h3>Why that is enough</h3><p>Every possible whole contributes an inside state on the list. Conversely, each listed state has a valid inside and a possible outside with the same root value. Join those branches at their common root. The resulting tree realizes the state and meets both pieces of evidence.</p><h3>Two lamps, one switch</h3><p>In this example the switch is the root. Every combination allowed in its row can occur. The left lamp is inside.</p>'+table()+'<p>A white right lamp leaves only setting A. The left lamp can still be off or green. If we also know it is lit, only green remains.</p><p class="note"><b>Limit.</b> The joining step needs every matching pair of realized halves to fit. If a further constraint rules out a combination after the root has been fixed, the list can overstate what is possible.</p></article><div class="panel stack">'+K('Adopted sources')+'<h3>Field locality at the root</h3><p>'+cite('eq','The field equation')+'</p><p>'+cite('amalg','Gluing branches')+'</p><p>'+cite('equiv','The general equivalence')+'</p><p>'+cite('def','The tree result')+'</p><hr><div class="row">'+page(3,'Try the slides →')+btn('proof',0,'Inspect Lean')+'</div><p class="note">The lamps illustrate the theorem. Their allowed settings are stipulated here.</p></div>';
}
const slideText=[
 ['Which lamp states go together?','One switch governs two lamps. All combinations within a row are possible. Cover the left lamp. How much could the right lamp tell you about it?','Look across each row. Setting A leaves a choice on the left, even when you can see the right lamp.'],
 ['What did you see on the right?','Try each reading. Follow the switch setting to the left lamp.','The right lamp tells us which switch settings remain possible. The inside can then use its own list.'],
 ['Now the left lamp is lit.','Keep the same reading on the right. Remove every unlit option from the left.','First take the switch settings still possible outside. Then keep the inside states compatible with those settings and your own evidence.']
];
function slides(){
 let i=state.step,sel=state.lamp,[title,body,guide]=slideText[i];
 let answer=[['Off, green or amber','Off or green','Amber'],['Green or amber','Green','Amber']];
 return '<div class="panel stack slide">'+K('Slide 0'+(i+1)+' / 03 · Two lamps')+'<h2>'+title+'</h2><p>'+body+'</p>'+(i?'<div class="row">'+['Unseen','White','Blue'].map((x,j)=>btn('lamp',j,x,sel===j)).join('')+'</div>':'')+table(i?sel:0,i===2)+(i?'<p aria-live="polite">Possible left lamp states &nbsp; <b>'+answer[i-1][sel]+'</b></p>':'')+'<hr><div class="footline">'+(i?btn('step',i-1,'← Back'):'<span>1 of 3</span>')+(i<2?btn('step',i+1,'Next →',undefined,'go'):btn('restart',0,'Start over'))+'</div></div><div class="panel stack">'+K('A question to keep')+'<h3>What did we need from the other side?</h3><p>'+guide+'</p><hr><p class="note">The switch is the shared root. The left and right lamps are the branches on either side of the cut.</p><div class="row">'+page(2,'Read the entry')+btn('proof',0,'Follow the proof')+'</div></div>'
}

  return {
    title: "What crosses a tree cut?",
    intro: '<p class="readhint">What crosses a tree cut? · Cascade 1.0.1 teaching example · <a href="/atlas/e/81abb4db0391a15b7af264c558f896839ae18600/#card=wc6w95nz" target="_blank" rel="noopener">Source edition ↗</a></p><button class="cardjump" data-read="lean">Explore the proof →</button>',
    lean, book, slides,
    resetProof() { state.mode = state.node = 0; },
    change(key,i) {
      if (key === "restart") state.step = state.lamp = 0;
      else if (["mode","node","step","lamp"].includes(key)) {
        state[key] = i;
        if (key === "mode") state.node = 0;
      }
    }
  };
}
