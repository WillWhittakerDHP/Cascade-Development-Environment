function treeCutPrediction(){
  const original=treeCut();
  let step=0,answer=-1;
  const options=[
    ["Green only","A white right lamp does tell you which row you are in. In row A, could the left lamp also be off?"],
    ["Off or green","Yes. White selects row A, and both left-lamp states in that row occur."],
    ["Off, green or amber","Amber requires setting B. Look at the right lamp in row B and compare it with your white reading."]
  ];
  return {
    ...original,
    change(key,i){
      if(key==="prediction"){answer=i;return;}
      if(key==="restart"){step=0;answer=-1;}
      const previous=step;
      if(key==="step")step=i;
      original.change(key,i);
      if(key==="step" && previous===0 && i===1)original.change("lamp",1);
    },
    slides(){
      if(step!==0)return original.slides();
      const clues='<table><thead><tr><th>Switch</th><th>Left lamp</th><th>Right lamp</th></tr></thead><tbody><tr><td>A</td><td>Off or green</td><td>White</td></tr><tr><td>B</td><td>Amber</td><td>Blue</td></tr></tbody></table>';
      const choices=options.map(([label],i)=>'<button data-key="prediction" data-index="'+i+'" aria-pressed="'+(answer===i)+'">'+label+'</button>').join('');
      const result=answer<0?'':'<p role="status">'+options[answer][1]+'</p><div class="row"><button data-key="step" data-index="1" class="go">Try another reading →</button></div>';
      return '<div class="panel stack slide"><div class="kicker">Slide 01 / 03 · Two lamps</div><h2>The right lamp is white. What can the left lamp be?</h2><p>One switch governs both lamps. Every combination in a row can occur. Choose all the possibilities that survive the reading.</p>'+clues+'<div class="row">'+choices+'</div>'+result+'</div>';
    }
  };
}
