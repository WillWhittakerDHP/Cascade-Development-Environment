function openLesson(card){
  const item=lessonList.find(x=>x.cards.includes(card.id));
  if(!item)return null;
  const hash=new URLSearchParams(location.hash.slice(1));
  const requested=hash.get("lesson")===item.id?hash.get("revision"):null;
  const revision=requested || item.current, factory=Object.hasOwn(item.factories,revision)?item.factories[revision]:null;
  if(!factory)return {title:"Unknown lesson revision",slides:()=>'<p>This revision is unavailable.</p>'};
  const entry=factory(), slides=entry.slides;
  return {...entry,address:item.id,revision,pinned:!!requested,slides(){
    const links=Object.keys(item.factories).map(v=>{
      const h=new URLSearchParams({card:card.id,reader:"slides",expand:"1",lesson:item.id,revision:v});
      return '<a href="#'+esc(h.toString())+'">Revision '+esc(v)+'</a>';
    }).join(' · ');
    return slides()+'<p class="sub">Lesson revision '+esc(revision)+' · '+links+'</p>';
  }};
}
