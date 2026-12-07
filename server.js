'use strict';
const http=require('http'),fs=require('fs'),path=require('path');
const {WebSocketServer}=require('ws');
/* ===== Casino Las Vegues — lógica compartida (servidor y modo local) ===== */
const CFG={goal:1000000000,dance:[0,500,2500],
  slotSym:['🍒','🍋','🔔','🍉','⭐','💎','7️⃣'],slotW:[30,25,18,12,8,5,2],slotPay:[8,6,9,14,26,60,250],
  wheel:[0,2,0,3,0,2,0,5,0,0,0,3,0,2,0,0,0,2,0,3,0,2,0,0,0],
  scratchSym:['🍀','💰','🍒','⭐','💎','7️⃣'],scratchW:[34,26,20,12,6,2],scratchPay:[1,1.5,2,4,10,50],
  plinko:{low:[2.4,1.4,1.1,1,.6,1,1.1,1.4,2.4],med:[6,2.2,1.1,1,.4,1,1.1,2.2,6],high:[28,6,1.4,.45,.2,.45,1.4,6,28]},
  horses:{w:[.3,.22,.18,.13,.1,.07],names:['Rayo Dorado','Viuda Negra','Trébol','Don Pepe','Comeflores','Pata Coja']},
  shop:{mojito:['Mojito',12],whisky:['Whisky on the rocks',18],cerveza:['Cerveza fría',6],martini:['Martini seco',15],champan:['Copa de champán',25],cola:['Cola sin alcohol',4],
    filete:['Filete con patatas',45],pizza:['Pizza vegas',22],hamburguesa:['Hamburguesa doble',18],langosta:['Langosta',90],ensalada:['Ensalada César',14],tarta:['Tarta de queso',10]}};
(function(){ // keno: multiplicadores justos por k y aciertos
  const C=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return r};
  CFG.keno={};for(let k=1;k<=10;k++){const row=[];const pr=h=>C(k,h)*C(40-k,10-h)/C(40,10);let lo=Math.max(1,Math.ceil(k/2)+(k>2?0:0));if(k===1)lo=1;
    const hs=[];for(let h=lo;h<=k;h++)hs.push(h);const wt=h=>h<=lo+2?4:1,sw=hs.reduce((a,h)=>a+wt(h),0);for(let h=0;h<=k;h++)row.push(hs.includes(h)?Math.min(2000,Math.max(1,Math.round(.93*wt(h)/sw/pr(h)*10)/10)):0);CFG.keno[k]=row}
})();
const cl=(v,a,b)=>Math.max(a,Math.min(b,v));
const wpick=w=>{let t=0;for(const x of w)t+=x;let r=Math.random()*t;for(let i=0;i<w.length;i++){r-=w[i];if(r<0)return i}return w.length-1};
const REDS=new Set([1,3,5,7,9,12,14,16,18,19,21,23,25,27,30,32,34,36]);
const deck=()=>{const d=Array.from({length:52},(_,i)=>i);for(let i=51;i>0;i--){const j=Math.random()*(i+1)|0;[d[i],d[j]]=[d[j],d[i]]}return d};
const bjv=c=>{const r=c%13;return r===0?11:r>=9?10:r+1};
const bjt=h=>{let t=0,a=0;for(const c of h){t+=bjv(c);if(c%13===0)a++}while(t>21&&a>0){t-=10;a--}return t};
const bcv=c=>{const r=c%13+1;return r>=10?0:r};
function pokerEval(h){const rk=h.map(c=>c%13).sort((a,b)=>a-b),su=h.map(c=>c/13|0),cnt={};for(const r of rk)cnt[r]=(cnt[r]||0)+1;
  const v=Object.values(cnt).sort((a,b)=>b-a),fl=su.every(s=>s===su[0]);let st=false;
  if(new Set(rk).size===5){if(rk[4]-rk[0]===4)st=true;if(rk.join()==='0,9,10,11,12')st=true}
  const roy=rk.join()==='0,9,10,11,12';
  if(fl&&roy)return['Escalera real',250];if(fl&&st)return['Escalera de color',50];if(v[0]===4)return['Póker',25];if(v[0]===3&&v[1]===2)return['Full house',9];
  if(fl)return['Color',6];if(st)return['Escalera',4];if(v[0]===3)return['Trío',3];if(v[0]===2&&v[1]===2)return['Doble pareja',2];
  if(v[0]===2){for(const r in cnt)if(cnt[r]===2&&(+r===0||+r>=10))return['Pareja de J o mejor',1]}return['Nada',0]}
const HN=['Carta alta','Pareja','Doble pareja','Trío','Escalera','Color','Full house','Póker','Escalera de color'];
function hrank(h){const rk=h.map(c=>{const r=c%13;return r===0?13:r}),su=h.map(c=>c/13|0),cnt={};rk.forEach(r=>cnt[r]=(cnt[r]||0)+1);
  const g=Object.entries(cnt).map(([r,c])=>[c,+r]).sort((a,b)=>b[0]-a[0]||b[1]-a[1]),fl=su.every(s=>s===su[0]),u=[...new Set(rk)].sort((a,b)=>a-b);let st=0;
  if(u.length===5){if(u[4]-u[0]===4)st=u[4];else if(u.join()==='1,2,3,4,13')st=4}
  let cat=0;if(fl&&st)cat=8;else if(g[0][0]===4)cat=7;else if(g[0][0]===3&&g[1]&&g[1][0]===2)cat=6;else if(fl)cat=5;else if(st)cat=4;else if(g[0][0]===3)cat=3;else if(g[0][0]===2&&g[1][0]===2)cat=2;else if(g[0][0]===2)cat=1;
  let ks=st?[st,0,0,0,0]:g.flatMap(([c,r])=>Array(c).fill(r));let sc=cat;for(const k of ks)sc=sc*14+k;return{sc,cat,name:HN[cat]}}
function createCasino(code,send){
  const S={players:new Map(),t:0,lb:0,gt:0,won:0,
    rl:[0,1].map(i=>({i,ph:'bet',tl:20,n:-1,hist:[]})),
    cr:{ph:'bet',tl:8,t:0,m:1,cp:2,hist:[],bets:new Map()},
    pk:Array.from({length:6},(_,i)=>({i,ph:'bet',tl:20,seats:new Map(),res:null})),
    hs:{ph:'bet',tl:25,t:0,pos:[0,0,0,0,0,0],ord:[],T:[],win:-1,bets:new Map(),hist:[]}};
  const P=()=>[...S.players.values()];
  const mon=p=>send(p.id,{t:'m',m:p.m});
  const feed=(p,g,a)=>{if(a>=400)send(null,{t:'win',nm:p.nm,g,a})};
  function give(p,g,a){if(a>0){p.m+=a;feed(p,g,a)}mon(p)}
  function join(id,nm,sk,sv){if(S.players.size>=24)return false;const m=sv&&Number.isFinite(+sv.m)?cl(Math.floor(+sv.m),0,1e9):100;
    const p={id,nm:String(nm||'Jugador').replace(/[^\w ñÑáéíóúÁÉÍÓÚ.-]/g,'').slice(0,14)||'Jugador',sk:sk||{},x:0,y:0,z:26,a:0,fl:0,an:0,m:m,loanT:0,rb:null,bj:null,vp:null,hl:null,mi:null,cb:null,hb:null};
    S.players.set(id,p);send(id,{t:'welcome',id,m:p.m,cfg:CFG,ps:P().filter(q=>q.id!==id).map(pub)});send(null,{t:'pj',p:pub(p)});return true}
  const pub=p=>({id:p.id,nm:p.nm,sk:p.sk,x:p.x,y:p.y,z:p.z,a:p.a,fl:p.fl});
  function leave(id){const p=S.players.get(id);if(!p)return;for(const T of S.pk){if(T.ph==='bet'&&T.seats.has(id)){p.m+=T.seats.get(id).b;T.seats.delete(id);pkSend(T)}}S.players.delete(id);send(null,{t:'pl',id})}
  const exp=id=>{const p=S.players.get(id);return p?{m:p.m}:null};
  function betOf(p,m,max){const b=Math.floor(+m.bet);if(!(b>=1)||b>p.m)return 0;return b}
  const err=(p,s)=>send(p.id,{t:'sys',m:s});
  function msg(id,m){const p=S.players.get(id);if(!p)return;
    switch(m.t){
      case'st':if(Number.isFinite(m.x+m.z+m.y)){p.x=cl(m.x,-60,60);p.z=cl(m.z,-60,60);p.y=cl(m.y,-2,40);p.a=+m.a||0;p.fl=m.fl|0;p.an=m.an|0}break;
      case'skin':p.sk=m.sk||{};break;
      case'chat':{const s=String(m.m||'').replace(/[\u0000-\u001f]/g,'').slice(0,80).trim();const mm=/^\/money\s+(-?\d{1,13})$/.exec(s);if(mm){p.m=Math.max(0,Math.min(1e13,p.m+(+mm[1])));mon(p);err(p,'💰 Dinero ajustado: '+(+mm[1]));break}if(s)send(null,{t:'chat',id,nm:p.nm,m:s});break}
      case'tip':{const a=[10,50,200][m.k|0];if(!a||p.m<a){err(p,'No tienes tanto');break}p.m-=a;let w=0;if(Math.random()<.12){w=a*3;p.m+=w}mon(p);send(id,{t:'tipr',w,a});break}
      case'dance':{const tier=m.tier|0,pr=CFG.dance[tier];if(!(tier>=1&&tier<=2)||!pr){break}if(p.m<pr){err(p,'No te llega para ese baile');break}p.m-=pr;mon(p);send(id,{t:'dance',tier,d:m.d|0});send(null,{t:'sys',m:'💃 '+p.nm+' se ha ido a una sala privada del Club Dorado'});break}
      case'esc':if(S.won)send(null,{t:'sys',m:'🚪 '+p.nm+' ha salido del casino. ¡Misión cumplida!'});break;
      case'loan':if(p.m<5&&Date.now()-p.loanT>45000){p.loanT=Date.now();p.m+=50;mon(p);send(id,{t:'sys',m:'🏦 La Caja te presta $50. ¡Suerte!'})}else err(p,p.m>=5?'Aún tienes fichas 😉':'Espera un poco para pedir otro préstamo');break;
      case'buy':{const it=CFG.shop[m.k];if(!it)break;if(p.m<it[1]){err(p,'No te llega para '+it[0]);break}p.m-=it[1];mon(p);send(id,{t:'bought',k:m.k});send(null,{t:'sys',m:'🍸 '+p.nm+' pidió: '+it[0]});break}
      case'g':game(p,m);break}}
  function game(p,m){const g=m.g;
    if(g==='slots'&&m.a==='spin'){const b=betOf(p,m);if(!b)return err(p,'Apuesta no válida');p.m-=b;
      const r=[wpick(CFG.slotW),wpick(CFG.slotW),wpick(CFG.slotW)];let mult=0;
      if(r[0]===r[1]&&r[1]===r[2])mult=CFG.slotPay[r[0]];else{const ch=r.filter(x=>x===0).length;mult=ch===2?2:ch===1?.4:0}
      const w=Math.floor(b*mult);give(p,'Tragaperras',w);send(p.id,{t:'r',g,r,w,m:p.m});return}
    if(g==='coin'&&m.a==='flip'){const b=betOf(p,m);if(!b)return err(p,'Apuesta no válida');p.m-=b;const res=Math.random()<.5?0:1,w=res===(m.side|0)?Math.floor(b*1.95):0;give(p,'Cara o cruz',w);send(p.id,{t:'r',g,res,w,m:p.m});return}
    if(g==='dice'&&m.a==='roll'){const b=betOf(p,m);const n=m.n|0;if(!b||n<2||n>12)return err(p,'Apuesta no válida');
      const pr=s=>(6-Math.abs(s-7))/36;let pw=0;const mode=m.mode;for(let s=2;s<=12;s++){if(mode==='over'&&s>n||mode==='under'&&s<n||mode==='exact'&&s===n)pw+=pr(s)}
      if(pw<=0||pw>.9)return err(p,'Esa combinación no es válida');p.m-=b;const d=[1+Math.random()*6|0,1+Math.random()*6|0],s=d[0]+d[1];
      const win=mode==='over'?s>n:mode==='under'?s<n:s===n;const w=win?Math.floor(b*.96/pw):0;give(p,'Dados',w);send(p.id,{t:'r',g,d,w,mult:Math.round(.96/pw*100)/100,m:p.m});return}
    if(g==='wheel'&&m.a==='spin'){const b=betOf(p,m,5000);if(!b)return err(p,'Apuesta no válida');p.m-=b;const i=Math.random()*CFG.wheel.length|0,w=b*CFG.wheel[i];give(p,'Rueda',w);send(p.id,{t:'r',g,i,w,m:p.m});return}
    if(g==='scratch'&&m.a==='buy'){const c=[10,50,100].includes(m.bet|0)?m.bet|0:0;if(!c||c>p.m)return err(p,'No tienes suficiente');p.m-=c;
      const grid=Array.from({length:6},()=>wpick(CFG.scratchW));const cnt={};grid.forEach(x=>cnt[x]=(cnt[x]||0)+1);let mult=0;for(const k in cnt)if(cnt[k]>=3)mult=Math.max(mult,CFG.scratchPay[k]);
      const w=Math.floor(c*mult);give(p,'Raspa y gana',w);send(p.id,{t:'r',g,grid,w,m:p.m});return}
    if(g==='keno'&&m.a==='play'){const b=betOf(p,m,2000);const pk=[...new Set((m.pick||[]).map(x=>x|0))].filter(x=>x>=1&&x<=40).slice(0,10);if(!b||!pk.length)return err(p,'Elige 1-10 números y apuesta');p.m-=b;
      const d=deck40(),hits=pk.filter(x=>d.includes(x)).length,mult=CFG.keno[pk.length][hits];const w=Math.floor(b*mult);give(p,'Keno',w);send(p.id,{t:'r',g,draw:d,hits,w,m:p.m});return}
    if(g==='plinko'&&m.a==='drop'){const b=betOf(p,m,3000);const tb=CFG.plinko[m.risk];if(!b||!tb)return err(p,'Apuesta no válida');p.m-=b;const path=Array.from({length:8},()=>Math.random()<.5?1:0),k=path.reduce((a,c)=>a+c,0);
      const w=Math.floor(b*tb[k]);give(p,'Plinko',w);send(p.id,{t:'r',g,path,k,w,mult:tb[k],m:p.m});return}
    if(g==='pkt')return pkt(p,m);if(g==='bj')return bj(p,m);if(g==='poker')return poker(p,m);if(g==='hilo')return hilo(p,m);if(g==='mines')return mines(p,m);if(g==='bacc')return bacc(p,m);
    if(g==='roulette')return roul(p,m);if(g==='crash')return crash(p,m);if(g==='horses')return horses(p,m)}
  const deck40=()=>{const a=Array.from({length:40},(_,i)=>i+1);for(let i=39;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,10)};
  /* --- Blackjack --- */
  function bj(p,m){let s=p.bj;const out=(end,res,w)=>send(p.id,{t:'r',g:'bj',pl:s.pl,de:end?s.de:[s.de[0],-1],pt:bjt(s.pl),dt:end?bjt(s.de):bjv(s.de[0]),end,res,w:w||0,m:p.m,dbl:!end&&s.pl.length===2&&p.m>=s.bet});
    const fin=()=>{while(bjt(s.de)<17)s.de.push(s.dk.pop());const pt=bjt(s.pl),dt=bjt(s.de);let res,w=0;
      if(pt>21)res='lose';else if(dt>21||pt>dt){res='win';w=s.bet*2}else if(pt===dt){res='push';w=s.bet}else res='lose';
      if(w)give(p,'Blackjack',w);else mon(p);p.bj=null;out(true,res,w)};
    if(m.a==='deal'){if(p.bj)return;const b=betOf(p,m,5000);if(!b)return err(p,'Apuesta no válida');p.m-=b;const dk=deck();s=p.bj={bet:b,dk,pl:[dk.pop(),dk.pop()],de:[dk.pop(),dk.pop()]};
      if(bjt(s.pl)===21){const dbj=bjt(s.de)===21;const w=dbj?b:Math.floor(b*2.5);give(p,'Blackjack',w);p.bj=null;send(p.id,{t:'r',g:'bj',pl:s.pl,de:s.de,pt:21,dt:bjt(s.de),end:true,res:dbj?'push':'bj',w,m:p.m});return}
      return out(false)}
    if(!s)return;
    if(m.a==='hit'){s.pl.push(s.dk.pop());if(bjt(s.pl)>=21)return bjt(s.pl)>21?(mon(p),p.bj=null,out(true,'lose',0)):fin();return out(false)}
    if(m.a==='stand')return fin();
    if(m.a==='double'&&s.pl.length===2&&p.m>=s.bet){p.m-=s.bet;s.bet*=2;s.pl.push(s.dk.pop());return fin()}}
  /* --- Póker de vídeo --- */
  function poker(p,m){let s=p.vp;
    if(m.a==='deal'){if(s)return;const b=betOf(p,m,1000);if(!b)return err(p,'Apuesta no válida');p.m-=b;const dk=deck();s=p.vp={bet:b,dk,h:[0,1,2,3,4].map(()=>dk.pop())};mon(p);send(p.id,{t:'r',g:'poker',h:s.h,end:false,m:p.m});return}
    if(!s||m.a!=='draw')return;const hold=m.hold||[];for(let i=0;i<5;i++)if(!hold[i])s.h[i]=s.dk.pop();const[nm,mu]=pokerEval(s.h),w=s.bet*mu;p.vp=null;give(p,'Póker de vídeo',w);send(p.id,{t:'r',g:'poker',h:s.h,end:true,name:nm,w,m:p.m})}
  /* --- Hi-Lo --- */
  function hilo(p,m){let s=p.hl;
    if(m.a==='start'){if(s)return;const b=betOf(p,m,2000);if(!b)return err(p,'Apuesta no válida');p.m-=b;s=p.hl={bet:b,c:Math.random()*52|0,mult:1,dk:deck()};mon(p);send(p.id,{t:'r',g:'hilo',c:s.c,mult:1,end:false,m:p.m,ph:ph(s.c),pl:pl(s.c)});return}
    if(!s)return;
    if(m.a==='cash'){if(s.mult<=1)return;const w=Math.floor(s.bet*s.mult);p.hl=null;give(p,'Hi-Lo',w);send(p.id,{t:'r',g:'hilo',c:s.c,end:true,res:'cash',w,m:p.m});return}
    if(m.a==='guess'){const r=s.c%13,hi=m.dir==='hi';const pc=hi?(12-r)/13:r/13;if(pc<=0)return;const n=Math.random()*52|0,nr=n%13;const win=hi?nr>r:nr<r;
      if(!win){p.hl=null;mon(p);send(p.id,{t:'r',g:'hilo',c:n,end:true,res:'lose',w:0,m:p.m});return}s.mult=Math.round(s.mult*.95/pc*100)/100;s.c=n;send(p.id,{t:'r',g:'hilo',c:n,mult:s.mult,end:false,m:p.m,ph:ph(n),pl:pl(n)})}}
  const ph=c=>Math.round((12-c%13)/13*1000)/10,pl=c=>Math.round((c%13)/13*1000)/10;
  /* --- Minas --- */
  function mines(p,m){let s=p.mi;const mult=(n,k)=>{let r=.96;for(let i=0;i<n;i++)r*=(25-i)/(25-k-i);return Math.round(r*100)/100};
    if(m.a==='start'){if(s)return;const b=betOf(p,m,2000),k=cl(m.k|0,1,20);if(!b)return err(p,'Apuesta no válida');p.m-=b;const a=Array.from({length:25},(_,i)=>i);for(let i=24;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}
      s=p.mi={bet:b,k,mines:new Set(a.slice(0,k)),open:[]};mon(p);send(p.id,{t:'r',g:'mines',open:[],mult:1,next:mult(1,k),end:false,m:p.m});return}
    if(!s)return;
    if(m.a==='pick'){const i=m.i|0;if(i<0||i>24||s.open.includes(i))return;if(s.mines.has(i)){p.mi=null;mon(p);send(p.id,{t:'r',g:'mines',open:s.open,boom:i,mines:[...s.mines],end:true,w:0,m:p.m});return}
      s.open.push(i);const mu=mult(s.open.length,s.k);if(s.open.length===25-s.k){const w=Math.floor(s.bet*mu);p.mi=null;give(p,'Minas',w);send(p.id,{t:'r',g:'mines',open:s.open,mult:mu,mines:[...s.mines],end:true,w,m:p.m});return}
      send(p.id,{t:'r',g:'mines',open:s.open,mult:mu,next:mult(s.open.length+1,s.k),end:false,m:p.m});return}
    if(m.a==='cash'&&s.open.length){const mu=mult(s.open.length,s.k),w=Math.floor(s.bet*mu);p.mi=null;give(p,'Minas',w);send(p.id,{t:'r',g:'mines',open:s.open,mult:mu,mines:[...s.mines],end:true,w,m:p.m})}}
  /* --- Baccarat --- */
  function bacc(p,m){if(m.a!=='bet')return;const b=betOf(p,m,5000),side=m.side;if(!b||!['p','b','t'].includes(side))return err(p,'Apuesta no válida');p.m-=b;const dk=deck(),pl=[dk.pop(),dk.pop()],ba=[dk.pop(),dk.pop()];
    const tot=h=>h.reduce((a,c)=>a+bcv(c),0)%10;let pt=tot(pl),bt=tot(ba);
    if(pt<8&&bt<8){let p3=-1;if(pt<=5){pl.push(dk.pop());p3=bcv(pl[2]);pt=tot(pl)}
      let draw=false;if(p3<0)draw=bt<=5;else draw=bt<=2||(bt===3&&p3!==8)||(bt===4&&p3>=2&&p3<=7)||(bt===5&&p3>=4&&p3<=7)||(bt===6&&(p3===6||p3===7));
      if(draw){ba.push(dk.pop());bt=tot(ba)}}
    const win=pt>bt?'p':bt>pt?'b':'t';let w=0;if(win===side)w=side==='p'?b*2:side==='b'?Math.floor(b*1.95):b*9;else if(win==='t'&&side!=='t')w=b;
    give(p,'Baccarat',w);send(p.id,{t:'r',g:'bacc',pl,ba,pt,bt,win,w,m:p.m})}
  /* --- Ruleta --- */
  function roul(p,m){const T=S.rl[m.i|0];if(!T)return;
    if(m.a==='bet'){if(T.ph!=='bet')return err(p,'Mesa girando: espera a la siguiente ronda');const b=betOf(p,m,5000);const k=String(m.k);if(!b||!/^(red|black|even|odd|low|high|d[123]|c[123]|\d{1,2})$/.test(k)||(/^\d/.test(k)&&+k>36))return err(p,'Apuesta no válida');
      p.m-=b;if(!p.rb||p.rb.i!==T.i||p.rb.r!==T.r)p.rb={i:T.i,r:T.r,bets:{}};p.rb.bets[k]=(p.rb.bets[k]||0)+b;mon(p);send(p.id,{t:'r',g:'roulette',bets:p.rb.bets,m:p.m});return}
    if(m.a==='clear'&&T.ph==='bet'&&p.rb&&p.rb.i===T.i){let t=0;for(const k in p.rb.bets)t+=p.rb.bets[k];p.m+=t;p.rb=null;mon(p);send(p.id,{t:'r',g:'roulette',bets:{},m:p.m})}}
  function roulPay(T){const n=T.n,col=n===0?'':REDS.has(n)?'red':'black';
    for(const p of P()){if(!p.rb||p.rb.i!==T.i||p.rb.r!==T.r)continue;let w=0,tb=0;for(const k in p.rb.bets){const a=p.rb.bets[k];tb+=a;
      if(/^\d/.test(k)){if(+k===n)w+=a*36}else if(n>0){if(k===col||k==='even'&&n%2===0||k==='odd'&&n%2===1||k==='low'&&n<=18||k==='high'&&n>=19)w+=a*2;
        else if(k==='d1'&&n<=12||k==='d2'&&n>12&&n<=24||k==='d3'&&n>24)w+=a*3;else if(k==='c1'&&n%3===1||k==='c2'&&n%3===2||k==='c3'&&n%3===0)w+=a*3}}
      p.rb=null;if(w)give(p,'Ruleta',w);send(p.id,{t:'r',g:'roulette',bets:{},res:{n,w,tb},m:p.m})}}
  const pkSend=T=>send(null,{t:'pk',i:T.i,ph:T.ph,tl:Math.max(0,Math.round(T.tl)),seats:[...T.seats].map(([id,s])=>[id,s.nm,s.b]),res:T.res});
  function pkt(p,m){const T=S.pk[m.i|0];if(!T)return;
    if(m.a==='join'){if(T.ph!=='bet')return err(p,'Mano en curso: espera a la siguiente');if(T.seats.has(p.id))return err(p,'Ya estás sentado');if(T.seats.size>=5)return err(p,'Mesa llena');const b=betOf(p,m,5000);if(!b)return err(p,'Apuesta no válida');
      p.m-=b;T.seats.set(p.id,{b,nm:p.nm});if(T.seats.size===1)T.tl=20;mon(p);pkSend(T);return}
    if(m.a==='leave'&&T.ph==='bet'&&T.seats.has(p.id)){p.m+=T.seats.get(p.id).b;T.seats.delete(p.id);mon(p);pkSend(T)}}
  function pkShow(T){const dk=deck(),hs=[...T.seats].map(([id,s])=>({id,nm:s.nm,b:s.b,h:[dk.pop(),dk.pop(),dk.pop(),dk.pop(),dk.pop()],w:0})),res={hands:hs,dealer:null};
    hs.forEach(x=>{const r=hrank(x.h);x.sc=r.sc;x.rn=r.name});
    if(hs.length===1){const x=hs[0],d=[dk.pop(),dk.pop(),dk.pop(),dk.pop(),dk.pop()],r=hrank(d);res.dealer={h:d,rn:r.name};x.w=x.sc>r.sc?x.b*2:x.sc===r.sc?x.b:0;x.vs='banca'}
    else{const pot=hs.reduce((a,x)=>a+x.b,0),best=Math.max(...hs.map(x=>x.sc)),ws=hs.filter(x=>x.sc===best);ws.forEach(x=>x.w=Math.floor(pot*.95/ws.length));res.pot=pot}
    for(const x of hs){const p=S.players.get(x.id);if(p)give(p,'Póker',x.w);delete x.sc}
    T.res=res;T.ph='show';T.tl=9;T.seats.clear();pkSend(T)}
  /* --- Crash --- */
  const cmult=t=>Math.exp(.1*t);
  function crash(p,m){const C=S.cr;
    if(m.a==='bet'){if(C.ph!=='bet')return err(p,'Ronda en curso');if(C.bets.has(p.id))return;const b=betOf(p,m,5000);if(!b)return err(p,'Apuesta no válida');p.m-=b;C.bets.set(p.id,{b,out:0});mon(p);send(p.id,{t:'r',g:'crash',bet:b,m:p.m});return}
    if(m.a==='cash'&&C.ph==='run'){const e=C.bets.get(p.id);if(!e||e.out)return;e.out=Math.floor(C.m*100)/100;const w=Math.floor(e.b*e.out);give(p,'Crash',w);send(p.id,{t:'r',g:'crash',cash:e.out,w,m:p.m})}}
  /* --- Carreras --- */
  function horses(p,m){const H=S.hs;if(m.a!=='bet')return;if(H.ph!=='bet')return err(p,'Carrera en curso');const b=betOf(p,m,2000),h=m.h|0;if(!b||h<0||h>5)return err(p,'Apuesta no válida');p.m-=b;
    const a=H.bets.get(p.id)||[];a.push({h,b});H.bets.set(p.id,a);mon(p);send(p.id,{t:'r',g:'horses',bets:a,m:p.m})}
  function tick(dt){S.t+=dt;
    /* ruleta */
    for(const T of S.rl){T.tl-=dt;if(T.tl<=0){if(T.ph==='bet'){T.ph='spin';T.tl=7;T.n=Math.random()*37|0;T.r=(T.r||0)+1;send(null,{t:'rl',i:T.i,ph:T.ph,tl:T.tl,n:T.n,hist:T.hist})}
      else if(T.ph==='spin'){T.ph='res';T.tl=6;T.hist=[T.n,...T.hist].slice(0,10);roulPay(T);send(null,{t:'rl',i:T.i,ph:T.ph,tl:T.tl,n:T.n,hist:T.hist})}
      else{T.ph='bet';T.tl=22;T.r=(T.r||0);send(null,{t:'rl',i:T.i,ph:T.ph,tl:T.tl,n:-1,hist:T.hist})}}
      T.acc=(T.acc||0)+dt;if(T.acc>=1){T.acc=0;send(null,{t:'rl',i:T.i,ph:T.ph,tl:Math.round(T.tl),n:T.ph==='bet'?-1:T.n,hist:T.hist})}}
    for(const T of S.pk){if(T.ph==='bet'){if(T.seats.size){T.tl-=dt;if(T.tl<=0)pkShow(T)}}else{T.tl-=dt;if(T.tl<=0){T.ph='bet';T.tl=20;T.res=null;pkSend(T)}}if((S.t*1|0)!==((S.t-dt)*1|0)&&(T.seats.size||T.ph==='show'))pkSend(T)}
    /* crash */
    const C=S.cr;if(C.ph==='bet'){C.tl-=dt;if(C.tl<=0){C.ph='run';C.t=0;C.m=1;const u=Math.random();C.cp=Math.min(500,Math.max(1,Math.floor(96/(1-u))/100));C.tc=Math.log(C.cp)/.1}}
    else if(C.ph==='run'){C.t+=dt;C.m=cmult(C.t);if(C.t>=C.tc){C.ph='crashed';C.m=C.cp;C.tl=5;C.hist=[C.cp,...C.hist].slice(0,8);for(const [id,e] of C.bets){const p=S.players.get(id);if(p&&!e.out)send(id,{t:'r',g:'crash',lost:true,m:p.m})}C.bets.clear()}}
    else{C.tl-=dt;if(C.tl<=0){C.ph='bet';C.tl=9;C.m=1}}
    send(null,{t:'cr',ph:C.ph,tl:Math.max(0,Math.round(C.tl*10)/10),m:Math.round(C.m*100)/100,hist:C.hist,n:C.bets.size});
    /* carreras */
    const H=S.hs;if(H.ph==='bet'){H.tl-=dt;if(H.tl<=0){H.ph='race';H.t=0;const w=CFG.horses.w.slice(),ord=[];for(let k=0;k<6;k++){const i=wpick(w);ord.push(i);w[i]=0;if(w.every(x=>x===0))break}
        for(let i=0;i<6;i++)if(!ord.includes(i))ord.push(i);H.ord=ord;H.T=[];ord.forEach((h,r)=>H.T[h]=14+r*.7+Math.random()*.4);H.win=ord[0]}}
    else if(H.ph==='race'){H.t+=dt;H.pos=H.T.map((T,i)=>Math.min(100,100*H.t/T+(H.t<T?3*Math.sin(H.t*3+i*1.7):0)));
      if(H.t>=Math.max(...H.T)){H.ph='res';H.tl=9;H.pos=H.pos.map(()=>100);H.hist=[H.win,...H.hist].slice(0,6);
        for(const [id,a] of H.bets){const p=S.players.get(id);if(!p)continue;let w=0;for(const x of a)if(x.h===H.win)w+=Math.floor(x.b*.9/CFG.horses.w[x.h]);if(w)give(p,'Carreras',w);send(id,{t:'r',g:'horses',bets:[],res:{win:H.win,w},m:p.m})}H.bets.clear()}}
    else{H.tl-=dt;if(H.tl<=0){H.ph='bet';H.tl=25;H.pos=[0,0,0,0,0,0]}}
    if(H.ph!=='bet'||(S.t*1|0)!==((S.t-dt)*1|0))send(null,{t:'hs',ph:H.ph,tl:Math.max(0,Math.round(H.tl)),pos:H.pos.map(v=>Math.round(v*10)/10),win:H.ph==='res'?H.win:-1,hist:H.hist});
    /* posiciones y ranking */
    send(null,{t:'s',ps:P().map(p=>[p.id,p.x,p.y,p.z,Math.round(p.a*100)/100,p.fl,p.an])});
    S.gt-=dt;if(S.gt<=0){S.gt=1.5;let tot=0;for(const q of P())tot+=q.m;let first=0;if(!S.won&&tot>=CFG.goal){S.won=1;first=1}send(null,{t:'goal',tot,goal:CFG.goal,ok:S.won,first})}
    S.lb-=dt;if(S.lb<=0){S.lb=5;send(null,{t:'lb',l:P().sort((a,b)=>b.m-a.m).slice(0,8).map(p=>[p.nm,p.m])})}}
  return{join,leave,msg,tick,exp,size:()=>S.players.size,S}}


const PORT=process.env.PORT||3000;
let html='';try{html=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').replace('<!--SERVER-->','<script>window.CASINO_SERVER=1</script>')}catch(e){html='<h1>Falta index.html</h1>'}
const musFile=n=>[path.join(__dirname,'musica'+n+'.mp3'),path.join(__dirname,'music',n+'.mp3')].find(f=>fs.existsSync(f));
for(const n of [1,2,3])console.log('musica'+n+':',musFile(n)||'NO ENCONTRADO');
const srv=http.createServer((q,r)=>{const mm=/^\/(?:musica|music\/)(\d)\.mp3(?:\?.*)?$/.exec(q.url);if(mm){try{const f=musFile(mm[1]),st=fs.statSync(f),rg=q.headers.range,m=rg&&/bytes=(\d*)-(\d*)/.exec(rg);if(m){const s0=m[1]?+m[1]:0,e0=m[2]?Math.min(+m[2],st.size-1):st.size-1;r.writeHead(206,{'content-type':'audio/mpeg','accept-ranges':'bytes','content-range':'bytes '+s0+'-'+e0+'/'+st.size,'content-length':e0-s0+1});fs.createReadStream(f,{start:s0,end:e0}).pipe(r)}else{r.writeHead(200,{'content-type':'audio/mpeg','accept-ranges':'bytes','content-length':st.size,'cache-control':'public,max-age=86400'});fs.createReadStream(f).pipe(r)}}catch(e){r.writeHead(404);r.end()}return}if(q.url.startsWith('/healthz')){r.writeHead(200);return r.end('ok')}r.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'no-cache'});r.end(html)});
const wss=new WebSocketServer({server:srv,path:'/ws',maxPayload:8192});
const rooms=new Map();let nid=1;
function getRoom(code){let R=rooms.get(code);if(R)return R;R={code,socks:new Map()};R.sim=createCasino(code,(to,m)=>{const s=JSON.stringify(m);if(to==null){for(const w of R.socks.values())if(w.readyState===1)w.send(s)}else{const w=R.socks.get(to);if(w&&w.readyState===1)w.send(s)}});rooms.set(code,R);return R}
const rnd=()=>Array.from({length:4},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.random()*32|0]).join('');
function bestPublic(){let best=null;for(const R of rooms.values())if(R.code[0]==='P'&&R.sim.size()<20&&(!best||R.sim.size()>best.sim.size()))best=R;return best?best.code:'P'+rnd()}
function leave(ws){const R=ws.room;if(!R)return;R.sim.leave(ws.id);R.socks.delete(ws.id);ws.room=null;if(!R.socks.size)rooms.delete(R.code)}
wss.on('connection',ws=>{ws.id=nid++;ws.isAlive=true;ws.on('pong',()=>ws.isAlive=true);ws.room=null;ws.nmsg=0;ws.nt=0;
  ws.on('message',(d,bin)=>{if(bin){const now=Date.now();if(now-(ws.bt||0)>1000){ws.bt=now;ws.bn=0}if(++ws.bn>70||!ws.room||d.length<16||d.length>4000)return;const o=Buffer.allocUnsafe(d.length+2);o.writeUInt16LE(ws.id&0xffff,0);Buffer.from(d).copy(o,2);for(const w of ws.room.socks.values())if(w!==ws&&w.readyState===1&&w.bufferedAmount<200000)w.send(o,{binary:true});return}const now=Date.now();if(now-ws.nt>1000){ws.nt=now;ws.nmsg=0}if(++ws.nmsg>60)return;let m;try{m=JSON.parse(d)}catch(e){return}if(!m||typeof m!=='object')return;
    if(!ws.room){if(m.t!=='join')return;let code=String(m.code||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,10);code=code.length>=2?'C'+code:bestPublic();const R=getRoom(code);R.socks.set(ws.id,ws);
      if(!R.sim.join(ws.id,m.nm,m.sk,m.sv)){R.socks.delete(ws.id);if(!R.socks.size)rooms.delete(code);ws.send(JSON.stringify({t:'err',m:'La sala está llena'}));return}ws.room=R;return}
    ws.room.sim.msg(ws.id,m)});
  ws.on('close',()=>leave(ws))});
setInterval(()=>{for(const R of rooms.values())R.sim.tick(1/15)},1000/15);
setInterval(()=>{for(const w of wss.clients){if(!w.isAlive){w.terminate();continue}w.isAlive=false;try{w.ping()}catch(e){}}},25000);
srv.listen(PORT,()=>console.log('Casino Las Vegues en puerto '+PORT));
