// exhaustive test of Lemma P': II = path c1 b1 k1 k2 b2 c2 (b1..b2 straight, c1,c2 off line); any extra cube y touching any cube of II:
// then y and ONE cube of II cover II, using only cubes of II u {y} (rule R). Also Lemma S: 6-cube shapes needing 2 are exactly these.
function run(d){const add=(a,b)=>a.map((x,i)=>x+b[i]);const E=[];for(let i=0;i<d;i++)for(const s of[1,-1]){const v=Array(d).fill(0);v[i]=s;E.push(v);}
 const ax=E[0];const sc=(k)=>ax.map(x=>x*k);const line=[0,1,2,3].map(sc);
 const covers=(S,x,c)=>{const rg=c.map((ci,i)=>{const t=ci-x[i];if(t>1)return Array.from({length:t},(_,j)=>x[i]+1+j);if(t<-1)return Array.from({length:-t},(_,j)=>ci+j);return[ci];});
  const go=(i,v)=>i===d?S.has(v.join()):rg[i].every(y=>go(i+1,[...v,y]));return go(0,[]);};
 let n=0,bad=0;for(const f of E.slice(2))for(const g of E.slice(2)){const II=[add(line[0],f),...line,add(line[3],g)];const base=new Set(II.map(v=>v.join()));
  if(d<=4){let one=II.some(x=>II.every(c=>covers(base,x,c)));if(one){bad++;console.log('II coverable by 1?',f,g);}}
  const ys=new Set();const box=(i,v,c)=>{if(i===d){const k=v.join();if(!base.has(k))ys.add(k);return;}for(const t of[-1,0,1])box(i+1,[...v,c[i]+t],c);};for(const c of II)box(0,[],c);
  for(const k of ys){const y=k.split(',').map(Number),S=new Set([...base,k]);const rest=II.filter(c=>!covers(S,y,c));n++;if(!II.some(x=>rest.every(c=>covers(S,x,c)))){bad++;console.log('fail',f,g,y);}}}
 console.log('d',d,'placements',n,'failures',bad);}
run(2);run(3);run(4);run(5);
