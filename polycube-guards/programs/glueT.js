// Complete generation of X(g,e) for (g,3), 8<=g<=11 and (13,4) in d=3 by the case split proved in result.md (section 4).
// node glueT.js g e
const L=require('./lib.js'),A=require('./abs.js'),fs=require('fs');
const D=L.D,neg=v=>v.map(x=>-x),add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1]&&a[2]===b[2],perp=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]===0;
const straight=(x,e)=>[[add(x,e),0],[add(add(x,e),e),1]],bent=(x,e,f)=>[[add(x,e),0],[add(add(x,e),f),1]];
const pair=(z,e)=>[[z,0],[add(z,e),0],[add(add(z,e),e),1],[add(z,neg(e)),1]]; // z=core, h, b(hidden c), y(hidden leaf)
const plusH=(P,i)=>P.map((c,j)=>j===i?[c[0],c[1]+1]:c);
function pieces(t){const out=[],av=D.filter(e=>!eq(e,neg(t))),o=[0,0,0];const put=(K,x,P)=>out.push({K,x,P});
 // hubs: all legs straight, or exactly one bent leg (e,f) with the others among -e,-f   (H)
 const hubs=[];for(let m=1;m<32;m++){const E=av.filter((_,i)=>m>>i&1);if(E.length>=2)hubs.push([E.length,[[o,0],...E.flatMap(e=>straight(o,e))]]);}
 for(const e of av)for(const f of D)if(perp(e,f)){const oth=[neg(e),neg(f)].filter(g=>av.some(a=>eq(a,g)));for(let m=1;m<1<<oth.length;m++){const E=oth.filter((_,i)=>m>>i&1);hubs.push([1+E.length,[[o,0],...bent(o,e,f),...E.flatMap(g=>straight(o,g))]]);}}
 for(const [p,P] of hubs){put(p,1,P);put(p,2,plusH(P,0));}
 // pair child as T_z, 1 or 2 extra cubes (leaves on z or y, or a small child of z with one leaf)
 for(const e of av)if(perp(e,t)){const p=pair(o,e);put(2,1,plusH(p,0));put(2,1,plusH(p,3));put(2,2,plusH(plusH(p,0),0));put(2,2,plusH(plusH(p,0),3));put(2,2,plusH(plusH(p,3),3));
  for(const s of av)if(perp(s,e))put(2,2,[...p,[s,1]]);}
 // III_a, III_b, III_c with q = 0 or 1 extra leaf (on w, on a core z, on a y)
 const ext=(K,P,where)=>{put(K,1,P);for(const i of where)put(K,2,plusH(P,i));};
 for(const s of av)for(const e of D)if(perp(e,s)){const z=add(o,s),B=[[o,0],...pair(z,e)];ext(2,B,[0,1,4]);
  if(perp(s,t)){const s2=neg(s);ext(3,[...B,...straight(o,s2)],[0,1,4]);for(const f of D)if(perp(s2,f))ext(3,[...B,...bent(o,s2,f)],[0,1,4]);
   for(const e2 of D)if(perp(e2,s))ext(4,[...B,...pair(add(o,s2),e2)],[0,1,4,5,8]);}}
 // path of four cubes z,h,b,c hanging at z (one guard), only used for g=8: straight/bent in every way
 for(const e of av){put(1,1,[[o,0],...straight(o,e)]);for(const f of D)if(perp(e,f))put(1,1,[[o,0],...bent(o,e,f)]);}
 return out;}
const g=+process.argv[2],e=+process.argv[3];const src=(g2,e2)=>{for(const f of [`abs/S_${g2}_${e2}.json`,`T_${g2}_${e2}.json`])if(fs.existsSync(f))return JSON.parse(fs.readFileSync(f));if((e2===0&&g2>=3)||(e2===1&&g2>=7)||(e2===2&&g2>=8)||(e2===3&&g2>=12)||e2<0)return[];throw `missing ${g2},${e2}`;};
const jobs=[];for(let K=1;K<=5;K++)for(let x=1;x<=2;x++)for(const k of src(g-K,e-x))jobs.push([K,x,k]);
const pf=`T_${g}_${e}.part`;const st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,out:[],n:0};const out=new Set(st.out);let i=st.i,n=st.n;const t0=Date.now();const cache=new Map();
for(;i<jobs.length&&Date.now()-t0<75000;i++){const [K,x,key]=jobs[i],B0=A.fromKey(key);
 if(K===1&&x===1)A.attach(B0,4,g,out); // T_h with four cubes
 const set=new Set(B0.map(v=>L.enc(v[0],v[1],v[2])));const bases=[];
 B0.forEach((v,q)=>{bases.push([B0,[v[0],v[1],v[2]],set]);if(v[3])for(const d of D){const y=add(v,d);if(set.has(L.enc(...y)))continue;const B=B0.map(c=>c.slice());B[q][3]--;B.push([...y,0]);const s2=new Set(set);s2.add(L.enc(...y));bases.push([B,y,s2]);}});
 for(const [B,y,s] of bases)for(const t of D){const top=add(y,t);if(s.has(L.enc(...top)))continue;const tk=t.join();if(!cache.has(tk))cache.set(tk,pieces(t));
  for(const pc of cache.get(tk)){if(pc.K!==K||pc.x!==x)continue;const loc=new Set();let ok=true;const C=B.slice();for(const [c,h] of pc.P){const q=add(top,c),en=L.enc(...q);if(s.has(en)||loc.has(en)){ok=false;break;}loc.add(en);C.push([q[0],q[1],q[2],h]);}
   if(!ok)continue;n++;if(A.need(C,g))out.add(A.canon(C));}}}
if(i<jobs.length){fs.writeFileSync(pf,JSON.stringify({i,out:[...out],n}));console.log(`X(${g},${e}) partial`,i,'/',jobs.length,'placements',n,'kept',out.size);}
else{fs.writeFileSync(`T_${g}_${e}.json`,JSON.stringify([...out]));if(fs.existsSync(pf))fs.unlinkSync(pf);console.log(`X(${g},${e}) DONE: ${3*g+e} cubes needing ${g}:`,out.size,'abstract shapes; jobs',jobs.length,'placements',n);}
