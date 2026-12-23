// Glue every bottom piece S with |S| = 3K+1 onto every abstract shape of S(g-K, e-1); keep those with gammaAbs >= g.
// usage: node glueS.js g e  -> writes glue_g_e.json (progress in .part). Pieces: hubs with p=2..5 legs, pair child with one extra cube, III_a, III_b, III_c.
const L=require('./lib.js'),A=require('./abs.js'),fs=require('fs');
const D=L.D,neg=v=>v.map(x=>-x),add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1]&&a[2]===b[2],perp=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]===0;
// leg at base x in direction e: list of variants, each a list of [cube,hidden]
const legs=(x,e,bentOK)=>{const h=add(x,e);const r=[[[h,0],[add(h,e),1]]];if(bentOK)for(const f of D)if(perp(e,f))r.push([[h,0],[add(h,f),1]]);return r;};
const pair=(z,e)=>[[z,0],[add(z,e),0],[add(add(z,e),e),1],[add(z,neg(e)),1]];
function piecesAt(top,t){ // top = v+t, parent v = top-t; returns [K, cubes]
 const out=[],av=D.filter(e=>!eq(e,neg(t)));
 for(let m=1;m<32;m++){const E=av.filter((_,i)=>m>>i&1);if(E.length<2)continue;
  let acc=[[[top,0]]];for(const e of E){const n=[];for(const a of acc)for(const l of legs(top,e,E.length<=3))n.push([...a,...l]);acc=n;}for(const a of acc)out.push([E.length,a]);}
 for(const e of av)if(perp(e,t)){const p=pair(top,e);const q1=p.map(x=>[x[0],x[1]]);q1[0][1]++;out.push([2,q1]);const q2=p.map(x=>[x[0],x[1]]);q2[3][1]++;out.push([2,q2]);}
 for(const s of av)for(const e of D)if(perp(e,s)){const z=add(top,s);const base=[[top,0],...pair(z,e)];out.push([2,base]);
  if(perp(s,t)){const s2=neg(s);for(const l of legs(top,s2,true))out.push([3,[...base,...l]]);
   for(const e2 of D)if(perp(e2,s))out.push([4,[...base,...pair(add(top,s2),e2)]]);}}
 return out;}
if(require.main===module){
const g=+process.argv[2],e=+process.argv[3],only=process.argv[4]?process.argv[4].split(',').map(Number):[2,3,4,5];
const jobs=[];for(const K of only){const f=`abs/S_${g-K}_${e-1}.json`;if(!fs.existsSync(f))throw 'missing '+f;for(const k of JSON.parse(fs.readFileSync(f)))jobs.push([K,k]);}
const tag=`glue_${g}_${e}_${only.join('')}`,pf=tag+'.part';const st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,out:[],n:0};const out=new Set(st.out);let i=st.i,n=st.n;const t0=Date.now();
const cache=new Map();const pcs=(t)=>{const k=t.join();if(!cache.has(k))cache.set(k,piecesAt([0,0,0],t));return cache.get(k);};
for(;i<jobs.length&&Date.now()-t0<75000;i++){const [K,key]=jobs[i],B0=A.fromKey(key);const set=new Set(B0.map(v=>L.enc(v[0],v[1],v[2])));const bases=[];
 B0.forEach((v,q)=>{bases.push([B0,[v[0],v[1],v[2]],set]);if(v[3])for(const d of D){const y=add(v,d);if(set.has(L.enc(...y)))continue;const B=B0.map(x=>x.slice());B[q][3]--;B.push([...y,0]);const s2=new Set(set);s2.add(L.enc(...y));bases.push([B,y,s2]);}});
 for(const [B,y,s] of bases)for(const t of D){const top=add(y,t);if(s.has(L.enc(...top)))continue;
  for(const [k,P] of pcs(t)){if(k!==K)continue;const loc=new Set();let ok=true;const C=B.slice();for(const [c,h] of P){const q=add(top,c),en=L.enc(...q);if(s.has(en)||loc.has(en)){ok=false;break;}loc.add(en);C.push([q[0],q[1],q[2],h]);}
   if(!ok)continue;n++;if(A.need(C,g))out.add(A.canon(C));}}}
if(i<jobs.length){fs.writeFileSync(pf,JSON.stringify({i,out:[...out],n}));console.log(tag,'partial',i,'/',jobs.length,'placements',n,'kept',out.size);}
else{fs.writeFileSync(tag+'.json',JSON.stringify([...out]));if(fs.existsSync(pf))fs.unlinkSync(pf);console.log(tag,'DONE jobs',jobs.length,'placements',n,'needing',g,':',out.size);}
}
module.exports={piecesAt};
