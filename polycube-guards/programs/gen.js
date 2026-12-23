// Same abstract layers as abs.js, written for any dimension d (second implementation, own canonical form and own cover search).
// usage: node gen.js d e gmax
const fs=require('fs');const d=+process.argv[2];
const N1=64,OFF=30;const pw=[];for(let i=0,p=8;i<d;i++,p*=N1)pw.push(p);
const code=v=>{let s=0;for(let i=0;i<d;i++)s+=(v[i]+OFF)*pw[i];return s;};
const dirs=[];for(let i=0;i<d;i++)for(const s of[1,-1]){const v=Array(d).fill(0);v[i]=s;dirs.push(v);}
const plus=(a,b)=>{const r=new Array(d);for(let i=0;i<d;i++)r[i]=a[i]+b[i];return r;};
// canonical form: colour cubes by a symmetry-invariant signature first, then minimise over signed permutations
function permsOf(n){if(n===0)return[[]];const r=[];for(const p of permsOf(n-1))for(let i=0;i<n;i++){const q=p.slice();q.splice(i,0,n-1);r.push(q);}return r;}
const PP=permsOf(d),SY=[];for(const p of PP)for(let s=0;s<1<<d;s++)SY.push([p,p.map((_,i)=>s>>i&1?-1:1)]);
function canon(A){ // A: [coords, hc]
 const n=A.length,lo=Array(d).fill(1e9),hi=Array(d).fill(-1e9);for(const [v] of A)for(let i=0;i<d;i++){if(v[i]<lo[i])lo[i]=v[i];if(v[i]>hi[i])hi[i]=v[i];}
 const ext=lo.map((l,i)=>hi[i]-l);const sorted=[...ext].sort((a,b)=>b-a).join();let best=null;
 for(const [p,s] of SY){if(p.map(i=>ext[i]).join()!==sorted)continue; // only orientations with decreasing extents
  const r=new Float64Array(n);for(let j=0;j<n;j++){let x=A[j][1];for(let i=0;i<d;i++){const q=p[i];x+=(s[i]>0?A[j][0][q]-lo[q]:hi[q]-A[j][0][q])*pw[i];}r[j]=x;}
  r.sort();if(!best){best=r;continue;}for(let j=0;j<n;j++){if(r[j]<best[j]){best=r;break;}if(r[j]>best[j])break;}}
 return Array.from(best).join();}
const un=k=>k.split(',').map(t=>{t=+t;const h=t%8;t=(t-h)/8;const v=[];for(let i=0;i<d;i++){v.push(t%N1);t=Math.floor(t/N1);}return[v,h];});
function coverable(A,k){ // k guards for all solids and hooks? BigInt-free: sets as Uint8 arrays, branch on rarest element, disjointness bound
 const n=A.length,S=new Set(A.map(a=>code(a[0])));const el=[];
 for(let c=0;c<n;c++){const by=[];for(let x=0;x<n;x++){const X=A[x][0],C=A[c][0];const rg=[];for(let i=0;i<d;i++){const t=C[i]-X[i];if(t>1){const q=[];for(let y=X[i]+1;y<=C[i];y++)q.push(y);rg.push(q);}else if(t<-1){const q=[];for(let y=C[i];y<X[i];y++)q.push(y);rg.push(q);}else rg.push([C[i]]);}
   const go=(i,s)=>{if(i===d)return S.has(s);for(const y of rg[i])if(!go(i+1,s+(y+OFF)*pw[i]))return false;return true;};if(go(0,0))by.push(x);}
  el.push(by);if(A[c][1])el.push(A.map((a,x)=>x).filter(x=>A[x][0].every((y,i)=>Math.abs(y-A[c][0][i])<=1)));}
 // keep only inclusion-minimal elements
 el.sort((a,b)=>a.length-b.length);const E=[];for(const e of el){const s=new Set(e);if(!E.some(f=>f.every(x=>s.has(x))))E.push(e);}
 const rec=(list,k)=>{if(!list.length)return true;if(!k)return false;const u=new Set();let r=0;for(const e of list)if(!e.some(x=>u.has(x))){r++;for(const x of e)u.add(x);}if(r>k)return false;
  for(const x of list[0])if(rec(list.filter(e=>!e.includes(x)),k-1))return true;return false;};
 return rec(E,k);}
const need=(A,g)=>g<=1||!coverable(A,g-1);
function kids(sz){const o=[];const rec=(l,m,K)=>{if(K.length)o.push([l,K.slice()]);for(let k=m;k+1<=l;k++){K.push(k);rec(l-k-1,k,K);K.pop();}};rec(sz-1,1,[]);return o.filter(([a,K])=>a+K.length<=2*d-1&&K.every(k=>k<=2*d-1)&&a<8);}
function attach(A,sz,g,out){const seen=new Set();const doBase=(B,y)=>{const S=new Set(B.map(a=>code(a[0])));for(const e of dirs){const h=plus(y,e);if(S.has(code(h)))continue;const nb=dirs.map(f=>plus(h,f)).filter(b=>!S.has(code(b)));
   for(const [n0,K] of kids(sz)){if(n0+K.length>nb.length)continue;const rec=(i,last,C,used)=>{if(i===K.length){const k=canon(C);if(seen.has(k)||out.has(k))return;seen.add(k);if(need(C,g))out.add(k);return;}
     for(let j=(i&&K[i]===K[i-1])?last+1:0;j<nb.length;j++)if(!used.has(j)){used.add(j);C.push([nb[j],K[i]]);rec(i+1,j,C,used);C.pop();used.delete(j);}};rec(0,-1,[...B,[h,n0]],new Set());}}};
 for(const a of A)doBase(A,a[0]);
 const S=new Set(A.map(a=>code(a[0])));A.forEach((a,i)=>{if(a[1])for(const e of dirs){const y=plus(a[0],e);if(S.has(code(y)))continue;const B=A.map((q,j)=>j===i?[q[0],q[1]-1]:q);B.push([y,0]);doBase(B,y);}});}
module.exports={canon,un,coverable,need,attach,dirs};
if(require.main===module){const e=+process.argv[3],gmax=+process.argv[4],dir='gen'+d;if(!fs.existsSync(dir))fs.mkdirSync(dir);const f=(g,e)=>`${dir}/S_${g}_${e}.json`;
 const load=(g,e)=>{if(3*g+e<1)return[];if(g===1){let ks=new Set([canon([[Array(d).fill(0),0]])]);for(let m=2;m<=3+e;m++){const o=new Set();for(const k of ks){const A=un(k),S=new Set(A.map(a=>code(a[0])));for(const a of A)for(const q of dirs){const y=plus(a[0],q);if(!S.has(code(y)))o.add(canon([...A,[y,0]]));}}ks=o;}return[...ks];}
  return JSON.parse(fs.readFileSync(f(g,e)));};
 const t0=Date.now();for(let g=2;g<=gmax;g++){if(fs.existsSync(f(g,e)))continue;const jobs=[];for(let s=0;e-s>=(g===2?-2:g===3?0:1);s++)for(const k of load(g-1,e-s))jobs.push([k,3+s]);
  const pf=f(g,e)+'.part';const st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,out:[]};const out=new Set(st.out);let i=st.i;
  for(;i<jobs.length&&Date.now()-t0<70000;i++)attach(un(jobs[i][0]),jobs[i][1],g,out);
  if(i<jobs.length){fs.writeFileSync(pf,JSON.stringify({i,out:[...out]}));console.log(`d=${d} S(${g},${e}) partial ${i}/${jobs.length} ${out.size}`);process.exit(0);}
  fs.writeFileSync(f(g,e),JSON.stringify([...out]));if(fs.existsSync(pf))fs.unlinkSync(pf);console.log(`d=${d} S(${g},${e}): ${3*g+e} cubes needing ${g}: ${out.size}  t=${(Date.now()-t0)/1000}`);}}
