// Abstract layers. Object: solid cubes [x,y,z,hc], hc = number of hidden leaves hanging on that cube (positions left open).
// size = solids + hidden. gammaAbs = least number of solid guards covering all solids (rule inside the solids) and touching every hook.
// gamma(P) <= gammaAbs(A) for each realisation P of A, so keeping A iff gammaAbs(A) >= g loses nothing.
// S(g,e): size 3g+e. S(g,e) <- S(g-1,e-s) + T_h of size 3+s, s>=0 (h attached to a solid cube or to a hidden leaf made solid).
const L=require('./lib.js'),{cover}=require('./lib2.js'),fs=require('fs');
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];const syms=[];for(const p of perms)for(let s=0;s<8;s++)syms.push([p,s&1?-1:1,s&2?-1:1,s&4?-1:1]);
function canon(A){const n=A.length;let best=null;const r=new Float64Array(n);const X=new Int32Array(n),Y=new Int32Array(n),Z=new Int32Array(n);
 for(const [p,a,b,c] of syms){let mx=1e9,my=1e9,mz=1e9;for(let i=0;i<n;i++){const v=A[i];X[i]=a*v[p[0]];Y[i]=b*v[p[1]];Z[i]=c*v[p[2]];if(X[i]<mx)mx=X[i];if(Y[i]<my)my=Y[i];if(Z[i]<mz)mz=Z[i];}
  for(let i=0;i<n;i++)r[i]=(((X[i]-mx)*64+(Y[i]-my))*64+(Z[i]-mz))*8+A[i][3];r.sort();
  if(!best){best=Float64Array.from(r);continue;}for(let i=0;i<n;i++){if(r[i]<best[i]){best=Float64Array.from(r);break;}if(r[i]>best[i])break;}}
 return Array.from(best).join();}
const fromKey=s=>s.split(',').map(t=>{t=+t;const h=t%8;t=(t-h)/8;return[t>>12,(t>>6)&63,t&63,h];});
const solids=A=>A.map(v=>[v[0],v[1],v[2]]);const hooks=A=>{const o=[];for(const v of A)if(v[3])o.push([v[0],v[1],v[2]]);return o;};
const need=(A,g)=>g<=1||!cover(solids(A),hooks(A),g-1);
// piece shapes T_h: list of {n0, kids:[n_i>=1...]} with 1+n0+sum(1+n_i)=3+s
function pieces(sz){const out=[];const rec=(left,min,kids)=>{if(kids.length)out.push({n0:left,kids:[...kids]});for(let k=min;k+1<=left&&k<=5;k++){kids.push(k);rec(left-k-1,k,kids);kids.pop();}};rec(sz-1,1,[]);return out.filter(p=>p.n0+p.kids.length<=5);}
const E=(x,y,z)=>L.enc(x,y,z);
function attach(A,sz,g,out){ // all A + T_h of size sz with gammaAbs>=g
 const set=new Set(A.map(v=>E(v[0],v[1],v[2])));const bases=[];
 A.forEach((v,i)=>{bases.push([A,i,set]);if(v[3])for(const d of L.D){const y=[v[0]+d[0],v[1]+d[1],v[2]+d[2],0];if(set.has(E(...y)))continue;const B=A.map(q=>q.slice());B[i][3]--;B.push(y);const s2=new Set(set);s2.add(E(y[0],y[1],y[2]));bases.push([B,B.length-1,s2]);}});
 const seen=new Set();const ps=pieces(sz);
 for(const [B,i,st] of bases)for(const d of L.D){const h=[B[i][0]+d[0],B[i][1]+d[1],B[i][2]+d[2]];if(st.has(E(...h)))continue;
  const nb=L.D.map(e=>[h[0]+e[0],h[1]+e[1],h[2]+e[2]]).filter(b=>!st.has(E(...b)));
  for(const p of ps){if(p.kids.length+p.n0>nb.length)continue;
   const rec=(k,used,C)=>{if(k===p.kids.length){const key=canon(C);if(seen.has(key)||out.has(key))return;seen.add(key);if(need(C,g))out.add(key);return;}
    for(let j=0;j<nb.length;j++)if(!(used>>j&1)){if(k&&p.kids[k]===p.kids[k-1]&&j<used._l)continue;rec(k+1,used|1<<j,[...C,[...nb[j],p.kids[k]]]);}};
   rec(0,0,[...B,[...h,p.n0]]);}}
}
module.exports={canon,fromKey,solids,hooks,need,attach,pieces,syms};
if(require.main===module){
 const e=+process.argv[2],gmax=+process.argv[3];const dir='abs';if(!fs.existsSync(dir))fs.mkdirSync(dir);const f=(g,e)=>`${dir}/S_${g}_${e}.json`;
 const load=(g,e)=>{if(3*g+e<1)return[];if(g===1){let ks=new Set([L.canon([[0,0,0]])]);for(let m=2;m<=3+e;m++)ks=L.grow(ks);return[...ks].map(k=>canon(L.fromKey(k).map(v=>[...v,0])));}
  if(!fs.existsSync(f(g,e)))throw 'missing '+f(g,e);return JSON.parse(fs.readFileSync(f(g,e)));};
 const t0=Date.now();
 for(let g=2;g<=gmax;g++){if(fs.existsSync(f(g,e)))continue;
  const jobs=[];for(let s=0;e-s>=(g===2?-2:g===3?0:1)&&s<=12;s++)for(const k of load(g-1,e-s))jobs.push([k,3+s]);
  const pf=f(g,e)+'.part';const st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,out:[]};const out=new Set(st.out);let i=st.i;
  for(;i<jobs.length&&Date.now()-t0<75000;i++)attach(fromKey(jobs[i][0]),jobs[i][1],g,out);
  if(i<jobs.length){fs.writeFileSync(pf,JSON.stringify({i,out:[...out]}));console.log(`S(${g},${e}) partial ${i}/${jobs.length} ${out.size}`);process.exit(0);}
  fs.writeFileSync(f(g,e),JSON.stringify([...out]));if(fs.existsSync(pf))fs.unlinkSync(pf);
  console.log(`S(${g},${e}): ${3*g+e} cubes needing ${g}: ${out.size} abstract shapes, jobs ${jobs.length}, t=${(Date.now()-t0)/1000}`);}
}
