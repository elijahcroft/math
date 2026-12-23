// exhaustive k=3, n given: unordered triples of edge-disjoint Ham. path classes, one of them the identity, up to relabelling (keep only the
// lexicographically least of the 6 pictures: anchor each of the 3 paths, both directions). Resumable.
const fs=require('fs');const {closure}=require('./acc_lib.js');
const n=+process.argv[2],secs=+process.argv[3],file='acc8_'+n+'.json';
const id=Array.from({length:n},()=>Array(n).fill(-1));let L=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=L++;
const P=[];(function rec(a,vis){if(a.length===n){if(a[0]<a[n-1]){let m=0;for(let i=0;i+1<n;i++)m|=1<<id[a[i]][a[i+1]];P.push([m,a.slice()])}return}
 for(let v=0;v<n;v++)if(!(vis>>v&1)){a.push(v);rec(a,vis|1<<v);a.pop()}})([],0);
const I=P[0];const D=P.filter(p=>(p[0]&I[0])===0);
const mask=(a,inv)=>{let m=0;for(let i=0;i+1<n;i++)m|=1<<id[inv[a[i]]][inv[a[i+1]]];return m};
const key=(a,b)=>{const x=Math.min(a>>>0,b>>>0),y=Math.max(a>>>0,b>>>0);return x*2**L+y};
let st=fs.existsSync(file)?JSON.parse(fs.readFileSync(file)):{i:0,classes:0,triples:0,bad:0,notRot:0,minM:1e9,maxM:0,done:false};
const t0=Date.now();
for(;st.i<D.length&&Date.now()-t0<secs*1000;st.i++){const y=D[st.i];
 for(let j=st.i+1;j<D.length;j++){const z=D[j];if(z[0]&y[0])continue;st.triples++;const k0=key(y[0],z[0]);let ok=true;const T=[I[1],y[1],z[1]];
  for(let u=0;u<3&&ok;u++)for(let r=0;r<2;r++){const b=T[u],inv=Array(n);for(let t=0;t<n;t++)inv[b[r?n-1-t:t]]=t;
    if(key(mask(T[(u+1)%3],inv),mask(T[(u+2)%3],inv))<k0){ok=false;break}}
  if(!ok)continue;st.classes++;const r=closure(n,T);if(r.rotOnly<r.M)st.notRot++;if(r.bad.length){st.bad++;console.log('COUNTEREXAMPLE',JSON.stringify(T),r.bad.length)}
  st.minM=Math.min(st.minM,r.M);st.maxM=Math.max(st.maxM,r.M)}}
st.done=st.i>=D.length;fs.writeFileSync(file,JSON.stringify(st));console.log(n,'of',D.length,JSON.stringify(st));
