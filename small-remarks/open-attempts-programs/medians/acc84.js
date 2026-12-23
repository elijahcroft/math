// n=8,k=4: all decompositions of K8 into 4 Hamiltonian paths, up to relabelling; closure test
const {closure}=require('./acc_lib.js');const n=8;const id=Array.from({length:n},()=>Array(n).fill(-1));let L=0;const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=L++;E.push([i,j])}
const P=new Map();(function rec(a,vis){if(a.length===n){if(a[0]<a[n-1]){let m=0;for(let i=0;i+1<n;i++)m|=1<<id[a[i]][a[i+1]];P.set(m,a.slice())}return}for(let v=0;v<n;v++)if(!(vis>>v&1)){a.push(v);rec(a,vis|1<<v);a.pop()}})([],0);
const ALL=(1<<28)-1;let I;for(const [m,a] of P)if(a.every((v,i)=>v===i))I=m;const D=[...P.keys()].filter(m=>!(m&I)).sort((a,b)=>a-b);
const seen=new Map();let raw=0;const mk=(a,inv)=>{let m=0;for(let i=0;i+1<n;i++)m|=1<<id[inv[a[i]]][inv[a[i+1]]];return m};
for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++){if(D[i]&D[j])continue;const w=ALL^I^D[i]^D[j];if(w<=D[j]||!P.has(w))continue;raw++;
  const T=[I,D[i],D[j],w].map(m=>P.get(m));let best=null;
  for(let u=0;u<4;u++)for(let r=0;r<2;r++){const inv=Array(n);for(let t=0;t<n;t++)inv[T[u][r?n-1-t:t]]=t;const k=T.filter((_,q)=>q!==u).map(a=>mk(a,inv)).sort((a,b)=>a-b).join();if(best===null||k<best)best=k}
  if(!seen.has(best))seen.set(best,T)}
let bad=0,nr=0,M=0;for(const T of seen.values()){const r=closure(n,T);M=r.M;if(r.rotOnly<r.M)nr++;if(r.bad.length){bad++;console.log('COUNTEREXAMPLE',JSON.stringify(T))}}
console.log({raw,classes:seen.size,M,bad,notRot:nr});
