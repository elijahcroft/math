// closure test for conjecture 1 (Jamshidpey-Jamshidpey-Sankoff 2014). usage: node acc.js n k mode seconds seed
const [n,k,mode,secs,seed0]=[+process.argv[2],+process.argv[3],process.argv[4],+process.argv[5],+(process.argv[6]||1)];
const E=[];const id=Array.from({length:n},()=>Array(n).fill(-1));
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=E.length;E.push([i,j])}
if(E.length>31) throw 'use bigger version';
function hampaths(G){ // all Hamiltonian paths (as edge masks) inside mask G
  const out=[];const nb=Array.from({length:n},(_,i)=>{const r=[];for(let j=0;j<n;j++)if(j!==i&&(G>>>id[i][j]&1))r.push(j);return r});
  const full=(1<<n)-1;
  const rec=(v,vis,m,st)=>{if(vis===full){if(v>st)out.push(m>>>0);return}
    for(const w of nb[v])if(!(vis>>w&1))rec(w,vis|1<<w,(m|1<<id[v][w])>>>0,st)};
  for(let s=0;s<n;s++)rec(s,1<<s,0,s);return out}
function closure(X,M){ // returns unresolved list
  const acc=X.slice();let U=M.filter(c=>!X.includes(c));
  for(let t=1;t<acc.length&&U.length;t++){const a=acc[t];
    for(let u=0;u<t&&U.length;u++){const b=acc[u],lo=a&b,no=~(a|b);let w=0;
      for(let q=0;q<U.length;q++){const c=U[q];if((c&no)===0&&(lo&~c)===0)acc.push(c);else U[w++]=c}
      U.length=w}}
  return U}
let seed=seed0;const rnd=m=>{seed=(Math.imul(seed,1103515245)+12345)&0x7fffffff;return Math.floor((seed>>>8)/8388608*m)%m};
let idm=0;for(let i=0;i+1<n;i++)idm|=1<<id[i][i+1];
const ALL=((2**E.length)-1)>>>0;const t0=Date.now();let cnt=0,bad=0,minM=1e9,maxM=0,ex=null;
function test(X){const G=X.reduce((a,b)=>a|b,0);const M=hampaths(G);cnt++;minM=Math.min(minM,M.length);maxM=Math.max(maxM,M.length);
  const U=closure(X.slice(),M);if(U.length){bad++;if(!ex||M.length<ex.M){ex={M:M.length,U:U.length,X:X.map(show),c:U.slice(0,3).map(show)};console.log(JSON.stringify(ex))}}}
function show(m){const d=Array.from({length:n},()=>[]);E.forEach(([i,j],e)=>{if(m>>>e&1){d[i].push(j);d[j].push(i)}});
  let v=d.findIndex(x=>x.length===1),p=-1;const r=[v];while(r.length<n){const w=d[v].find(x=>x!==p);p=v;v=w;r.push(v)}return r.map(x=>x+1).join('-')}
if(mode==='all'){ // identity fixed, increasing masks for the others
  const rec=(X,G,start)=>{if((Date.now()-t0)/1000>secs){return false}
    if(X.length===k){test(X);return true}
    for(const y of hampaths(ALL&~G)){if(y>start&&!rec(X.concat([y]),G|y,y))return false}return true};
  console.log('complete:',rec([idm],idm,0))}
else while((Date.now()-t0)/1000<secs){ // random
  const X=[idm];let G=idm;while(X.length<k){const L=hampaths(ALL&~G);if(!L.length)break;const y=L[rnd(L.length)];X.push(y);G|=y}
  if(X.length===k)test(X)}
console.log({n,k,mode,cnt,bad,minM,maxM});
