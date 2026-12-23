const {build,ham,closure}=require('./acc_lib.js');
const n=+process.argv[2],secs=+process.argv[3];let seed=+process.argv[4];
const rnd=m=>{seed=(Math.imul(seed,1103515245)+12345)&0x7fffffff;return Math.floor((seed>>>8)/8388608*m)%m};
const sh=()=>{const a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
const disj=X=>{const s=new Set();for(const x of X)for(let i=0;i+1<n;i++){const a=Math.min(x[i],x[i+1])*n+Math.max(x[i],x[i+1]);if(s.has(a))return false;s.add(a)}return true};
const T=(1<<(n-1))-1;
const score=X=>{const {nb}=build(n,X);const m=[T,T<<(n-1),T<<(2*(n-1))];return ham(n,nb,m[0]|m[1]).length+ham(n,nb,m[0]|m[2]).length+ham(n,nb,m[1]|m[2]).length};
const mut=x=>{const y=x.slice();const i=rnd(n),j=rnd(n);if(rnd(2)){[y[i],y[j]]=[y[j],y[i]]}else{const a=Math.min(i,j),b=Math.max(i,j);const s=y.slice(a,b+1).reverse();y.splice(a,b-a+1,...s)}return y};
const t0=Date.now();let runs=0,bad=0,notRot=0,best=1e9,bestM=0;
while(Date.now()-t0<secs*1000){let X;do{X=[sh(),sh(),sh()]}while(!disj(X));let s=score(X);
  for(let it=0;it<1500;it++){const Y=X.slice();const k=rnd(3);Y[k]=mut(Y[k]);if(!disj(Y))continue;const t=score(Y);if(t<=s){X=Y;s=t}if(Date.now()-t0>secs*1000)break}
  const r=closure(n,X);runs++;if(r.rotOnly<r.M)notRot++;if(s<best){best=s;bestM=r.M}
  if(r.bad.length){bad++;console.log('COUNTEREXAMPLE',JSON.stringify(X),r.M,r.bad.length);if(bad>3)break}}
console.log({n,runs,bad,notRot,minPairSum:best,MofBest:bestM});
