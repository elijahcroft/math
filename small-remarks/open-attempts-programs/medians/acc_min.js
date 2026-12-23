// hill-climb to make the number of Hamiltonian paths of the union small, then test accessibility
const {build,ham,closure}=require('./acc_lib.js');
const n=+process.argv[2],secs=+process.argv[3];let seed=+process.argv[4];const goal=process.argv[5]||'min';
const rnd=m=>{seed=(Math.imul(seed,1103515245)+12345)&0x7fffffff;return Math.floor((seed>>>8)/8388608*m)%m};
const sh=()=>{const a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
const disj=X=>{const s=new Set();for(const x of X)for(let i=0;i+1<n;i++){const a=Math.min(x[i],x[i+1])*n+Math.max(x[i],x[i+1]);if(s.has(a))return false;s.add(a)}return true};
const mut=x=>{const y=x.slice();const i=rnd(n),j=rnd(n);if(rnd(2)){[y[i],y[j]]=[y[j],y[i]]}else{const a=Math.min(i,j),b=Math.max(i,j);const s=y.slice(a,b+1).reverse();y.splice(a,b-a+1,...s)}return y};
const t0=Date.now();let runs=0,bad=0,notRot=0,best=1e9,bx=null,tests=0;
while(Date.now()-t0<secs*1000){let X;do{X=[sh(),sh(),sh()]}while(!disj(X));let s=ham(n,build(n,X).nb,-1).length;runs++;let stale=0;
  while(stale<250&&Date.now()-t0<secs*1000){const Y=X.slice();const k=rnd(3);Y[k]=mut(Y[k]);if(!disj(Y))continue;const t=ham(n,build(n,Y).nb,-1,s*1.02).length;
    if(t<=s*(1+0.02*(rnd(4)==0))){if(t<s)stale=0;X=Y;s=t;if(rnd(6)==0){const r=closure(n,X);tests++;if(r.rotOnly<r.M)notRot++;if(r.bad.length){bad++;console.log('COUNTEREXAMPLE',JSON.stringify(X),r.M,r.bad.length)}}}else stale++;if(bad>3)break}
  const r=closure(n,X);tests++;if(r.rotOnly<r.M){notRot++;console.log('rotation rule not enough',JSON.stringify(X),r.M,r.rotOnly,r.bad.length)}if(r.bad.length)bad++;if(s<best){best=s;bx=X}if(bad>3)break}
console.log({n,runs,tests,bad,notRot,minM:best,X:JSON.stringify(bx)});
