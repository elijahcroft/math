// Second, separately written program (JavaScript). No shared code with the Python solver.
// (1) three-class loss system by relative value iteration + brute force over all threshold candidates is not needed: we compare actions directly.
// (2) Lewis dual admission control, h(2,0)-h(1,0) for q=9/10 and q=1.
function iterate(n,succ,alpha,Lam,maxit,tol){ // succ(s,V) returns sum of rate*(value) + (Lam-total rate)*V[s]
  let V=new Float64Array(n),W=new Float64Array(n),lo,hi,it;
  for(it=1;it<=maxit;it++){ lo=Infinity;hi=-Infinity;
    for(let s=0;s<n;s++){ W[s]=succ(s,V)/(Lam+alpha); const d=W[s]-V[s]; if(d<lo)lo=d; if(d>hi)hi=d; }
    const c=alpha===0?W[0]:0; for(let s=0;s<n;s++)W[s]-=c; [V,W]=[W,V];
    if(alpha===0? (hi-lo)*Lam<tol : Math.max(Math.abs(lo),Math.abs(hi))*Lam/alpha<tol) break; }
  return {V,it,lo:lo*Lam,hi:hi*Lam}; }
function loss(m,lam,mu,r,alpha){
  const st=[],id={}; for(let a=0;a<=m;a++)for(let b=0;a+b<=m;b++)for(let c=0;a+b+c<=m;c++){id[[a,b,c]]=st.length;st.push([a,b,c]);}
  const Lam=lam[0]+lam[1]+lam[2]+m*Math.max(...mu);
  const mv=(x,c,d)=>{const y=x.slice();y[c]+=d;return id[y];};
  const R=iterate(st.length,(s,V)=>{const x=st[s],tot=x[0]+x[1]+x[2];let a=0,used=0;
    for(let c=0;c<3;c++){ a+=lam[c]*(tot<m?Math.max(V[s],V[mv(x,c,1)]):V[s]); used+=lam[c];
      if(x[c]){ a+=x[c]*mu[c]*(r[c]+V[mv(x,c,-1)]); used+=x[c]*mu[c]; } }
    return a+(Lam-used)*V[s];},alpha,Lam,3e6,1e-9);
  const g=x=>[0,1,2].map(c=>(R.V[mv(x,c,1)]-R.V[id[x]]).toFixed(6));
  console.log('loss alpha',alpha,'iterations',R.it,alpha===0?`g in [${R.lo.toFixed(7)}, ${R.hi.toFixed(7)}]`:'','gains at 000',g([0,0,0]).join(' '),'| at 001',g([0,0,1]).join(' '));
}
loss(3,[2,200,1],[50,20,.5],[1,5,5000],0);
loss(3,[2,200,1],[50,20,.5],[1,5,5000],0.01);
function dual(q){ const N=12,lam=5,beta=20,mu=[1,8],p=[.4,.6],R=20,M=15; const f=i=>i/1000+1000*Math.max(0,i-N);
  const id=(i,j)=>i===0?0:1+(i-1)*3+j, n=1+3*M, st=[[0,0]]; for(let i=1;i<=M;i++)for(let j=0;j<3;j++)st.push([i,j]); const Lam=lam+beta+1;
  const X=iterate(n,(s,V)=>{const [i,j]=st[s]; let a=-f(i)+lam*(i<M?Math.max(V[s],V[id(i+1,j)]):V[s]),u=lam;
    if(i>0){ if(j===0){ for(let c=0;c<2;c++){const go=R+V[id(i,c+1)],rej=V[id(i-1,0)]; a+=beta*p[c]*(q*Math.max(go,rej)+(1-q)*go);} u+=beta; } else {a+=mu[j-1]*V[id(i-1,0)];u+=mu[j-1];} }
    return a+(Lam-u)*V[s];},0,Lam,3e6,1e-9);
  console.log('dual q',q,'it',X.it,'g in',X.lo.toFixed(7),X.hi.toFixed(7),'h(2,0)-h(1,0)=',(X.V[id(2,0)]-X.V[id(1,0)]).toFixed(7)); }
dual(.9);dual(.95);dual(1);
// (3) m=1, Zayas-Caban & Lewis (6.4): closed form for one server, average reward
{const l=10; const gain=(acc)=>{let t=1,rew=0;/* renewal per idle period */ let L=0; for(const [r,d] of acc)L+=l; let len=1/L; for(const [r,d] of acc){len+=(l/L)/d; rew+=(l/L)*r;} return rew/len;};
 console.log('one server: only class 2',gain([[1,20]]),'both',gain([[2,1],[1,20]]),'only class 1',gain([[2,1]]));}
