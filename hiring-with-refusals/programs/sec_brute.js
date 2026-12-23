// Independent check, straight from the definition: all n! orders, integer weights (BigInt), offers allowed to ANY applicant.
// q_i = a[i]/d. Value (times d^n) of the best policy, and of the best threshold rule. Success = best applicant accepts; factor p_1 kept.
function perms(n){if(n==0)return[[]];const o=[];for(const p of perms(n-1))for(let i=0;i<=p.length;i++)o.push([...p.slice(0,i),n,...p.slice(i)]);return o}
const P={};for(let n=2;n<=7;n++)P[n]=perms(n);
function best(a,d,n){d=BigInt(d);const pw=[1n];for(let i=1;i<=n;i++)pw.push(pw[i-1]*d);a=a.map(BigInt);
 function rec(ps,ws,t){ if(t==n)return 0n; // ps: orders consistent with what was seen
  const g=new Map();for(let k=0;k<ps.length;k++){const p=ps[k];let r=1;for(let j=0;j<t;j++)if(p[j]<p[t])r++;if(!g.has(r))g.set(r,[[],[]]);g.get(r)[0].push(p);g.get(r)[1].push(ws[k])}
  let s=0n;for(const [r,[qs,w]] of g){ // offer
    let suc=0n;const w1=[],w0=[];for(let k=0;k<qs.length;k++){const x=qs[k][t];if(x==1)suc+=w[k]*(d-a[0])*pw[n-t-1];w1.push(w[k]*a[x-1]);w0.push(w[k]*d)}
    const off=suc+rec(qs,w1,t+1),pas=rec(qs,w0,t+1);s+=off>pas?off:pas} return s}
 return rec(P[n],P[n].map(_=>1n),0)}
function thr(a,d,n){d=BigInt(d);a=a.map(BigInt);let b=-1n,arg=0;for(let r0=1;r0<=n;r0++){let s=0n;for(const p of P[n]){let w=1n,m=99;for(let t=0;t<n;t++){const cand=p[t]<m;if(cand)m=p[t];
   if(cand&&t+1>=r0){if(p[t]==1){s+=w*(d-a[0])*d**BigInt(n-t-1);break}w*=a[p[t]-1]}else w*=d}}
  if(s>b){b=s;arg=r0}}return [b,arg]}
let seed=+process.argv[2]||7;const R=k=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/2147483648*k)};
const t0=Date.now();let c=0,bad=0,nm=0,nmbad=0;const lim=(+process.argv[3]||40)*1000;
while(Date.now()-t0<lim){const n=3+R(4),d=[3,10,1000][R(3)];let q=[];for(let i=0;i<n;i++)q.push(1+R(d-1));
 const mono=R(4)>0; if(mono){const h=q[0];q=[h,...q.slice(1).sort((x,y)=>y-x)]}
 const isM=q.slice(1).every((x,i,z)=>i==0||z[i-1]>=x);const v=best(q,d,n),[u,r]=thr(q,d,n);
 if(isM){c++;if(v!==u){bad++;console.log('VIOLATION',n,d,q,v,u)}}else{nm++;if(v!==u)nmbad++}}
console.log('monotone cases',c,'violations',bad,'| non-monotone cases',nm,'where threshold rules are beaten',nmbad);
