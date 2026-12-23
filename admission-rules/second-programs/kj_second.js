// Second program, written separately in JavaScript: plain value iteration on the uniformised chain (reward form),
// two-sided bounds: discounted by the contraction bound, average by the span (Odoni) bound on g and a policy check.
function run(name,lam,mu,P,m,r,R,alpha,X){
  const n=m.length-1, dims=m.map(k=>k+1), str=[]; let N=1; for(let i=n;i>=0;i--){str[i]=N;N*=dims[i];}
  const occ=(s,i)=>Math.floor(s/str[i])%dims[i];
  let L=0; for(let i=0;i<=n;i++) L+=lam[i]+m[i]*mu[i];
  const beta=L/(L+alpha);
  let V=new Float64Array(N), W=new Float64Array(N), err=Infinity, it=0;
  function step(V,W){ for(let s=0;s<N;s++){ let a=0;
      for(let i=0;i<=n;i++){ const x=occ(s,i);
        a+=lam[i]*(x<m[i]?Math.max(V[s],r[i]+V[s+str[i]]):V[s]);
        a+=(m[i]-x)*mu[i]*V[s];
        if(x>0){ const d=s-str[i];
          if(i===n) a+=x*mu[i]*V[d];
          else { const full=occ(s,n)>=m[n]; a+=x*mu[i]*(P[i]*V[d]+(1-P[i])*(full?V[d]:Math.max(V[d],R[i]+V[d+str[n]]))); } } }
      W[s]=a/(L+alpha); } }
  let lo=0,hi=0;
  for(it=1;it<=400000;it++){ step(V,W); lo=Infinity;hi=-Infinity; for(let s=0;s<N;s++){const d=W[s]-V[s]; if(d<lo)lo=d; if(d>hi)hi=d;}
    if(alpha>0){ err=beta/(1-beta)*Math.max(Math.abs(lo),Math.abs(hi)); [V,W]=[W,V]; if(err<1e-9)break; }
    else { const c=W[0]; for(let s=0;s<N;s++)W[s]-=c; err=(hi-lo)*L; [V,W]=[W,V]; if(err<1e-11)break; } }
  const at=x=>{let s=0;for(let i=0;i<=n;i++)s+=x[i]*str[i];return V[s];};
  const thr=i=>{const y=X.slice(); if(i<n)y[i]--; for(let t=0;t<m[n];t++){const d=at([...y,t])-at([...y,t+1]); if(d>(i<n?R[i]:r[n]))return t;} return m[n];};
  console.log(name,'iterations',it,'bound',err.toExponential(2),alpha===0?('g in ['+(lo*L).toFixed(9)+','+(hi*L).toFixed(9)+']'):'','thresholds T1..T'+(n+1)+' at',X.join(''),X.map((_,i)=>thr(i)).concat([thr(n)]).join(' '));
  if(n===3)for(let t=0;t<m[n];t++)console.log('  t='+t,'D(X-e2)=',(at([1,0,1,t])-at([1,0,1,t+1])).toFixed(9),'D(X-e3)=',(at([1,1,0,t])-at([1,1,0,t+1])).toFixed(9));
}
run('A',[1,1,1,1],[100,2,10,1],[.9,.9,0],[1,1,1,2],[1,1,1,1],[50,10,9],1,[1,1,1]);
run('B',[2,5,2,10],[100,2,100,5],[.9,.5,0],[1,1,1,1],[1,1,1,1],[50,10,9],0,[1,1,1]);
run('T6 R2=2',[1,1,1],[1,1,1],[0,0],[1,1,1],[1,1,1],[10,2],1,[1,1]);
run('T6 R2=9',[1,1,1],[1,1,1],[0,0],[1,1,1],[1,1,1],[10,9],1,[1,1]);
