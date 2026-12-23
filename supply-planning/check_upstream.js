// Own check: customers in stage 1 (x1) and stage 2 (x2), each moves on at rate 1; arrivals at rate lam are let in or refused at cost ce;
// cost rate c(x1+x2). Smallest discounted (rate beta) or average cost. Is V(x+2e1)-V(x+e1) >= V(x+e1+e2)-V(x+e2) ?
function run(lam,beta,c,ce,M,probe,name){
  const id=(a,b)=>a*(M+1)+b, N=(M+1)*(M+1); let V=new Float64Array(N), W=new Float64Array(N); const U=lam+M; let it=0, sp=1, g=0;
  while(sp>1e-13*(beta>0?1:0.02) && it<400000){ let lo=1e300,hi=-1e300;
    for(let a=0;a<=M;a++)for(let b=0;a+b<=M;b++){ const i=id(a,b), v=V[i]; let s=c(a+b);
      s+=lam*(a+b<M?Math.min(ce+v,V[id(a+1,b)]):ce+v); if(a)s+=a*V[id(a-1,b+1)]; if(b)s+=b*V[id(a,b-1)]; s+=(U-lam-a-b)*v;
      const w=s/(U+beta); W[i]=w; const d=w-v; if(d<lo)lo=d; if(d>hi)hi=d; }
    if(beta===0){ const r=W[0]; for(let i=0;i<N;i++)W[i]-=r; g=r*U; sp=hi-lo } else sp=Math.max(Math.abs(lo),Math.abs(hi));
    [V,W]=[W,V]; it++; }
  const D1=(a,b)=>V[id(a+1,b)]-V[id(a,b)], [a,b]=probe;
  console.log(name,'M',M,'iterations',it,'last change',sp.toExponential(1)); 
  console.log('  D1V('+(a+1)+','+b+') - ce =',(D1(a+1,b)-ce).toExponential(4),'  D1V('+a+','+(b+1)+') - ce =',(D1(a,b+1)-ce).toExponential(4),'  difference',(D1(a+1,b)-D1(a,b+1)).toExponential(4));
  let bad=0,badA=0,badB=0; for(let a=0;a+0<=M-3;a++)for(let b=0;a+b<=M-3;b++){ if(a+b>60)continue; const s=D1(a+1,b)-D1(a,b+1); if(s<-1e-8)bad++; if(D1(a+1,b)-D1(a,b)<-1e-8)badA++; if(D1(a,b+1)-D1(a,b)<-1e-8)badB++; }
  const thr=b=>{let a=0; while(a+b<M-1&&D1(a,b)<=ce)a++; return a}; console.log('  states with (4.19) violated:',bad,' convexity in x1:',badA,' D1V not increasing in x2:',badB,' thresholds in x1 for x2=0,1,2:',thr(0),thr(1),thr(2)); }
const p=x=>Math.max(x,0);
for(const M of [62,70]) run(24,0.2,n=>4*p(n-39)+p(n-47),6.1602,M,[45,0],'C1 discounted');
run(24,0,n=>2*p(n-39)+p(n-50),4.0402,66,[48,0],'C2 average');
