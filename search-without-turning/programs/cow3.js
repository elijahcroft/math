// Lost cow with known distribution on 3 rays; extremal case F_i(x)=x/(x+c_i), c_i=b_i(1-p_i)/p_i of Conj. 6.10 (van Ee thesis 2017).
// DP over grid extents; extra cost (over E[D], halved) of a leg to x on ray i = x*(unfound mass after the leg).
function run(b,p,n,want){ const N=n+1,G=[0,1,2].map(i=>{const c=b[i]*(1-p[i])/p[i];return Array.from({length:N},(_,j)=>{const x=b[i]*j/n;return j===n?0:p[i]-x/(x+c);});});
  const X=[0,1,2].map(i=>Array.from({length:N},(_,j)=>b[i]*j/n)); const V=new Float64Array(N*N*N).fill(0),A=want?new Int32Array(N*N*N):null;
  for(let a=n;a>=0;a--)for(let d=n;d>=0;d--)for(let e=n;e>=0;e--){ const full=(a===n)+(d===n)+(e===n); const id=(a*N+d)*N+e; if(full>=3||(full===2)){V[id]=0;continue;}
    let m=1e18,arg=-1; const g0=G[0][a],g1=G[1][d],g2=G[2][e];
    for(let x=a+1;x<=n;x++){const v=X[0][x]*(G[0][x]+g1+g2)+V[(x*N+d)*N+e]; if(v<m){m=v;arg=x;}}
    for(let x=d+1;x<=n;x++){const v=X[1][x]*(g0+G[1][x]+g2)+V[(a*N+x)*N+e]; if(v<m){m=v;arg=N+x;}}
    for(let x=e+1;x<=n;x++){const v=X[2][x]*(g0+g1+G[2][x])+V[(a*N+d)*N+x]; if(v<m){m=v;arg=2*N+x;}}
    V[id]=m; if(A)A[id]=arg; }
  const o=[0,1,2].sort((i,j)=>p[j]/b[j]-p[i]/b[i]); const ex=b[o[0]]*(1-p[o[0]])+b[o[1]]*p[o[2]];
  const path=[]; if(A){let s=[0,0,0];while(s.filter(z=>z===n).length<2){const q=A[(s[0]*N+s[1])*N+s[2]],i=Math.floor(q/N);s[i]=q%N;path.push([i+1,+(b[i]*s[i]/n).toFixed(4)]);}}
  return {V:V[0],ex,path}; }
module.exports={run};
if(require.main===module){ let seed=1;const rnd=()=>{seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};
  let worst=[0]; for(let t=0;t<400;t++){ const b=[0,1,2].map(()=>Math.exp((rnd()-.5)*4)),q=[0,1,2].map(()=>Math.exp((rnd()-.5)*4)),s=q[0]+q[1]+q[2],p=q.map(x=>x/s); const r=run(b,p,16); const rel=(r.V-r.ex)/r.ex; if(rel<worst[0]) {worst=[rel,b,p];} }
  console.log("most negative relative gain",worst); if(worst[0]<-1e-9) console.log(run(worst[1],worst[2],60,true)); }
