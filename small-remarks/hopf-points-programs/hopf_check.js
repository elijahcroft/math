// Independent check from the ORIGINAL model (3) and determinant (9): equilibrium by bisection in p, Hopf points by winding numbers of
// det(lambda) around a right half-plane rectangle, for delays tau in (0,tau_crit). No reduced variables, no |B/A| analysis.
function equil(P,mu,tau){ // positive equilibrium of (3)
  const g1=P.xi+mu,g2=P.al+P.xi+mu,g3=P.be+mu,M=Math.exp(-mu*tau);
  // R eq: al p = R(g1+(1-M)G m); p eq: K G M m R = g2 p  => al K G M m = g2 (g1+(1-M) G m)  => m
  const Gm=g1*g2/(P.al*P.K*M-g2*(1-M)); if(!(Gm>0))return null; const m=Gm/P.G;
  // remaining: M B/(kap+p) = m (g3+(1-M) G R), R = g2 p/(K G M m)
  const f=p=>M*P.B/(P.kap+p)-m*(g3+(1-M)*P.G*g2*p/(P.K*P.G*M*m)); if(f(0)<=0)return null;
  let a=0,b=1;while(f(b)>0)b*=2;for(let i=0;i<200;i++){const c=(a+b)/2;if(f(c)>0)a=c;else b=c}
  const p=(a+b)/2;return {g1,g2,g3,M,m,p,R:g2*p/(P.K*P.G*M*m)}}
const C=(a,b)=>[a,b],add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]],mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]],sc=(k,x)=>[k*x[0],k*x[1]];
function det(P,E,tau,l){const {g1,g2,g3,M,m,p,R}=E;const G=P.G,ex=Math.exp(-l[0]*tau),L=[ex*Math.cos(l[1]*tau),-ex*Math.sin(l[1]*tau)],LM=sc(M,L);
  const W=[1-LM[0],-LM[1]],H=P.B/((P.kap+p)*(P.kap+p));
  // scale column 1 by 1 and column 3 by m/R (i.e. use G R -> G R * m/R) to avoid overflow: det scaled by nonzero constant
  const a11=add([l[0]+g1,l[1]],sc(G*m,W)),a12=[-P.al,0],a13=sc(G*R,W),a21=sc(-P.K*G*m,LM),a22=[l[0]+g2,l[1]],a23=sc(-P.K*G*R,LM),a31=sc(G*m,W),a32=[M*H,0],a33=add([l[0]+g3,l[1]],sc(G*R,W));
  const d=add(sub(mul(a11,sub(mul(a22,a33),mul(a23,a32))),mul(a12,sub(mul(a21,a33),mul(a23,a31)))),mul(a13,sub(mul(a21,a32),mul(a22,a31))));return d}
function arg(d){return Math.atan2(d[1],d[0])}
function unstable(P,mu,tau){ // zeros with Re>0, |.|<Rm via winding on rectangle [0,S]x[-S,S] (upper half by symmetry), adaptive
  const E=equil(P,mu,tau);if(!E)return -1;
  const S=1.5*(E.g1+E.g2+E.g3+2*P.G*E.m+P.al+P.K*P.G*E.m)+ (P.S||200);
  const pts=[[0,0],[0,S],[S,S],[S,0]];let tot=0; // go up the imaginary axis then right, then down to the real axis
  function seg(a,b,da,db,dep){const c=[(a[0]+b[0])/2,(a[1]+b[1])/2],dc=det(P,E,tau,c);let t1=arg(mul(dc,[da[0],-da[1]])),t2=arg(mul(db,[dc[0],-dc[1]]));
    if(dep<9||((Math.abs(t1)>0.3||Math.abs(t2)>0.3)&&dep<45))return seg(a,c,da,dc,dep+1)+seg(c,b,dc,db,dep+1);return t1+t2}
  // imaginary axis on a logarithmic ladder
  let lad=[0];for(let k=-12;k<=0;k+=0.25)lad.push(S*Math.pow(10,k));
  let path=lad.map(w=>[0,w]);path.push([S,S],[S,0]);
  for(let i=0;i+1<path.length;i++){tot+=seg(path[i],path[i+1],det(P,E,tau,path[i]),det(P,E,tau,path[i+1]),i+2<lad.length?6:0)}
  return -2*tot/(2*Math.PI)} // both halves; orientation clockwise -> minus
function taucrit(P,mu){let a=0,b=1;while(equil(P,mu,b))b*=2;for(let i=0;i<100;i++){const c=(a+b)/2;if(equil(P,mu,c))a=c;else b=c}return a}
function hopf(P,mu,taus){const u=taus.map(t=>unstable(P,mu,t));const out=[];for(let i=0;i+1<taus.length;i++){const x=Math.round(u[i]),y=Math.round(u[i+1]);if(x!==y){let a=taus[i],b=taus[i+1];for(let k=0;k<45;k++){const c=(a+b)/2;if(Math.round(unstable(P,mu,c))===x)a=c;else b=c}out.push([+a.toPrecision(7),x+'->'+y])}}
  return {maxNonInteger:Math.max(...u.map(x=>Math.abs(x-Math.round(x)))),maxUnstable:Math.max(...u.map(Math.round)),out}}
const paper={al:0.9729,K:0.0650,B:0.45,kap:92.3346,G:0.9602,be:0.00233,xi:0.0233,S:5};
for(const mu of [7e-5,5e-5]){const tc=taucrit(paper,mu);const ts=[];for(let i=1;i<=150;i++)ts.push(tc*i/151*0.45+0.01);console.log('paper mu',mu,'tau_crit',tc.toFixed(2),JSON.stringify(hopf(paper,mu,ts)))}
const Q={al:0.04,K:150,B:0.015,kap:1e4,G:375,be:1e-5,xi:0.17,S:60};
for(const mu of [1e-4,1e-3]){const tc=taucrit(Q,mu);const ts=[];for(let k=-7;k<0;k+=0.05)ts.push(tc*Math.pow(10,k));for(let i=0;i<60;i++)ts.push(tc*(0.02+0.979*i/60));ts.sort((a,b)=>a-b);const r=hopf(Q,mu,ts);console.log('example mu',mu,'tau_crit',tc.toFixed(3),'delays sampled',ts.length,JSON.stringify(r))}
