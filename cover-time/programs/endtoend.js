// End-to-end sanity test on mid-size graphs (Monte Carlo + floating point linear algebra).
// kappa = number of killed walkers (killing rate 1/t) needed so that from EVERY start they cover with prob >= 0.9.
// Prints the ratios the proof bounds by absolute constants.
let seed=+process.argv[2]||1; function rnd(){seed=(seed*1103515245+12345)%2147483648;let a=seed;a^=a<<13;a^=a>>>17;a^=a<<5;return ((a>>>0)%1e9)/1e9*0.999999999+Math.random()*0;}
const R=()=>Math.random(); const gauss=()=>Math.sqrt(-2*Math.log(1-R()))*Math.cos(2*Math.PI*R());
function G(n){return {n,W:Array.from({length:n},()=>new Float64Array(n))}}
const e=(g,a,b,w=1)=>{g.W[a][b]=w;g.W[b][a]=w};
const clique=(g,o,s)=>{for(let i=0;i<s;i++)for(let j=0;j<i;j++)e(g,o+i,o+j)};
const fam={
 path(){let g=G(40);for(let i=1;i<40;i++)e(g,i-1,i);return g},
 dumbbell(){let g=G(60);clique(g,0,30);clique(g,30,30);e(g,0,30);return g},
 starCliques(){let m=8,s=8,g=G(1+m*s);for(let i=0;i<m;i++){clique(g,1+i*s,s);e(g,0,1+i*s)}return g},
 nested(){ // two-level: 4 centres each with 5 cliques of size 4, second-level edges light
  let g=G(1+4+4*5*4),id=5;for(let j=0;j<4;j++){e(g,0,1+j,1);for(let i=0;i<5;i++){clique(g,id,4);e(g,1+j,id,0.25);id+=4}}return g},
 lollipop(){let g=G(60);clique(g,0,30);for(let i=30;i<60;i++)e(g,i-1,i);return g},
 tree(){let g=G(63);for(let i=1;i<63;i++)e(g,i,(i-1)>>1,Math.pow(2,-Math.floor(Math.log2(i+1))));return g},
 trapHub(){ // small clique hub, each hub vertex can fall into one shared big trap
  let g=G(60);clique(g,0,20);clique(g,20,40);for(let i=0;i<20;i++)e(g,i,20+i,0.02);return g},
 complete(){let g=G(50);clique(g,0,50);return g},
};
function inv(A){const n=A.length,M=A.map((r,i)=>{const q=new Float64Array(2*n);q.set(r);q[n+i]=1;return q});
 for(let i=0;i<n;i++){let p=i;for(let r=i;r<n;r++)if(Math.abs(M[r][i])>Math.abs(M[p][i]))p=r;[M[i],M[p]]=[M[p],M[i]];const v=1/M[i][i];for(let k=0;k<2*n;k++)M[i][k]*=v;
  for(let r=0;r<n;r++)if(r!==i){const f=M[r][i];if(f)for(let k=0;k<2*n;k++)M[r][k]-=f*M[i][k]}}return M.map(r=>r.slice(n))}
function chol(A){const n=A.length,L=Array.from({length:n},()=>new Float64Array(n));for(let i=0;i<n;i++)for(let j=0;j<=i;j++){let s=A[i][j];for(let k=0;k<j;k++)s-=L[i][k]*L[j][k];L[i][j]=i===j?Math.sqrt(Math.max(s,1e-13)):s/L[j][j]}return L}
function emax(L,N=1500){const n=L.length;let t=0;for(let r=0;r<N;r++){const z=Array.from({length:n},gauss);let m=-1e99;for(let i=0;i<n;i++){let s=0;for(let k=0;k<=i;k++)s+=L[i][k]*z[k];if(s>m)m=s}t+=m}return t/N}
for(const [name,f] of Object.entries(fam)){const g=f(),n=g.n,W=g.W,c=W.map(r=>r.reduce((a,b)=>a+b,0)),tot=c.reduce((a,b)=>a+b,0),pi=c.map(x=>x/tot);
 const cum=W.map((r,i)=>{let s=0;const nb=[],q=[];r.forEach((w,j)=>{if(w){s+=w/c[i];nb.push(j);q.push(s)}});q[q.length-1]=1;return[nb,q]});
 const step=x=>{const u=R(),q=cum[x][1];let i=0;while(q[i]<=u&&i<q.length-1)i++;return cum[x][0][i]};
 // fundamental density G = (L+Pi)^{-1}-Pi
 const Lp=W.map((r,i)=>Array.from(r,(w,j)=>(i===j?1:0)-w/c[i]+pi[j])),Zi=inv(Lp);const Gd=Zi.map((r,i)=>Array.from(r,(v,j)=>(v-pi[j])/pi[j]));
 let cm=0;for(let x=0;x<n;x+=Math.max(1,n>>3)){let s=0;const N=60;for(let r=0;r<N;r++){const v=new Uint8Array(n);let k=1,y=x,T=0;v[x]=1;while(k<n){y=step(y);T++;if(!v[y]){v[y]=1;k++}}s+=T}cm=Math.max(cm,s/N)}
 const phi=emax(chol(Gd.map((r,i)=>r.map((v,j)=>(v+Gd[j][i])/2))));
 for(const t of [3,30,300]){const lam=1/t;const A=W.map((r,i)=>Array.from(r,(w,j)=>(i===j?1+lam:0)-w/c[i]));const g0=inv(A).map(r=>Array.from(r,(v,j)=>v/pi[j]));
  let kap=0;for(let x=0;x<n;x++){const cs=[];for(let r=0;r<20;r++){const v=new Uint8Array(n);let k=0,m=0;while(k<n&&m<2e4){m++;let y=x;if(!v[y]){v[y]=1;k++}while(k<n&&R()>=lam/(1+lam)){y=step(y);if(!v[y]){v[y]=1;k++}}}cs.push(m)}cs.sort((a,b)=>a-b);kap=Math.max(kap,cs[17])}
  const kt=kap*t,rt=Math.sqrt(kt);const sig=Gd.map((r,i)=>r[i]),tau=g0.map((r,i)=>r[i]*pi[i]/t);let C2=0;for(let y=0;y<n;y++){let s=0;for(let z=0;z<n;z++)if(sig[z]>=sig[y]-1e-12)s+=tau[z];C2=Math.max(C2,sig[y]*Math.max(0,Math.log(s))/kt)}
  const U=g0.map(r=>r.map((v,j)=>v*pi[j]*lam));const UG=U.map(r=>Gd.map((_,j)=>{let s=0;for(let k=0;k<n;k++)s+=r[k]*Gd[k][j];return s}));const Zc=UG.map(r=>U.map((_,j)=>{let s=0;for(let k=0;k<n;k++)s+=r[k]*U[j][k];return s}));
  const eta=emax(chol(g0)),ze=emax(chol(Zc.map((r,i)=>r.map((v,j)=>(v+Zc[j][i])/2))));
  console.log(name.padEnd(12),'n',n,'t',t,'kappa',kap,'| maxvar/kt',(Math.max(...sig)/kt).toFixed(3),'C2min',C2.toFixed(3),'Emax eta',(eta/rt).toFixed(3),'zeta',(ze/rt).toFixed(3),'phi',(phi/rt).toFixed(3),'(zeta+1.414eta)',((ze+Math.SQRT2*eta)/rt).toFixed(3),'| C_max/kt',(cm/kt).toFixed(3))}}
