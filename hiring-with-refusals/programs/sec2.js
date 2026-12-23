// m-problem: q_1..q_m, then q_{m+1}=...=q_n=Q. states: subset of relative ranks 1..m that rejected
function solve(q,Q,n){ const m=q.length,S=1<<m;
  const qq=[...q.slice(1),Q]; // subpopulation
  const sh=(i,H)=>{const low=H&((1<<(i-1))-1);let h=low|((H>>(i-1))<<i);let f=1;if(h>>m&1){f=Q;h&=S-1}return [h,f]};
  const T=[];for(let i=1;i<=m;i++){T.push([...Array(S).keys()].map(H=>sh(i,H)))}
  // B_r(H), population n-1
  let B=new Array(n+1); B[n-1]=[...Array(S).keys()].map(H=>{let p=1;for(let i=0;i<m;i++)if(H>>i&1)p*=qq[i];return p});
  for(let r=n-2;r>=0;r--){B[r]=new Array(S);for(let H=0;H<S;H++){let s=0;for(let i=1;i<=Math.min(m,r+1);i++){const[h,f]=T[i-1][H];s+=f*B[r+1][h]} if(r+1>m)s+=(r+1-m)*B[r+1][H];B[r][H]=s/(r+1)}}
  let V=new Float64Array(S);const D=new Array(n+1);
  for(let r=n;r>=1;r--){const W=new Float64Array(S),Dr=new Float64Array(S);
    for(let H=0;H<S;H++){ if(r-1<m && H>>(r-1)) {continue;} const[h,f]=T[0][H]; const pas=f*V[h]; const off=r/n*B[r-1][H]+f*V[h|1];
      Dr[H]=off-pas; let s=Math.max(off,pas); for(let i=2;i<=Math.min(m,r);i++){const[a,b]=T[i-1][H];s+=b*V[a]} if(r>m)s+=(r-m)*V[H]; W[H]=s/r}
    V=W;D[r]=Dr}
  return [V[0],D,T]}
function check(q,Q,n,eps=1e-13){const [v,D,T]=solve(q,Q,n);const m=q.length;let r0=0;for(let r=1;r<=n;r++)if(D[r][0]>eps){r0=r;break}
  const bad=[];let cur=new Set([0]);
  for(let r=r0;r<=n&&r0;r++){ if(D[r][0]<-eps)bad.push([r,0,D[r][0]]); const nx=new Set();
    for(const H of cur){ if(D[r][H]<-eps)bad.push([r,H,D[r][H]]); nx.add(T[0][H][0]|1); for(let i=2;i<=Math.min(m,r);i++)nx.add(T[i-1][H][0]); if(r>m)nx.add(H)} cur=nx}
  return [v,r0,bad]}
module.exports={solve,check};
if(require.main===module){
 console.log('sanity nonmonotone',JSON.stringify(check([0.5,0.05],0.95,300)[2].slice(0,3)));
 let seed=+process.argv[2]||1;const R=()=>{seed=(seed*1103515245+12345)%2147483648;return seed/2147483648};
 const t0=Date.now();let c=0,nb=0,mn=1e9;
 while(Date.now()-t0<(+process.argv[3]||40)*1000){const m=1+Math.floor(R()*6),n=[30,60,120,300,800][Math.floor(R()*5)];
  const g=()=>{const u=R();return u<.4?R():u<.7?1-10**(-3*R()):10**(-3*R())};
  let q=[];for(let i=0;i<=m;i++)q.push(R()<.3&&i?q[i-1]:g());q.sort((a,b)=>b-a);const Q=q.pop();
  const [v,r0,bad]=check(q,Q,n);c++;if(bad.length){nb++;if(nb<8)console.log(n,q.map(x=>x.toFixed(4)),Q.toFixed(4),'r0',r0,JSON.stringify(bad.slice(0,3)))}}
 console.log('cases',c,'viol',nb)}
