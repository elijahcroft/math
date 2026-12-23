const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
const q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const k=g(n,d)||1n;return[n/k,d/k];};
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),num=a=>Number(a[0]*10n**12n/a[1])/1e12,cmp=(a,b)=>{const x=a[0]*b[1]-b[0]*a[1];return x>0n?1:x<0n?-1:0;};
function stat(n,c,w,nu){const K=w.length,M=(n+1)*K,id=(i,j)=>i*K+j,A=Array.from({length:M},()=>Array(M+1).fill(q(0)));
 const put=(from,to,r)=>{A[to][from]=add(A[to][from],r);A[from][from]=add(A[from][from],neg(r));};
 for(let i=0;i<=n;i++)for(let j=0;j<K;j++){if(i>0)put(id(i,j),id(i-1,j),q(Math.min(i,c)));for(let l=0;l<K;l++)put(id(i,j),id(Math.min(i+1,n),l),mul(nu[j],w[l]));}
 for(let k=0;k<=M;k++)A[M-1][k]=q(1);
 for(let i=0;i<M;i++){let p=i;while(A[p][i][0]===0n)p++;[A[i],A[p]]=[A[p],A[i]];const v=A[i][i];A[i]=A[i].map(x=>div(x,v));for(let r=0;r<M;r++)if(r!==i&&A[r][i][0]!==0n){const f=neg(A[r][i]);A[r]=A[r].map((x,k)=>add(x,mul(f,A[i][k])));}}
 let L=q(0),S=q(0);for(let i=0;i<=n;i++)for(let j=0;j<K;j++){const x=A[id(i,j)][M];L=add(L,mul(x,q(i)));S=add(S,mul(x,q(Math.min(i,c))));}return[S,L];}
// Conjecture I by brute force: for each toll in the set of all candidate tolls the group picks the best threshold; the collector picks the toll.
let sd=777;const ri=(a,b)=>{sd=(sd*1103515245+12345)%2147483648;return a+Math.floor(sd/2147483648*(b-a+1));};
let tot=0,eq=0,strict=0;
for(let t=0;t<60;t++){const c=ri(1,3),k=ri(1,2),wt=[],nu=[];let s=0;for(let i=0;i<k;i++){const x=ri(1,20);wt.push(x);s+=x;nu.push(q([1,2,5,30,200][ri(0,4)],[1,3,10,40][ri(0,3)]));}
 const w=wt.map(x=>q(x,s)),R=q(ri(7,26),4),ns=Number(c*Number(R[0])/Number(R[1])|0);const N=Math.min(ns,7);if(N<=c)continue;if(cmp(R,q(N+1,c))>=0)continue;
 const st=[null];for(let n=1;n<=N;n++)st.push(stat(n,c,w,nu));
 const Wj=n=>n<=c?q(1):q(n,c); // expected sojourn of the customer who makes the number n
 // selfish: revenue S_n (R-W_n)
 let bs=null,arg=[];for(let n=1;n<=N;n++){const v=mul(st[n][0],add(R,neg(Wj(n))));if(!bs||cmp(v,bs)>0){bs=v;arg=[n];}else if(cmp(v,bs)===0)arg.push(n);}
 // group: f(theta,n)=S_n(R-theta)-L_n. largest toll at which n is (weakly) best against all others
 let bo=null,ao=[];for(let n=1;n<=N;n++){let hi=R,lo=q(-1000000);for(let j=0;j<=N;j++)if(j!==n){const Sj=j?st[j][0]:q(0),Lj=j?st[j][1]:q(0);const dS=add(st[n][0],neg(Sj)),dL=add(st[n][1],neg(Lj));const bound=add(R,neg(div(dL,dS)));if(dS[0]>0n){if(cmp(bound,hi)<0)hi=bound;}else if(cmp(bound,lo)>0)lo=bound;}
  if(cmp(lo,hi)>0)continue;const v=mul(st[n][0],hi);if(!bo||cmp(v,bo)>0){bo=v;ao=[n];}else if(cmp(v,bo)===0)ao.push(n);}
 tot++;const mo=Math.max(...ao),ms=Math.min(...arg);if(mo>ms)console.log('VIOLATION',c,ao,arg);else if(mo<ms)strict++;else eq++;}
console.log('Simonovits I: games',tot,'group threshold = individual',eq,', smaller',strict);
