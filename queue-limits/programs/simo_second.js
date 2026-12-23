// second program: continuous-time chain (number in system, phase of current gap), exact BigInt fractions;
// gain per unit time = R*served rate - mean number in system. No embedded chain, no marginal quantity.
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
const q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const k=g(n,d)||1n;return[n/k,d/k];};
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),num=a=>Number(a[0]*10n**12n/a[1])/1e12,cmp=(a,b)=>{const x=a[0]*b[1]-b[0]*a[1];return x>0n?1:x<0n?-1:0;};
function stat(n,c,w,nu){const K=w.length,M=(n+1)*K,id=(i,j)=>i*K+j,A=Array.from({length:M},()=>Array(M+1).fill(q(0)));
 const put=(from,to,r)=>{A[to][from]=add(A[to][from],r);A[from][from]=add(A[from][from],neg(r));};
 for(let i=0;i<=n;i++)for(let j=0;j<K;j++){if(i>0)put(id(i,j),id(i-1,j),q(Math.min(i,c)));for(let l=0;l<K;l++)put(id(i,j),id(Math.min(i+1,n),l),mul(nu[j],w[l]));}
 for(let k=0;k<=M;k++)A[M-1][k]=q(1);
 for(let i=0;i<M;i++){let p=i;while(A[p][i][0]===0n)p++;[A[i],A[p]]=[A[p],A[i]];const v=A[i][i];A[i]=A[i].map(x=>div(x,v));for(let r=0;r<M;r++)if(r!==i&&A[r][i][0]!==0n){const f=neg(A[r][i]);A[r]=A[r].map((x,k)=>add(x,mul(f,A[i][k])));}}
 let L=q(0),S=q(0);for(let i=0;i<=n;i++)for(let j=0;j<K;j++){const x=A[id(i,j)][M];L=add(L,mul(x,q(i)));S=add(S,mul(x,q(Math.min(i,c))));}return[S,L];}
function run(name,w,nus,R,N,c=1){for(const nu of nus){let best=null,b=[],fs=[];for(let n=1;n<=N;n++){const[S,L]=stat(n,c,w,nu);const f=add(mul(R,S),neg(L));fs.push(num(f));if(!best||cmp(f,best)>0){best=f;b=[n];}else if(cmp(f,best)===0)b.push(n);}
  console.log(name,'rates',nu.map(x=>x.join('/')).join(','),'servers',c,'best threshold',b.join(),'gain per time',fs.map(x=>x.toFixed(9)).join(' '));}}
run('A',[q(9,10),q(1,10)],[[q(100,25),q(1,25)],[q(100,4),q(1,4)]],q(31,10),5);
run('B',[q(99,100),q(1,100)],[[q(10),q(1,1000)],[q(625),q(1,16)]],q(32,5),8);
