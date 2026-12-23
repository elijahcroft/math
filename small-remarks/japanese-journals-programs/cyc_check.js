// separate method: V = (1/n) sum_{k>=1} 1/(4-lambda_k) = P1/(n*P0) with prod_k (x+4-lambda_k) = det(xI+4I-N): coefficients mod many primes, then CRT, BigInt
function egcd(a,m){let [r0,r1,s0,s1]=[a,m,1n,0n];while(r1){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[s0,s1]=[s1,s0-q*s1];}return((s0%m)+m)%m;}
const inv=(a,p)=>egcd(((a%p)+p)%p,p);
function powm(b,e,p){let r=1n;b%=p;while(e){if(e&1n)r=r*b%p;b=b*b%p;e>>=1n;}return r;}
function isP(p){if(p%2n==0n)return false;for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){let d=p-1n,s=0;while(d%2n==0n){d/=2n;s++;}let x=powm(a,d,p);if(x==1n||x==p-1n)continue;let ok=false;for(let i=1;i<s;i++){x=x*x%p;if(x==p-1n){ok=true;break;}}if(!ok)return false;}return true;}
function Vfrac(n,i,j){ // primes p = 1 mod n: roots of unity exist, so the sum is computed termwise mod p; rational reconstruction
 const N=BigInt(n);let M=1n,R=0n,p=(1n<<61n)/N*N+1n,last=null;
 while(true){p+=N;if(!isP(p))continue;let w;for(let g=2n;;g++){w=powm(g,(p-1n)/N,p);let ok=true;for(let d=1;d<n;d++)if(n%d==0&&powm(w,BigInt(d),p)==1n){ok=false;break;}if(ok)break;}
  const pw=[1n];for(let k=1;k<n;k++)pw.push(pw[k-1]*w%p);let S=0n;for(let k=1;k<n;k++){const a=k*i%n,b=k*j%n;S+=inv(4n-pw[a]-pw[(n-a)%n]-pw[b]-pw[(n-b)%n],p);}
  S=S%p*inv(N,p)%p;const t=((S-R)%p+p)%p*inv(M%p,p)%p;R+=M*t;M*=p;
  let lim=1n;lim<<=BigInt(Math.floor((M.toString(2).length-3)/2));let [r0,r1,s0,s1]=[M,R,0n,1n];while(r1>lim){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[s0,s1]=[s1,s0-q*s1];}if(s1<0n){s1=-s1;r1=-r1;}
  const f=r1+'/'+s1;if(f===last)return f;last=f;}}
function strength(n,j){for(let r=1;;r++){const c=new Map();for(let a=-r;a<=r;a++)for(let b=-r;b<=r;b++)if(Math.abs(a)+Math.abs(b)<=r){const x=(((a+b*j)%n)+n)%n;c.set(x,(c.get(x)||0)+1);}for(const v of c.values())if(v>1)return r-1;}}
for(const [n,a,b] of [[39,9,5],[42,16,12],[46,10,7],[47,18,7],[47,13,20],[61,11,23]])console.log(n,'Q1+Q'+a,'strength',strength(n,a),Vfrac(n,1,a),' Q1+Q'+b,'strength',strength(n,b),Vfrac(n,1,b));
