// separate check through the DUAL process: x_v = pi({v}), pi = stationary law of the set process with
// replacement y->x at rate w_xy and addition of x at rate (s-1) w_xy (y in A), s=1/r. Works modulo primes, compares with program 1's exact fraction.
const fs=require('fs');const [P,Q]=fs.readFileSync('nine_sum.txt','utf8').trim().split('/').map(BigInt);
const powm=(b,e,p)=>{let r=1n;b%=p;while(e){if(e&1n)r=r*b%p;b=b*b%p;e>>=1n;}return r;};
const w=[10,18,16,15,15,16,18,10].map(BigInt),n=9; // weights times 20
const arrows=[[0,2,w[0]],[1,2,w[0]]];for(let k=1;k<7;k++)arrows.push([k+1,k+2,w[k]]);arrows.push([8,0,w[7]],[8,1,w[7]]);
const s1=1n; // s-1 with s=2
for(const p of [2305843009213693951n,1000000000000000003n]){const N=(1<<n)-1; // unknown pi(A), A=1..N ; equations inflow=outflow, one replaced by total=1
 const M=Array.from({length:N},()=>new Array(N+1).fill(0n));
 for(let A=1;A<=N;A++)for(const [x,y,c] of arrows)if(A>>y&1){for(const [B,q] of [[(A&~(1<<y))|1<<x,c],[A|1<<x,c*s1]])if(B!=A){M[B-1][A-1]+=q;M[A-1][A-1]-=q;}}
 for(let j=0;j<=N;j++)M[0][j]=1n;
 for(let k=0;k<N;k++){let i=k;while((M[i][k]%p+p)%p==0n)i++;[M[i],M[k]]=[M[k],M[i]];const inv=powm((M[k][k]%p+p)%p,p-2n,p);const nz=[];for(let j=k;j<=N;j++){M[k][j]=(M[k][j]*inv%p+p)%p;if(M[k][j])nz.push(j);}
  for(let i=k+1;i<N;i++){const f=M[i][k]%p;if(f)for(const j of nz)M[i][j]=(M[i][j]-f*M[k][j])%p;}}
 const x=new Array(N);for(let k=N-1;k>=0;k--){let a=M[k][N];for(let j=k+1;j<N;j++)if(M[k][j])a-=M[k][j]*x[j];x[k]=(a%p+p)%p;}
 const T=new Array(n).fill(0n),o=new Array(n).fill(0n);for(const [a,b,c] of arrows){T[b]+=c;o[a]+=c;}
 let S=0n;for(let v=0;v<n;v++)S+=(o[v]-T[v])*x[(1<<v)-1];S=(S%p+p)%p*powm(20n,p-2n,p)%p;
 console.log('prime',p,'dual sum',S,'program 1',((P%p+p)%p)*powm(Q,p-2n,p)%p);}
