// Independent exact check by inclusion-exclusion over target sets S:  C(u,w)=sum_{S nonempty} (-1)^{|S|+1} h_S(u,w),
// h_S(u,w)=E min(T_S(u),T_S(w)), solved exactly with BigInt fractions.
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a};
const F=(a,b=1n)=>{if(b<0n){a=-a;b=-b}const d=g(a,b)||1n;return [a/d,b/d]};
const add=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),sub=(x,y)=>F(x[0]*y[1]-y[0]*x[1],x[1]*y[1]),mul=(x,y)=>F(x[0]*y[0],x[1]*y[1]),div=(x,y)=>F(x[0]*y[1],x[1]*y[0]);
function cover(W){const n=W.length,deg=W.map(r=>r.reduce((p,q)=>p+q));const C=[...Array(n)].map(()=>Array(n).fill(F(0n)));
 for(let S=1;S<1<<n;S++){const V=[];for(let i=0;i<n;i++)if(!(S>>i&1))V.push(i);const sg=(S.toString(2).split('1').length-1)%2?1n:-1n;const L=[];for(const i of V)for(const j of V)L.push([i,j]);if(!L.length)continue;
  const M=L.map(([i,j])=>L.map(([x,y])=>sub(F(i===x&&j===y?1n:0n),F(BigInt(W[i][x]*W[j][y]),BigInt(deg[i]*deg[j])))).concat([F(1n)]));const N=L.length;
  for(let c=0;c<N;c++){let p=c;while(M[p][c][0]===0n)p++;[M[c],M[p]]=[M[p],M[c]];for(let r=c+1;r<N;r++)if(M[r][c][0]!==0n){const f=div(M[r][c],M[c][c]);for(let j=c;j<=N;j++)if(M[c][j][0]!==0n)M[r][j]=sub(M[r][j],mul(f,M[c][j]))}}
  const x=Array(N);for(let r=N-1;r>=0;r--){let s=M[r][N];for(let j=r+1;j<N;j++)s=sub(s,mul(M[r][j],x[j]));x[r]=div(s,M[r][r])}
  L.forEach(([i,j],q)=>{C[i][j]=add(C[i][j],mul(F(sg),x[q]))})}
 return C}
const h=5,W=[...Array(5)].map(()=>Array(5).fill(0));for(let i=0;i<5;i++){W[i][(i+1)%5]=W[(i+1)%5][i]=i===0?h:1}
const C=cover(W);const f=x=>Number(x[0]*10n**18n/x[1])/1e18;
console.log("C(0,1)=",C[0][1].join('/'),f(C[0][1]));console.log("C(i,i)=",C.map((r,i)=>r[i].join('/')+" = "+f(r[i])));
console.log("difference",sub(C[0][1],C[0][0]).join('/'));
