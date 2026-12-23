// second program: embedded jump chain of equation (3.1) in arXiv:2102.07644, BigInt fractions, unknown w[i,j]
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const fr=(n,d=1n)=>{if(d<0n){n=-n;d=-d}const h=g(n,d)||1n;return [n/h,d/h]};
const add=(x,y)=>fr(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>fr(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],inv=x=>fr(x[1],x[0]),sub=(x,y)=>add(x,neg(y)),one=fr(1n);
function diff(m,p,lam,mu,q){
  const id={},L=[];for(let j=1;j<=m+1;j++)for(let i=1;i<=j;i++){id[i+','+j]=L.length;L.push([i,j])}
  const n=L.length,tot=inv(add(lam,mu)),A=L.map(([i,j],k)=>{const r=Array(n+1).fill(fr(0n));r[k]=one;r[n]=tot;
    const put=(a,b,c)=>{const s=id[a+','+b];r[s]=sub(r[s],mul(tot,c))};
    if(j<m)put(i,j+1,lam);else if(j===m){put(i,j+1,mul(lam,p));put(i,j,mul(lam,sub(one,p)))}else put(i,j,lam);
    const f=mul(mu,sub(one,q)),s=mul(mu,q);
    if(i===1)put(j,j,f);else{put(i-1,j-1,s);put(i-1,j,f)}return r});
  for(let c=n-1;c>=0;c--){let t=c;while(A[t][c][0]===0n)t--;[A[c],A[t]]=[A[t],A[c]];const iv=inv(A[c][c]);
    for(let r=0;r<n;r++)if(r!==c&&A[r][c][0]!==0n){const f=mul(A[r][c],iv);for(let k=0;k<=n;k++)if(A[c][k][0]!==0n)A[r][k]=sub(A[r][k],mul(f,A[c][k]))}}
  const w=(i,j)=>{const k=id[i+','+j];return mul(A[k][n],inv(A[k][k]))};return [w(m+1,m+1),sub(w(m+1,m+1),w(m,m))]}
const num=x=>Number(x[0]*10n**15n/x[1])/1e15;
const P=[fr(1n,1000n),fr(1n,50n)].map(p=>diff(3,p,fr(1n,10n),one,fr(99n,100n)));
console.log('R0 at x=3.001 and 3.02:',P.map(x=>num(x[0])),'payoff at position 3:',P.map(x=>num(x[1])));
const d=sub(P[1][1],P[0][1]);console.log('payoff rises by',d[0]>0n,num(d));console.log(P.map(x=>x[1].join('/')));
