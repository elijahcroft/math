// non-perturbative hill climb: minimise R = sum d_v x_v / sum d_v^2/(out+in) x_v ; r=0 means leading term as r->0
const {g}=require('./fpp.js');
function X(W,n,r){const N=1<<n,o=new Float64Array(N*n),inn=new Float64Array(N*n); // o[S,y]=w(S,y); inn[S,y]=w(y... ) weight from outside S into y
 const col=new Float64Array(n);for(let y=0;y<n;y++)for(let x=0;x<n;x++)if(x!=y)col[y]+=W[x*n+y];
 for(let S=1;S<N;S++){const l=31-Math.clz32(S&-S),p=S&(S-1);for(let y=0;y<n;y++)o[S*n+y]=o[p*n+y]+(l!=y?W[l*n+y]:0);}
 if(r==0){const F=new Float64Array(N);F[N-1]=1;for(let S=N-2;S>0;S--){let L=0,a=0;for(let y=0;y<n;y++)if(S>>y&1)L+=col[y]-o[S*n+y];else if(o[S*n+y])a+=o[S*n+y]*F[S|1<<y];F[S]=a/L;}
  return {x:Array.from({length:n},(_,v)=>F[1<<v]),col};}
 const m=N-2,A=new Float64Array(m*(m+1)),w=m+1;
 for(let S=1;S<N-1;S++){const i=S-1;let t=0;for(let y=0;y<n;y++)if(S>>y&1){const c=col[y]-o[S*n+y];t+=c;const S2=S^1<<y;if(S2)A[i*w+S2-1]-=c;}else{const c=r*o[S*n+y];t+=c;const S2=S|1<<y;if(S2==N-1)A[i*w+m]+=c;else A[i*w+S2-1]-=c;}A[i*w+i]+=t;}
 // GTH-like elimination from the top without pivoting (M-matrix)
 for(let k=m-1;k>0;k--){const p=A[k*w+k];for(let i=0;i<k;i++){const f=A[i*w+k];if(!f)continue;const q=f/p;for(let j=0;j<k;j++)if(A[k*w+j])A[i*w+j]-=q*A[k*w+j];A[i*w+m]-=q*A[k*w+m];}}
 const x=new Float64Array(m);for(let k=0;k<m;k++){let a=A[k*w+m];for(let j=0;j<k;j++)a-=A[k*w+j]*x[j];x[k]=a/A[k*w+k];}
 return {x:Array.from({length:n},(_,v)=>x[(1<<v)-1]),col};}
function R(W,n,r){const {x,col}=X(W,n,r);let a=0,b=0;for(let v=0;v<n;v++){let o=0;for(let y=0;y<n;y++)if(y!=v)o+=W[v*n+y];const d=o-col[v];a+=d*x[v];b+=d*d/(o+col[v])*x[v];}return a/b;}
module.exports={X,R};
if(require.main===module){const n=+process.argv[2],r=process.argv[3],T=+process.argv[4],sym=process.argv[5]=='u';
 const mk=(L,K)=>{const W=new Float64Array(n*n);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!=j){if(sym){const a=Math.min(i,j),b=i+j-a;W[i*n+j]=K[a*n+b]?Math.exp(L[a*n+b]+L[i*n+i]):0;}else W[i*n+j]=K[i*n+j]?Math.exp(L[i*n+j]):0;}
  if(sym)for(let i=0;i<n;i++){let s=0;for(let j=0;j<n;j++)s+=W[i*n+j];for(let j=0;j<n;j++)W[i*n+j]/=s;}return W;};
 const rr=L=>r=='x'?1/(1+Math.exp(L[n*n])):+r;
 const ev=(L,K)=>{const v=R(mk(L,K),n,rr(L));return isFinite(v)?v:1e9;};
 const t0=Date.now();let best=1e9,bL,bK,runs=0;
 while(Date.now()-t0<T*1000){let L=Array.from({length:n*n+1},()=>g()*2),K=Array.from({length:n*n},()=>Math.random()<.7);let cur=ev(L,K),st=1;if(cur>1e8)continue;runs++;
  for(let it=0;it<1500;it++){const L2=L.slice(),K2=K.slice();for(let i=0;i<=n*n;i++){if(Math.random()<.3)L2[i]=Math.max(-9,Math.min(9,L2[i]+st*g()));if(i<n*n&&Math.random()<.02)K2[i]=!K2[i];}
   const c=ev(L2,K2);if(c<cur){cur=c;L=L2;K=K2;st=Math.min(2,st*1.2);}else st=Math.max(.02,st*.98);}
  if(cur<best){best=cur;bL=L;bK=K;}}
 const W=mk(bL,bK),rv=rr(bL);console.log('n',n,'r',rv,sym?'undirected':'directed','runs',runs,'best R',best);
 const mx=Math.max(...W);const x=X(W,n,rv);for(let i=0;i<n;i++){let o=0;for(let j=0;j<n;j++)o+=W[i*n+j];console.log(Array.from(W.slice(i*n,i*n+n),y=>(y/mx).toExponential(2)).join(' '),'  d/s',((o-x.col[i])/(o+x.col[i])).toFixed(4),'x',x.x[i].toExponential(3));}}
