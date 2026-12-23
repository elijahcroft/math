// ring with one doubled site, lumped: state = (number i of mutants among a,a') + 3*(bits of b_1..b_{L}), L=n-2.
// arrows: a->b1 weight w0 each, b_k->b_{k+1} weight w_k, b_L->a and ->a' weight w_L each.
const {g}=require('./fpp.js');
function solve(w,L,r){const N=3<<L,A=new Float64Array(N*(N+1)),W=N+1;const b=(s,k)=>(s/3|0)>>k&1;
 for(let s=1;s<N-1;s++){const i=s%3,B=s/3|0;const put=(t,c)=>{if(!c)return;A[s*W+s]+=c;if(t==N-1)A[s*W+N]+=c;else if(t)A[s*W+t]-=c;};
  const last=B>>(L-1)&1;if(last)put(s+1,r*w[L]*(2-i));else put(s-1,w[L]*i);
  for(let k=0;k<L;k++){const my=B>>k&1,t=s+(my?-3:3)*(1<<k);const m=k?w[k]*(B>>(k-1)&1):w[0]*i,q=k?w[k]*(1-(B>>(k-1)&1)):w[0]*(2-i);put(t,my?q:r*m);}}
 for(let k=N-2;k>1;k--){const p=A[k*W+k];for(let i=1;i<k;i++){const f=A[i*W+k];if(!f)continue;const q=f/p;for(let j=1;j<k;j++){const a=A[k*W+j];if(a)A[i*W+j]-=q*a;}A[i*W+N]-=q*A[k*W+N];}}
 const x=new Float64Array(N);x[N-1]=1;for(let k=1;k<N-1;k++){let a=A[k*W+N];for(let j=1;j<k;j++)a-=A[k*W+j]*x[j];x[k]=a/A[k*W+k];}
 const X=[x[1]];for(let k=0;k<L;k++)X.push(x[3<<k]);return X;}
function ratio(w,L,r){const X=solve(w,L,r);let s=2*(w[0]-w[L])*X[0],q=2*(w[0]-w[L])**2/(w[0]+w[L])*X[0];
 for(let k=0;k<L;k++){const o=k==L-1?2*w[L]:w[k+1],i=k?w[k]:2*w[0];s+=(o-i)*X[k+1];q+=(o-i)**2/(o+i)*X[k+1];}return s/q;}
module.exports={solve,ratio};
if(require.main===module){let w=[1,2.2705,2.1833,1.8145,1.5103,1.4135,.7528],L=6,r=.34;const arg=process.argv.slice(2).map(Number);
 for(const n of arg){while(L<n-2){w.splice(3,0,w[3]);L++;}
 let cur=ratio(w,L,r),st=.2;const t=Date.now();while(Date.now()-t<(n>10?50000:20000)){const w2=w.map((x,i)=>i?x*Math.exp(st*g()):1);const c=ratio(w2,L,r);if(c<cur){cur=c;w=w2;st=Math.min(1,st*1.3);}else st=Math.max(.01,st*.95);while(cur<-1e-3){r*=1.01;cur=ratio(w,L,r);}}
 console.log('n',n,'r',r.toFixed(4),'R',cur.toExponential(2),w.map(x=>x.toFixed(3)).join(' '));}}
