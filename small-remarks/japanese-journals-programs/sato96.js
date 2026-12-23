// Sato 1996: z_t(i)=max{b v_{t-1}(i)-c, b z_{t-1}(i)}, z_t(0)=0=z_0(i); u as before. h_t(i) root of p(u(i-1)-z(i-1))+q w-(z(i)-z(i-1))
function run(P,T,I){const {q,r,c,b,w,f}=P,p=(1-q)*(1-r),K=w.length;let z=new Float64Array(I+1),out=[];
 for(let t=0;t<=T;t++){const v=new Float64Array(I+1);const e=new Float64Array(K);for(let i=1;i<=I;i++){let s=0;for(let k=0;k<K;k++){e[k]=Math.max(0,p*e[k]+q*w[k]-(z[i]-z[i-1]));s+=f[k]*e[k];}v[i]=z[i]+s;}
  const h=new Float64Array(I+1);h[0]=1;for(let i=1;i<=I;i++){let lo=0,hi=1;for(let s=0;s<48;s++){const x=(lo+hi)/2;let ee=0;for(let j=1;j<i;j++)ee=Math.max(0,p*ee+q*x-(z[j]-z[j-1]));if(p*ee+q*x-(z[i]-z[i-1])>=0)hi=x;else lo=x;}h[i]=hi;}
  out.push({z:z.slice(),v,h});const nz=new Float64Array(I+1);for(let i=1;i<=I;i++)nz[i]=Math.max(b*v[i]-c,b*z[i]);z=nz;}
 return out;}
module.exports={run};
if(require.main===module){let seed=+process.argv[2]||1;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
const C={},X={};const hit=(n,v,x)=>{C[n]=(C[n]||0)+1;if(!X[n]||v>X[n][0])X[n]=[v,JSON.stringify(x)];};let N=0;const t0=Date.now();
while(Date.now()-t0<45000){N++;const K=1+Math.floor(rnd()*3);const w=[],f=[];let s=0;for(let k=0;k<K;k++){w.push(k==0?1:rnd());const x=rnd()**2+.01;f.push(x);s+=x;}const w0=K==1||rnd()<.6?.02+.95*rnd():0;for(let k=0;k<K;k++)f[k]=f[k]/s*(1-w0);w.push(0);f.push(w0);
 const mu=w.reduce((a,x,k)=>a+x*f[k],0);const q=rnd()<.2?1:rnd(),r=rnd()<.4?0:rnd(),b=rnd()<.4?1:.3+.7*rnd(),c=b*q*mu*(rnd()<.2?0:rnd());const P={q,r,c,b,w,f},T=2+Math.floor(rnd()*5),I=5;const A=run(P,T,I);
 for(let t=1;t<=T;t++)for(let i=1;i<=I;i++){if(q==1&&i<I&&A[t].h[i+1]-A[t].h[i]>1e-9)hit('q=1: h increases in i',A[t].h[i+1]-A[t].h[i],{P,t,i});}
 const D={r:.05*rnd(),c:.05*rnd(),b:.05*rnd(),q:.05*rnd()};
 for(const n of ['r','c','b','q']){const Q={...P,[n]:Math.min(P[n]+D[n],n=='c'?b*q*mu:1)};const B=run(Q,T,I);for(let t=1;t<=T;t++)for(let i=1;i<=I;i++){const d=B[t].h[i]-A[t].h[i];if(d>1e-8)hit('h rises with '+n,d,{P,D:Q[n]-P[n],t,i});if(d<-1e-8)hit('h falls with '+n,-d,{P,D:Q[n]-P[n],t,i});}}}
console.log('models',N,C);for(const n in X)console.log(n,X[n][0].toFixed(5),X[n][1]);}
