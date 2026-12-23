// Sato 1997: u_t(i,w)=max{z_t(i), p u_t(i-1,w)+q w+(1-p) z_t(i-1)}, z_t(i)=max{b v_{t-1}(i), b v_{t-1}(i+m)-a}, z_0=0
function solve(P,T,I){const {q,r,m,a,b,w,f}=P;const p=(1-q)*(1-r),K=w.length;const V=[],Z=[],H=[];
  for(let t=0;t<=T;t++){const n=I+(T-t)*m+1;const z=new Float64Array(n);if(t>0)for(let i=0;i<n;i++)z[i]=Math.max(b*V[t-1][i],b*V[t-1][i+m]-a);
    const v=new Float64Array(n);const u=new Float64Array(K).fill(z[0]);v[0]=z[0];
    for(let i=1;i<n;i++){let s=0;for(let k=0;k<K;k++){u[k]=Math.max(z[i],p*u[k]+q*w[k]+(1-p)*z[i-1]);s+=f[k]*u[k];}v[i]=s;}
    V.push(v);Z.push(z);}
  return {V,Z,p};}
function hval(P,z,i){ // threshold h_t(i): root of g(i,w)=p u(i-1,w)+q w+(1-p) z(i-1)-z(i)
  const {q,r}=P,p=(1-q)*(1-r);let lo=0,hi=1;for(let s=0;s<50;s++){const w=(lo+hi)/2;let u=z[0];for(let j=1;j<i;j++)u=Math.max(z[j],p*u+q*w+(1-p)*z[j-1]);if(p*u+q*w+(1-p)*z[i-1]-z[i]>=0)hi=w;else lo=w;}return hi;}
module.exports={solve,hval};
if(require.main===module){let seed=+process.argv[2]||1;const sec=+process.argv[3]||50;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
const best={};const upd=(n,v,x)=>{if(!best[n]||v>best[n][0])best[n]=[v,JSON.stringify(x)];};const t0=Date.now();let N=0,cnt={};
while(Date.now()-t0<sec*1000){N++;const K=1+Math.floor(rnd()*3);const w=[],f=[];let s=0;for(let k=0;k<K;k++){w.push(rnd()<.3?1:rnd());const x=rnd()**2+.01;f.push(x);s+=x;}const w0=rnd()<.6?rnd():0;for(let k=0;k<K;k++)f[k]=f[k]/s*(1-w0);w.push(0);f.push(w0);
  const m=2+Math.floor(rnd()*4),q=rnd()<.15?1:rnd(),r=rnd()<.3?0:rnd()<.3?1:rnd(),b=rnd()<.5?1:.3+.7*rnd();const a=rnd()*b*m*q*(rnd()<.5?1:.4);
  const P={q,r,m,a,b,w,f};const T=2+Math.floor(rnd()*4),I=8+m;const A=solve(P,T,I);
  for(let t=1;t<=T;t++){const v=A.V[t-1];for(let i=0;i+m+1<v.length&&i<I;i++){const d=(v[i+m+1]-v[i+1])-(v[i+m]-v[i]);if(d>1e-10){cnt.phi_i=(cnt.phi_i||0)+1;upd('phi increases in i',b*d,{P,t,i,T});}}}
  const e=1e-5*(1+rnd()*1000);const P2={...P,a:a+e},A2=solve(P2,T,I);
  for(let t=1;t<=T;t++){const v=A.V[t-1],x=A2.V[t-1];for(let i=0;i+m<v.length&&i<I;i++){const d=b*(x[i+m]-x[i])-b*(v[i+m]-v[i])-e;if(d>1e-10){cnt.phi_a=(cnt.phi_a||0)+1;upd('phi increases in a',d/e,{P,e,t,i,T});}}}
  if(N%5==0){for(const [nm,Q,sg] of [['h decreases in a',P2,-1],['h decreases in r',{...P,r:Math.min(1,r+.05)},-1],['h increases in q',{...P,q:Math.min(1,q+.05)},1]]){const B=solve(Q,T,I);for(let t=1;t<=T;t++)for(let i=1;i<=6;i++){const d=sg*(hval(Q,B.Z[t],i)-hval(P,A.Z[t],i));if(d>1e-9){cnt[nm]=(cnt[nm]||0)+1;upd(nm,d,{P,t,i,T});}}}}
}
console.log('models',N,cnt);for(const n in best)console.log(n,best[n][0].toExponential(3),best[n][1]);}
