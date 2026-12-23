// hill climb: minimise ratio lhs/(-2A gap) of inequality (E), P empty or not, S arbitrary; floats; relative noise guarded
const R=Math.random;const T=+process.argv[2],n=+process.argv[3],lim=+process.argv[4]||6;
function cost(o,y,p){let W=0;for(const i of o)W+=p[i];let xs=[0],ps=[1],c=0;for(const i of o){W-=p[i];let f=0;for(let k=0;k<xs.length;k++)f+=ps[k]*Math.abs(xs[k]-y[i]);c+=p[i]*f*(1+W);for(let k=0;k<ps.length;k++)ps[k]*=1-p[i];xs.push(y[i]);ps.push(p[i]);}return c;}
const J=(b,x)=>(0<=x&&x<b)||(b<x&&x<=0);const id=[...Array(n).keys()];
function ratio(y,p){let I=-1,K=-1;out:for(let k=0;k<n;k++)for(let i=0;i<k;i++)if(J(y[i],y[k])){I=i;K=k;break out;}if(I<0)return [Infinity];
  const s=Math.sign(y[I]);const P=id.slice(0,I),C=id.slice(I,K),x=K,S=id.slice(K+1);const L=C.filter(c=>s*y[c]<=0);let k=0,none=1;const M=[];for(const c of C){if(s*y[c]>0){k+=p[c];none*=1-p[c];}else M.push(1/k);}M.push(0);
  const c0=cost(id,y,p);let lhs=(cost([...P,x,...C,...S],y,p)-c0)/p[x],mass=1/p[x];
  for(let m=1;m<=L.length;m++){const mu=M[m-1]-M[m];if(mu===0)continue;const A=L.slice(0,m);lhs+=mu*(cost([...P,...A,...C.filter(c=>!A.includes(c)),x,...S],y,p)-c0);mass+=mu;}
  const b=2*(1-none)*Math.abs(y[I]-y[x]);if(b<1e-7*mass*c0)return [Infinity];return [-lhs/b,L.length,I];}
const rp=()=>{const r=R();return r<0.3?R():r<0.6?1-Math.exp(-6*R()):Math.exp(-5*R());};
const lg=(v,s)=>{let l=Math.log(v/(1-v))+s*4*(R()-0.5);l=Math.max(-lim,Math.min(lim,l));return 1/(1+Math.exp(-l));};
let best=Infinity,runs=0,hist={};const t0=Date.now();
while(Date.now()-t0<T*1000){runs++;let y,p,v;do{y=[];p=[];for(let i=0;i<n;i++){y.push((R()<0.5?-1:1)*Math.exp(5*(R()-0.5)));p.push(Math.min(0.9999,rp()));}v=ratio(y,p);}while(!isFinite(v[0])||v[1]<1);
  let s=0.6,f=0;const l0=v[1];while(f<300&&Date.now()-t0<T*1000){const y2=y.slice(),p2=p.slice();for(let r=0;r<1+Math.floor(R()*3);r++){const i=Math.floor(R()*n);if(R()<0.5)y2[i]*=Math.exp(s*3*(R()-0.5));else p2[i]=lg(p2[i],s);}
    const w=ratio(y2,p2);if(w[0]<v[0]&&w[1]===l0){v=w;y=y2;p=p2;f=0;}else{f++;if(f%100===0)s*=0.5;}}
  if(hist[l0]===undefined||v[0]<hist[l0])hist[l0]=v[0];}
console.log(n,'runs',runs,'smallest ratio by #L',JSON.stringify(hist));
