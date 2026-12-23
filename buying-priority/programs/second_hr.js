// second program for Haviv-Ravner: waits by fixed-point iteration of the integral equation, derivative by hand formula from it,
// equilibrium by damped best responses from many starts. No closed form, no change of variable.
let sd=12345;const rnd=()=>{sd=(sd*1103515245+12345)%2147483648;return sd/2147483648;};
function waits(b,r){const n=b.length,w=1/(1-r.reduce((x,y)=>x+y,0));const idx=[...b.keys()].sort((i,j)=>b[i]-b[j]);const W=Array(n).fill(0);
 for(const i of idx){let A=w,B=1;for(let k=0;k<n;k++){if(b[k]<b[i])A-=r[k]*W[k]*(1-b[k]/b[i]);if(b[k]>b[i])B-=r[k]*(1-b[i]/b[k]);}W[i]=A/B;}return W;}
function slope(a,b,r,W){const w=1/(1-r.reduce((x,y)=>x+y,0));let A=w,B=1,dA=0,dB=0;for(let k=0;k<b.length;k++){if(b[k]<=a){A-=r[k]*W[k]*(1-b[k]/a);dA-=r[k]*W[k]*b[k]/(a*a);}else{B-=r[k]*(1-a/b[k]);dB+=r[k]/b[k];}}return(dA*B-A*dB)/(B*B);}
let worst=0,cases=0,fail=0;
for(let c=0;c<150;c++){const n=2+Math.floor(rnd()*4),C=[],r=[];for(let i=0;i<n;i++){C.push(10**(2*rnd()-1));r.push(rnd()+.02);}const t=r.reduce((x,y)=>x+y,0)/(0.1+0.85*rnd());for(let i=0;i<n;i++)r[i]/=t;
 let ref=null;for(let s=0;s<6;s++){let b=C.map(()=>10**(5*rnd()-2.5)),ok=false;for(let it=0;it<4000;it++){const W=waits(b,r);const nb=b.map((_,i)=>{let lo=1e-9,hi=1e9;for(let q=0;q<90;q++){const m=Math.sqrt(lo*hi);if(C[i]*slope(m,b,r,W)+1<0)lo=m;else hi=m;}return Math.sqrt(lo*hi);});let d=0;b=b.map((x,i)=>{const y=Math.exp(.6*Math.log(x)+.4*Math.log(nb[i]));d=Math.max(d,Math.abs(Math.log(y/x)));return y;});if(d<1e-11){ok=true;break;}}
  if(!ok){fail++;continue;}if(!ref)ref=b;else worst=Math.max(worst,...b.map((x,i)=>Math.abs(Math.log(x/ref[i]))));}cases++;}
console.log('Haviv-Ravner:',cases,'games x 6 starts; starts not converged',fail,'; largest log-difference between end points',worst.toExponential(2));
