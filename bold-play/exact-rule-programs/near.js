// strictly subfair, p<r, w>1/2 : sample w close to the threshold V(h)=w(2w-1)/q^2 on both sides
const fs=require('fs');const src=fs.readFileSync('lem.js','utf8').split('let bad=0')[0];eval(src+';globalThis.mk=mk;');
let n=0,bad=0,minT=1,below=0,belowViol=0;const t0=Date.now();
while(Date.now()-t0<80000){
  const r=.62+.379*Math.random(),b=r*r+r-1;if(b<=0)continue;const a=Math.min(b,r)*Math.random();const A=1+a,p0=1/(1+r),p=A*p0;
  const Bf=w=>1/r-mk(w,r,p)((w)/(1-w));
  let lo=.5,hi=p0; if(Bf(hi)>=0||Bf(lo+1e-9)<0)continue; for(let i=0;i<60;i++){const m=(lo+hi)/2;if(Bf(m)>=0)lo=m;else hi=m;}
  const e=Math.pow(10,-1-5*Math.random());let w=lo-(lo-.5)*e; if(Bf(w)<0)continue; n++;
  const C=mk(w,r,p),L=(1-w)/w;let m=1;
  for(let i=0;i<20000;i++){const u=Math.random()/w,v=Math.random()*u*(i%3?1:Math.random()**6);m=Math.min(m,C(u)+r*C(v)-C(u+L*v),C(u)+C(v)-C(u+v));}
  minT=Math.min(minT,m); if(m<-1e-10){bad++;console.log('FAIL',r,a,w,m);}
}
console.log('threshold sets',n,'bad',bad,'smallest defect',minT);
