// test of every statement in the proof for w<=1/2 (any r>0): S,T,R,A,E given B.
const fs=require('fs');const src=fs.readFileSync('lem.js','utf8').split('let bad=0')[0].replace('m<1e-17','m<1e-14');eval(src+';globalThis.mk=mk;');
const t0=Date.now();let n=0,bad=0,nb=0,seen=0,rg=0,near=0,minD=1;
while(Date.now()-t0<100000){
  let r=Math.random()<.35?.05+.95*Math.random():1+4*Math.random()**2;
  let a=r<=1?r*Math.random():Math.min(1/r,r)*Math.random()**2; if(!(a>0&&a<r))continue;
  const A=1+a,p0=1/(1+r),p=A*p0;let w=Math.min(.5,p0)*(.25+.75*Math.random());
  const Bf=w=>1/r-mk(w,r,p)(w/(1-w));
  if(r>1&&Math.random()<.5&&Bf(p0*.999999)<0&&Bf(p0*.05)>=0){let lo=p0*.05,hi=p0;for(let i=0;i<50;i++){const m=(lo+hi)/2;if(Bf(m)>=0)lo=m;else hi=m;}w=lo*(1-Math.pow(10,-1-6*Math.random()));}
  const q=1-w,L=q/w,C=mk(w,r,p),B=Bf(w);
  let m={S:1,T:1,R:1,A:1,E:1};const up=(k,v)=>{if(v<m[k])m[k]=v;};
  const N=B>=0?2500:1500;
  for(let i=0;i<N;i++){const u=Math.random()/w,v=Math.random()*u*(i%3?1:Math.random()**6);
    up('T',C(u)+r*C(v)-C(u+L*v));up('S',C(u)+C(v)-C(u+v));const z=Math.random();up('R',C(L*z)-r*C(z));
    const x=Math.random()**(i%2?1:.2),y=1-x*Math.random();up('A',C(x)+C(y)-1-C(x+y-1));
    const l=Math.random()/L;up('E',2-1/p+r*C(1-l)-C(1-L*l));}
  const mn=Math.min(...Object.values(m));
  if(B>=0){n++;if(r>1)rg++;if(B<1e-3)near++;minD=Math.min(minD,mn);if(mn<-1e-9){bad++;console.log('FAIL',r,a,w,B,JSON.stringify(m));}}
  else{nb++;if(m.T<-1e-9)seen++;}
}
console.log('B true sets',n,'(r>1:',rg,', near threshold:',near,') failures',bad,'min defect',minD,'| B false sets',nb,'T violation seen',seen);
