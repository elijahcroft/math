// r>1 : is bold play optimal exactly when C(1/L)<=1/r (i.e. V(1/r) >= w/q)?
const fs=require('fs');const src=fs.readFileSync('lem.js','utf8').split('let bad=0')[0];eval(src.replace('m<1e-17','m<1e-13')+';globalThis.mk=mk;');
let n=0,nB=0,TB=0,TnB=0;const t0=Date.now();const ex=[];const lemF={};
while(Date.now()-t0<105000){
  const r=1+3*Math.pow(Math.random(),2);const a=(1/r)*Math.pow(Math.random(),1+3*Math.random());const A=1+a,p0=1/(1+r),p=A*p0;const w=p0*(.3+.7*Math.random());
  const L=(1-w)/w,C=mk(w,r,p),Co=mk(w,r,p0);const B=1/r-C(1/L);
  let mT=1,arg=null,mS=1;const M=2500;
  for(let i=0;i<M;i++){const u=Math.random()/w,v=Math.random()*u*(i%3?1:Math.random()**6);const d=C(u)+r*C(v)-C(u+L*v);if(d<mT){mT=d;arg=[u,v];}mS=Math.min(mS,C(u)+C(v)-C(u+v));}
  let U=1,Lo=1;for(let i=0;i<400;i++){const z=Math.random();U=Math.min(U,A*Co(z)+a/r-C(z));Lo=Math.min(Lo,C(z)-Math.min(1,A*Co(z)));}
  if(B>=0){nB++;if(mT<-1e-9){TB++;if(ex.length<25)ex.push([r,a,w,B,mT,mS,...arg]);} lemF.U=(lemF.U||0)+(U<-1e-9);lemF.L=(lemF.L||0)+(Lo<-1e-9);lemF.S=(lemF.S||0)+(mS<-1e-9);}
  else {n++;if(mT<-1e-9)TnB++;}
}
console.log('B true:',nB,'T violated:',TB,' lemma fails',lemF,'| B false:',n,'T violated seen:',TnB);
for(const e of ex)console.log(e.map(x=>+x.toPrecision(5)).join(' '));
