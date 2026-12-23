// numerical test of every lemma of the proof, general w (fair and subfair).
// Co: C°(w u)=p0 C°(u), C°(1+L u)=1+r C°(u);  C: C(w u)=p C(u), C(1+L u)=min(1/p,1+r C(u)); L=lambda=q/w
function mk(w,r,p){ const L=(1-w)/w,iw=1/w,ip=1/p;
  return function(u){ if(u<=0)return 0; const ks=[];let m=1;
    while(true){let k=1;while(u<1){u*=iw;k*=p;}while(u>=iw){u*=w;k*=ip;}
      ks.push(k);m*=k*r;u=(u-1)/L; if(u<1e-15||m<1e-17||ks.length>3000)break;}
    let v=u<1e-15?0:Math.min(1,u); for(let i=ks.length-1;i>=0;i--)v=ks[i]*Math.min(ip,1+r*v); return v;};}
function run(r,a,w,M){
  const A=1+a,p0=1/(1+r),p=A*p0,q=1-w,L=q/w,iw=1/w;const Co=mk(w,r,p0),C=mk(w,r,p);
  const o={};const up=(k,v)=>{if(!(k in o)||v<o[k])o[k]=v;};
  const B=1/r-C(1/L); 
  if(L<=1)up('M',1e9);
  for(let i=0;i<M;i++){
    const z=Math.random();const cz=Co(z),dz=C(z);
    if(L<=1)up('M',(p0-w)/q-(cz-z));
    up('low',cz-z);
    up('Ro',Co(L*z)-r*cz);
    up('L',dz-Math.min(1,A*cz)); up('U',A*cz+a/r-dz);
    const Y=1+L*z; up('Y',A*Co(Y)-C(Y));
    let u=Math.random()*iw,v=Math.random()*u; if(i%3==0)v*=Math.random()**8;
    up('So',Co(u)+Co(v)-Co(u+v)); up('To',Co(u)+r*Co(v)-Co(u+L*v));
    up('S',C(u)+C(v)-C(u+v)); up('T',C(u)+r*C(v)-C(u+L*v)); up('R',C(L*z)-r*dz);
  }
  return {B,o,cond:p>=r};
}
let bad=0,n=0,badB=0,TfailB=0,nB=0;const t0=Date.now();
while(Date.now()-t0<100000){
  let r=Math.random(),a; const s=Math.random();
  if(s<.3)a=r*Math.random(); else if(s<.5)a=r*Math.pow(10,-4*Math.random()); else if(s<.8){const b=r*r+r-1; if(b<=0)continue; a=b+(r-b)*Math.pow(10,-3*Math.random())*(Math.random()<.5?1:-1); if(a<=0||a>=r)continue;} else a=r*(1-Math.pow(10,-3*Math.random()));
  const w0=1/(1+r); const t=Math.random(); let w=t<.35?w0:(t<.8&&w0>.5?.5+(w0-.5)*Math.random():w0*(.2+.8*Math.random()));
  const {B,o,cond}=run(r,a,w,4000); n++;
  const tol=-1e-10;
  const list=['M','low','Ro','L','U','Y','So','To'];
  for(const k of list) if(k in o&&o[k]<tol){bad++;console.log('LEMMA FAIL',k,o[k],r,a,w);}
  if(cond&&B<tol){badB++;console.log('B FAIL though p>=r',r,a,w,B);}
  if(B>=0){ for(const k of ['S','T','R']) if(o[k]<tol){bad++;console.log('MAIN FAIL',k,o[k],r,a,w,B);} }
  else {nB++; if(o.T<tol)TfailB++;}
}
console.log('param sets',n,'bad',bad,'badB',badB,' sets with B false:',nB,'of which T-violation seen by random search',TfailB);
