// per-cut certificates for lemma (L'): find slot j and lambda>=0 with M^c + lambda*h_j^c <= 0 on every cut c.
// usage: node cert1.js m seconds seed
const m=+process.argv[2],T=(+process.argv[3]||20)*1000;let sd=+process.argv[4]||1;
function R(){sd=(sd+0x6D2B79F5)|0;let t=Math.imul(sd^(sd>>>15),1|sd);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;}
function cost(X,Q){const n=X.length;let c=0,S=0;for(let j=n-1;j>=0;j--){const W=Q[j]*(1+S);let z=1;for(let i=j-1;i>=0&&z>0;i--){c+=W*z*Q[i]*Math.abs(X[i]-X[j]);z*=1-Q[i];}c+=W*z*Math.abs(X[j]);S+=Q[j];}return c;}
function rx(t){return t=='u'?(1+Math.floor(R()*9))/10:t=='r'?1+Math.floor(R()*3):-(1+Math.floor(R()*4));}
function gen(){const X=[],Q=[];let nu=0;for(let i=0;i<m;i++){const u=R(),t=u<.45?'u':u<.8?'l':'r';if(t=='u')nu++;X.push(rx(t));Q.push(R()<.2?1:R()<.6?R():Math.exp(-4*R()));}if(nu<2)return gen();return{X,Q};}
let tot=0,triv=0,single=0,none=0,adjOnly=0,ex=[];const t0=Date.now();
while(Date.now()-t0<T){const s=gen(),X=s.X,Q=s.Q;tot++;
  const I=[...Array(m).keys()],isU=i=>X[i]>0&&X[i]<1,U=I.filter(isU);
  const G=U.slice().sort((i,j)=>X[i]-X[j]).concat(I.filter(i=>!isU(i)));
  const pts=[...new Set(X.concat([0,1]))].sort((a,b)=>a-b);const cuts=[];for(let i=0;i+1<pts.length;i++)cuts.push((pts[i]+pts[i+1])/2);
  const Mc=[],H=[];
  for(const c of cuts){const f=y=>c>0?(y>c?1:0):(y<c?1:0);const Xc=X.map(f),bc=f(1);
    Mc.push(cost(G.map(i=>Xc[i]),G.map(i=>Q[i]))-cost(Xc,Q));
    const ins=j=>{const A=Xc.slice(),B=Q.slice();A.splice(j,0,bc);B.splice(j,0,1);return cost(A,B);};const c0=ins(0);const h=[];for(let j=1;j<=m;j++)h.push(ins(j)-c0);H.push(h);}
  if(Mc.every(v=>v<=1e-12)){triv++;continue;}
  let ok=false,okadj=false;for(let j=0;j<m;j++){let lo=0,hi=1e99,bad=false;for(let k=0;k<cuts.length;k++){const a=Mc[k],h=H[k][j];if(Math.abs(h)<1e-13){if(a>1e-12)bad=true;}else if(h<0)lo=Math.max(lo,a/(-h));else hi=Math.min(hi,-a/h);}
    if(!bad&&lo<=hi*(1+1e-9)+1e-12){ok=true;if(isU(j)||(j+1<m&&isU(j+1)))okadj=true;}}
  if(ok)single++;else{none++;if(ex.length<3)ex.push(JSON.stringify(s));}if(okadj)adjOnly++;}
console.log('m',m,'instances',tot,'M<=0 on all cuts',triv,'single slot certificate',single,'of which U-adjacent slot',adjOnly,'no single-slot certificate',none,ex.join('\n'));
