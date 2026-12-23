// continuation: raise r slowly, keeping R<0, by local search on log weights (seeded)
const {R,X}=require('./clim.js');const {g}=require('./fpp.js');
const n=+process.argv[2],T=+process.argv[3];
const mk=L=>Float64Array.from(L,(x,i)=>i%(n+1)==0||x<-19?0:Math.exp(x));
let glob=null;const t0=Date.now();
while(Date.now()-t0<T*1000){
 let r=1e-6,L=Array.from({length:n*n},()=>Math.random()<.45?-20:g()*3),cur=R(mk(L),n,r);if(!isFinite(cur))continue;let st=1;const t1=Date.now();let last=0;
 for(let it=0;it<25000&&Date.now()-t1<T*250;it++){const L2=L.slice();for(let i=0;i<n*n;i++){if(Math.random()<.25&&L2[i]>-19)L2[i]=Math.max(-14,Math.min(9,L2[i]+st*g()));if(Math.random()<.02)L2[i]=L2[i]>-19?-20:g()*3;}
  const c=R(mk(L2),n,r);if(isFinite(c)&&c<cur){cur=c;L=L2;st=Math.min(2,st*1.2);last=it;}else st=Math.max(.02,st*.98);
  while(cur<-0.02){r*=1.02;cur=R(mk(L),n,r);}
  if(it-last>3000)break;}
 if(cur<0.05&&(!glob||r>glob.r)){glob={r,L,cur};console.log(((Date.now()-t0)/1e3).toFixed(0)+'s','n',n,'r',r,'R',cur);}}
if(glob){const W=mk(glob.L),mx=Math.max(...W),x=X(W,n,glob.r);for(let i=0;i<n;i++){let o=0;for(let j=0;j<n;j++)o+=W[i*n+j];console.log(Array.from(W.slice(i*n,i*n+n),y=>(y/mx).toExponential(2)).join(' '),' in',(x.col[i]/mx).toExponential(2),'d',((o-x.col[i])/mx).toExponential(2),'x',x.x[i].toExponential(2));}}
