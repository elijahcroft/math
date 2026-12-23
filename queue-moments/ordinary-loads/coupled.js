// Two servers, one line, Poisson arrivals. The same arrivals and matched job sizes feed both systems, so the difference of the mean waits is seen with little noise.
let [seed,N,load]=process.argv.slice(2).map(Number), a=seed|0,b=0x9e3779b9|0,c=0x243f6a88|0,d=1;
const rnd=()=>{const t=(a+b|0)+d|0;d=d+1|0;a=b^b>>>9;b=c+(c<<3)|0;c=(c<<21|c>>>11);c=c+t|0;return ((t>>>0)+0.5)/4294967296;}; for(let i=0;i<30;i++)rnd();
const lam=2*load/4.5,B=200,per=Math.floor(N/B); let x1=0,x2=0,y1=0,y2=0,t; const df=[],wf=[],wd=[];
for(let i=0;i<1e6;i++)step(); function step(){const u=rnd()*64|0,g=-Math.log(rnd())/lam; let f=u<24?3:u<60?5:9,e=u<1?0:u<55?4:8;
 const w=x1<x2?x1:x2,z=y1<y2?y1:y2; if(x1<=x2)x1+=f;else x2+=f; if(y1<=y2)y1+=e;else y2+=e; x1=x1>g?x1-g:0;x2=x2>g?x2-g:0;y1=y1>g?y1-g:0;y2=y2>g?y2-g:0; F+=w;D+=z;}
var F,D; for(let k=0;k<B;k++){F=0;D=0;for(let i=0;i<per;i++)step();df.push((F-D)/per);wf.push(F/per);wd.push(D/per);}
const m=v=>v.reduce((p,q)=>p+q)/v.length,se=v=>{const z=m(v);return Math.sqrt(v.reduce((p,q)=>p+(q-z)**2,0)/(v.length-1)/v.length);};
console.log(`load ${load} seed ${seed}: F ${m(wf).toFixed(6)}+-${se(wf).toFixed(6)}  D* ${m(wd).toFixed(6)}+-${se(wd).toFixed(6)}  difference ${m(df).toFixed(6)}+-${se(df).toFixed(6)}  (${(m(df)/se(df)).toFixed(1)} standard errors)`);
