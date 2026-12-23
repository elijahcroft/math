const {run}=require('./pieces.js');const R=Math.random;const T=+process.argv[2];
for(const n of process.argv.slice(3).map(Number)){let G=0;const t0=Date.now();let bq;
 while(Date.now()-t0<T*1000){let g=()=>{let s=0;const y=[],p=[];for(let i=0;i<n;i++){s+=Math.exp(4*(R()-.5));y.push(s);p.push(R()<.5?R():Math.exp(-4*R()));}return [y,p];};
  let q=[...g(),...g()],v=run(...q)[1],f=0;
  while(f<400&&Date.now()-t0<T*1000){const q2=q.map(a=>a.slice());const d=[0,2].map(k=>q2[k].map((y,i)=>i?y-q2[k][i-1]:y));for(let r=0;r<1+R()*3;r++){const k=R()<.5?0:1,i=Math.floor(R()*n);if(R()<.5)d[k][i]*=Math.exp(2*(R()-.5));else{let z=q2[2*k+1][i];let l=Math.log(z/(1-z))+2*(R()-.5);l=Math.max(-7,Math.min(5,l));q2[2*k+1][i]=1/(1+Math.exp(-l));}}
   [0,1].forEach(k=>{let s=0;d[k].forEach((e,i)=>{s+=e;q2[2*k][i]=s;});});const w=run(...q2)[1];if(w>=v){if(w>v)f=0;else f++;v=w;q=q2;}else f++;}
  if(v>G){G=v;bq=q;}}
 console.log('per side',n,'max pieces found',G);}
