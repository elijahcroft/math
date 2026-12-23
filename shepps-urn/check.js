// gain(m,p,k): best expected gain from an urn with m balls -1 and p balls +1 when play must stop at fortune 0 (start k). k=Infinity: no limit
function gain(m,p,k){ // g over m'=0..m for growing p'
  let prev=new Float64Array(m+1), cur=new Float64Array(m+1);
  for(let q=0;q<=p;q++){ for(let r=0;r<=m;r++){ if((m-r)-(p-q)>=k){cur[r]=0;continue;}
      const s=r+q; if(s===0){cur[r]=0;continue;}
      let v=(q-r)/s; if(q>0)v+=q/s*prev[r]; if(r>0)v+=r/s*cur[r-1]; cur[r]=v>0?v:0; }
    [prev,cur]=[cur,prev]; }
  return prev[m]; }
// beta(p) from one table of the unrestricted game
const P=+process.argv[2]||400; const M=Math.ceil(P+1.2*Math.sqrt(2*P)+5);
let prev=new Float64Array(M+1),cur=new Float64Array(M+1); const beta=[0],V=[0];
for(let q=0;q<=P;q++){ let b=0; for(let r=0;r<=M;r++){ const s=r+q; let v=s?((q-r)/s+(q?q/s*prev[r]:0)+(r?r/s*cur[r-1]:0)):0; cur[r]=v>0?v:0; if(cur[r]>1e-13)b=r; } if(q){beta[q]=b;V[q]=cur[b];} [prev,cur]=[cur,prev]; }
let worst=0; const list=process.argv[3]?process.argv[3].split(',').map(Number):[...Array(P-1).keys()].map(i=>i+2);
for(const p of list){ const m=beta[p]; let lo=0,hi=m+1; while(hi-lo>1){const k=(lo+hi)>>1; if(gain(m,p,k)>1e-14)hi=k; else lo=k;}
  const c=hi/Math.sqrt(2*p); if(c>worst||process.argv[3]){worst=Math.max(worst,c);console.log('p',p,'m',m,'unrestricted gain',V[p].toExponential(2),'smallest k',hi,'k/sqrt(2p)',c.toFixed(3),'k/sqrt(p)',(hi/Math.sqrt(p)).toFixed(3));} }
// question 2: is G(m,p,k) < V(m,p) for all k<=m, and = for k>m ?
let bad=0,cnt=0; for(let p=1;p<=14;p++)for(let m=1;m<=beta[p];m++){const v=gain(m,p,Infinity);for(let k=1;k<=m+2;k++){cnt++;const g=gain(m,p,k);const strict=v-g>1e-13*Math.max(1,v);if(strict!==(k<=m))bad++;}}
console.log('strict exactly for k<=m: cases',cnt,'exceptions',bad);
